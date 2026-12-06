"""Evaluation set E3: defects seeded into clean passages.

The set holds clean passages of argumentative prose and, for each passage,
one variant for every defect type: the passage with a small edit that puts
one defect into the text at a known place. The script measures two things:
for each defect type, the share of variants in which a check of the readings
reports a finding at the place of the defect; and how many findings the same
checks report on the clean passages. Three defect types are defects of an
inference: the checks of tier T4 find them in a reading with forms, and
`measure` runs the proofs of such a reading with Lean.

The targets are a detection rate of at least 0.60 for reference and
attribution defects, at least 0.80 for definition, promise and supposition
defects, and at most 4.0 uptake findings per 1,000 words on the clean
passages.

The readers are not part of the script. `prepare` adds the terms of the
passages to the lexicon of a workspace and opens each text as a document
there. Blind readers then read each document through the MCP server, and
`measure` collects the findings from the workspace.

Usage, from the root of the repository:

    uv run --project mcp python eval/e3.py check
    uv run --project mcp python eval/e3.py prepare WORKSPACE
    uv run --project mcp python eval/e3.py measure WORKSPACE
"""

import argparse
import json
import math
import re
import sys
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any, cast

import anyio
from baroco_mcp import server, store
from mcp import Client

Json = dict[str, Any]

CORPUS = Path(__file__).resolve().parent / "corpora" / "e3"
"""Directory of the set: one file for each passage, plus the variants and terms files."""

VARIANTS = "variants.json"
"""Name of the variants file inside the set directory."""

INDEX = "e3.json"
"""Name of the workspace file that records the document handle of every text of the set."""

TERMS = "terms.json"
"""Name of the terms file inside the set directory. It maps each passage to the word of the
term that the passage defines. The definition checks look at words with the register
`technical`, so `prepare` gives every term that register."""

DEFECTS: dict[str, tuple[str, ...]] = {
    "ambiguous-pronoun": ("DIFF-REF",),
    "unclear-attribution": ("DIFF-ATTR", "DIFF-UNIT"),
    "deleted-definition": ("READ-TERM-UNDEF", "READ-TERM-LATE"),
    "late-definition": ("READ-TERM-LATE", "READ-TERM-UNDEF"),
    "open-supposition": ("READ-SUPP-OPEN",),
    "unkept-promise": ("READ-PROM-UNPAID",),
    "dropped-premise": ("LOG-GAP",),
    "quantifier-shift": ("LOG-GAP", "LOG-ALT"),
    "sense-shift": ("LOG-EQUIVOC", "LOG-GAP"),
}
"""Defect types of the set, each with the checks whose finding at the place of the defect
counts as a detection. Both definition checks report at a use of a term that no earlier unit
defines: one when the reader finds a definition later in the text, the other when the reader
finds none. The last three types are defects of an inference, which the checks of tier T4
find in a reading with forms."""


@dataclass(frozen=True, slots=True)
class Group:
    """Defect types whose detection rate is measured together against one threshold."""

    name: str
    """What the defects of the group are about."""
    threshold: float | None
    """Smallest acceptable detection rate for the group, or `None` if it has no threshold."""
    defects: tuple[str, ...]


GROUPS = (
    Group("reference and attribution", 0.6, ("ambiguous-pronoun", "unclear-attribution")),
    Group(
        "definition, promise and supposition",
        0.8,
        ("deleted-definition", "late-definition", "open-supposition", "unkept-promise"),
    ),
    Group(
        "premise, quantifier and sense",
        None,
        ("dropped-premise", "quantifier-shift", "sense-shift"),
    ),
)
"""Groups of the defect types, in the order of `DEFECTS`."""

READINGS = ("READ-", "OBL-", "DIFF-", "ARG-", "LOG-")
"""Id prefixes of the checks of the readings: the uptake checks (tier T2), the coherence
checks (tier T3) and the validity checks of steps (tier T4). The tool `check` names the
checks of tier T3."""

VALIDITY = "LOG-"
"""Id prefix of the validity checks of steps (tier T4)."""

PROFILE = "specialist"
"""Reader profile that the coherence checks assume: the one the tools use when the caller
names none."""

DECIDER = "e3"
"""Name under which `prepare` records the registers of the terms in the lexicon."""

PASSAGES = 30
MIN_WORDS = 150
MAX_WORDS = 300
"""Number of passages in the set, and the allowed length of a passage in words."""

FRESH_READERS = 2
"""A document counts as read when at least this many fresh readers have given a complete
reading of it."""

CLEAN_THRESHOLD = 4.0
"""Largest acceptable number of uptake findings per 1,000 words on the clean passages."""

MARK = re.compile(r"\[\[(.+?)\]\]")
"""Marks around the words of a defect in the text of a place: `[[it]]`."""

WORD = re.compile(r"\w+(?:[-'\N{RIGHT SINGLE QUOTATION MARK}]\w+)*")
"""A word of a text, for measuring the length of a passage."""


class SetError(Exception):
    """A fault in the set or the workspace that stops the script. The message explains it."""


@dataclass(frozen=True, slots=True)
class Item:
    """One text of the set: a clean passage, or a variant with a defect."""

    name: str
    """Name of the passage, or of the passage and the defect type."""
    passage: str
    """Name of the passage."""
    defect: str | None
    """Defect type of a variant, or `None` for a clean passage."""
    text: str
    sites: tuple[tuple[int, int], ...]
    """Places of the defect, each as the offset of its first character and the offset just
    past its last. A check that detects the defect reports a finding at one of them."""


def word_count(text: str) -> int:
    """Return the number of words in a text."""
    return len(WORD.findall(text))


def variant_of(passage: str, clean: str | None, entry: Json) -> Item:
    """Return the variant that an entry of the variants file describes.

    `clean` is the text of the passage `passage`, or `None` if the set has no
    such passage. The variant is the passage with every edit of the entry
    applied: the text `old` of an edit occurs exactly once in the passage, and
    the text `new` replaces it. Each place of the entry is a run of words of
    the variant, with `[[` and `]]` around the words of the defect.

    Raises:
        SetError: The entry does not describe a variant of the passage.

    """
    defect = str(entry["defect"])
    name = f"{passage}-{defect}"
    if defect not in DEFECTS:
        types = ", ".join(DEFECTS)
        message = f"The variant {name} has the defect type {defect}. The types are: {types}."
        raise SetError(message)
    if clean is None:
        message = (
            f"The variant {name} is of the passage {passage}, and the set has no such passage."
        )
        raise SetError(message)
    text = clean
    for edit in entry["edits"]:
        old, new = str(edit["old"]), str(edit["new"])
        if text.count(old) != 1:
            message = (
                f'The variant {name} has an edit whose text "{old}" is {text.count(old)} times '
                "in the passage. It must be there one time."
            )
            raise SetError(message)
        text = text.replace(old, new)
    if text == clean:
        message = f"The variant {name} has no edit: its text is the text of its passage."
        raise SetError(message)
    if not entry["sites"]:
        message = f"The variant {name} names no place of its defect."
        raise SetError(message)
    sites: list[tuple[int, int]] = []
    for site in entry["sites"]:
        marks = list(MARK.finditer(site))
        if len(marks) != 1:
            message = (
                f'The variant {name} has the place "{site}" with no mark. Put [[ and ]] around '
                "the words of the defect, one time."
            )
            raise SetError(message)
        (mark,) = marks
        plain = MARK.sub(r"\1", site)
        if text.count(plain) != 1:
            message = (
                f'The variant {name} has the place "{plain}", which is {text.count(plain)} times '
                "in its text. It must be there one time."
            )
            raise SetError(message)
        start = text.index(plain) + mark.start()
        sites.append((start, start + len(mark.group(1))))
    return Item(name, passage, defect, text, tuple(sites))


def load(corpus: Path) -> list[Item]:
    """Return the texts of the set in `corpus`.

    The clean passages are the `.md` files, in name order. Each passage comes
    before its variants, and the variants of a passage follow the order of the
    defect types.

    Raises:
        SetError: An entry of the variants file does not describe a variant.

    """
    passages = {path.stem: path.read_text(encoding="utf-8") for path in sorted(corpus.glob("*.md"))}
    entries = cast("list[Json]", json.loads((corpus / VARIANTS).read_text(encoding="utf-8")))
    variants = [
        variant_of(str(entry["passage"]), passages.get(str(entry["passage"])), entry)
        for entry in entries
    ]
    order = list(DEFECTS)
    return [
        item
        for name, text in passages.items()
        for item in (
            Item(name, name, None, text, ()),
            *sorted(
                (variant for variant in variants if variant.passage == name),
                key=lambda variant: order.index(str(variant.defect)),
            ),
        )
    ]


def load_terms(corpus: Path) -> dict[str, str]:
    """Return the term of each passage of the set in `corpus`."""
    return cast("dict[str, str]", json.loads((corpus / TERMS).read_text(encoding="utf-8")))


def term_faults(clean: Sequence[Item], terms: Mapping[str, str]) -> list[str]:
    """Return the faults of the terms of the clean passages.

    Every passage has one term, which is a word of that passage and of no
    other: a word with the register `technical` raises a question in every
    document that contains it.
    """
    words = {item.name: {word.lower() for word in WORD.findall(item.text)} for item in clean}
    found = [
        f"The file {TERMS} has a term for the passage {name}, and the set has no such passage."
        for name in terms
        if name not in words
    ]
    for name, own in words.items():
        term = terms.get(name)
        if term is None:
            found.append(f"The passage {name} has no term in the file {TERMS}.")
            continue
        if term not in own:
            found.append(f'The term "{term}" of the passage {name} is no word of this passage.')
        found += [
            f'The term "{term}" of the passage {name} is a word of the passage {other} too.'
            for other, theirs in words.items()
            if other != name and term in theirs
        ]
    return found


def faults(items: Sequence[Item], terms: Mapping[str, str]) -> list[str]:
    """Return the faults of the texts and terms of a set, as sentences.

    A sound set has 30 passages of 150 to 300 words. Every passage has one
    term and exactly one variant of each defect type.
    """
    clean = [item for item in items if item.defect is None]
    found = [f"The set has {len(clean)} passages, and not {PASSAGES}."] * (len(clean) != PASSAGES)
    found += [
        f"The passage {item.name} has {word_count(item.text)} words: a passage has {MIN_WORDS} "
        f"to {MAX_WORDS} words."
        for item in clean
        if not MIN_WORDS <= word_count(item.text) <= MAX_WORDS
    ]
    for passage in clean:
        for defect in DEFECTS:
            count = sum(
                1 for item in items if (item.passage, item.defect) == (passage.name, defect)
            )
            if count == 0:
                found.append(f"The passage {passage.name} has no variant of the type {defect}.")
            elif count > 1:
                found.append(
                    f"The passage {passage.name} has {count} variants of the type {defect}."
                )
    return found + term_faults(clean, terms)


def site_span(workspace: Path, doc: str, text: str, site: tuple[int, int]) -> Json:
    """Return a range of characters of a document source as a paragraph and a span of words.

    The workspace records hold the byte range of each block in the source, and
    the byte range of each token in its block.
    """
    first, last = (len(text[:offset].encode("utf-8")) for offset in site)
    blocks = cast("list[Json]", store.load_record(workspace, doc, "blocks")["blocks"])
    block = next(item for item in blocks if "id" in item and item["start"] <= first < item["end"])
    record = store.load_record(workspace, doc, f"{block['id']}.words")
    start, stop = first - block["start"], last - block["start"]
    tokens = {
        token["i"]
        for token in cast("list[Json]", record["tokens"])
        if token["start"] < stop and start < token["end"]
    }
    words = [word["w"] for word in cast("list[Json]", record["words"]) if word["tok"] in tokens]
    return {"para": block["id"], "span": [words[0], words[-1] + 1]}


async def call(client: Client, tool: str, arguments: Json) -> Json:
    """Return the structured content of the result of a server tool.

    Raises:
        SetError: The tool returned an error.

    """
    result = await client.call_tool(tool, arguments)
    if result.is_error:
        message = f"The tool {tool} gave an error: {result.content}"
        raise SetError(message)
    return cast("Json", result.structured_content)


async def prepare(chosen: server.Settings, corpus: Path) -> list[Json]:
    """Open each text of the set in `corpus` as a document of a workspace.

    First, the workspace lexicon gets the register `technical` for the term of
    every passage. The result has one entry for each text: its name, its
    passage, its defect type, the handle of its document, its paragraphs that
    contain a word, its number of words, and the place of each site as a
    paragraph and a span of words. The entries are also written to the
    workspace file `e3.json`.

    Raises:
        SetError: The workspace already holds the documents of a set.

    """
    index = chosen.workspace / INDEX
    if index.exists():
        message = (
            f"The workspace {chosen.workspace} has the documents of a set: it has the file "
            f"{INDEX}. Use a new directory."
        )
        raise SetError(message)
    entries: list[Json] = []
    registers = dict.fromkeys(load_terms(corpus).values(), "technical")
    async with Client(server.build_server(chosen)) as client:
        await call(
            client, "lexicon", {"op": "put", "entries": {"register": registers}, "reader": DECIDER}
        )
        for item in load(corpus):
            opened = await call(client, "doc_open", {"text": item.text, "title": f"e3-{item.name}"})
            doc = str(opened["doc"])
            paras = [para for para in cast("list[Json]", opened["paras"]) if para["words"]]
            entries.append(
                {
                    "item": item.name,
                    "passage": item.passage,
                    "defect": item.defect,
                    "doc": doc,
                    "paras": [para["id"] for para in paras],
                    "words": sum(para["words"] for para in paras),
                    "sites": [
                        site_span(chosen.workspace, doc, item.text, site) for site in item.sites
                    ],
                }
            )
    index.write_text(json.dumps(entries, indent=2) + "\n", encoding="utf-8")
    return entries


def complete_readers(entry: Json, report: Json) -> list[str]:
    """Return the fresh readers with a complete reading of a document, sorted by name.

    A reading is complete if it covers every paragraph that contains a word
    and leaves no obligation open. `report` is the JSON report of the document.
    """
    fresh = {reader["id"] for reader in report["readers"] if reader["independence"] == "fresh"}
    return sorted(
        reading["reader"]
        for reading in report["readings"]
        if reading["reader"] in fresh
        and set(entry["paras"]) <= set(reading["scope"])
        and not any(kind["open"] for kind in reading["obligations"])
    )


def is_read(entry: Json, report: Json) -> bool:
    """Return whether enough fresh readers have given a complete reading of a document."""
    return len(complete_readers(entry, report)) >= FRESH_READERS


def findings_of(report: Json) -> list[Json]:
    """Return the findings of the checks of the readings in a report.

    A finding flagged `not-independent` rests only on readings by the drafting
    session, so it does not count.
    """
    found = [item for group in report["paragraphs"] for item in group["findings"]]
    return [
        item
        for item in [*found, *report["document"]]
        if item["check"].startswith(READINGS) and "not-independent" not in item["flags"]
    ]


async def run_proofs(client: Client, chosen: server.Settings, doc: str) -> None:
    """Run the proof files that the verdicts of the readings of a document wait for.

    A report runs no proof file, so the measure first calls `check` with tier
    T4 for every reader of the document whose reading has forms. The server
    then runs Lean and keeps the runs with the document.
    """
    for reader, record in store.load_readings(chosen.workspace, doc).items():
        if "forms" in cast("Json", record):
            arguments = {"doc": doc, "reader": reader, "tiers": ["T4"], "profile": PROFILE}
            await call(client, "check", arguments)


async def coherence_checks(client: Client, entry: Json, report: Json) -> frozenset[str]:
    """Return the ids of the coherence checks (tier T3).

    The tool `check` names them in every result. `report` is the report of the
    document of `entry`, which a fresh reader has read.
    """
    reader = next(item["id"] for item in report["readers"] if item["independence"] == "fresh")
    arguments = {"doc": entry["doc"], "reader": reader, "tiers": ["T3"], "profile": PROFILE}
    return frozenset(cast("list[str]", (await call(client, "check", arguments))["checks"]))


def by_check(checks: Sequence[str]) -> Json:
    """Return the number of findings of each check, in id order."""
    return {check: checks.count(check) for check in sorted(set(checks))}


def is_detected(entry: Json, findings: Sequence[Json]) -> bool:
    """Return whether a listed check reports a finding at a place of the defect of a variant.

    A finding is at a place if it lies in the paragraph of the place and
    shares at least one word with it.
    """
    checks = DEFECTS[entry["defect"]]
    return any(
        item["check"] in checks
        and item.get("para") == site["para"]
        and item["span"][0] < site["span"][1]
        and site["span"][0] < item["span"][1]
        for item in findings
        for site in entry["sites"]
    )


async def measure(chosen: server.Settings) -> Json:
    """Return the measures of the set for the readings in a workspace.

    The result holds the number of documents, the number that are read, and
    the names of those that are not. For each defect type it holds the read
    variants, split into those in which the defect is detected and those in
    which it is missed. For the read clean passages it holds their number of
    words and, by check, their uptake, coherence and validity findings.

    Raises:
        SetError: The workspace holds no documents of a set.

    """
    index = chosen.workspace / INDEX
    if not index.exists():
        message = f"The workspace {chosen.workspace} has no file {INDEX}. Call prepare first."
        raise SetError(message)
    entries = cast("list[Json]", json.loads(index.read_text(encoding="utf-8")))
    read: list[tuple[Json, list[Json]]] = []
    coherence: frozenset[str] = frozenset()
    async with Client(server.build_server(chosen)) as client:
        for entry in entries:
            await run_proofs(client, chosen, entry["doc"])
            arguments = {"doc": entry["doc"], "format": "json", "profile": PROFILE}
            report = cast("Json", (await call(client, "report", arguments))["report"])
            if is_read(entry, report):
                read.append((entry, findings_of(report)))
                coherence = coherence or await coherence_checks(client, entry, report)
    names = {entry["item"] for entry, _ in read}
    clean = [(entry, found) for entry, found in read if entry["defect"] is None]
    found_clean = [item["check"] for _, found in clean for item in found]
    logical = [check for check in found_clean if check.startswith(VALIDITY)]
    deeper = [check for check in found_clean if check in coherence]
    uptake = [check for check in found_clean if check not in {*logical, *deeper}]
    return {
        "documents": {"all": len(entries), "read": len(read)},
        "unread": [entry["item"] for entry in entries if entry["item"] not in names],
        "defects": [
            {
                "defect": defect,
                "checks": list(checks),
                "variants": sum(1 for entry in entries if entry["defect"] == defect),
                "read": sum(1 for entry, _ in read if entry["defect"] == defect),
                "detected": [
                    entry["item"]
                    for entry, found in read
                    if entry["defect"] == defect and is_detected(entry, found)
                ],
                "missed": [
                    entry["item"]
                    for entry, found in read
                    if entry["defect"] == defect and not is_detected(entry, found)
                ],
            }
            for defect, checks in DEFECTS.items()
        ],
        "clean": {
            "passages": sum(1 for entry in entries if entry["defect"] is None),
            "read": len(clean),
            "words": sum(entry["words"] for entry, _ in clean),
            "findings": len(uptake),
            "checks": by_check(uptake),
            "coherence": {"findings": len(deeper), "checks": by_check(deeper)},
            "validity": {"findings": len(logical), "checks": by_check(logical)},
        },
    }


def counted(count: int, noun: str) -> str:
    """Return a number and a noun, such as `1 variant` or `3 variants`."""
    return f"{count} {noun}" + ("" if count == 1 else "s")


Z = 1.959964
"""Half-width of a 95% interval of the normal distribution, in standard deviations."""


def interval(detected: int, read: int) -> tuple[float, float]:
    """Return the 95% Wilson score interval of the rate `detected / read`.

    The set is small, so a rate is not exact: with 18 of 30 variants, the
    interval runs from 0.42 to 0.75.
    """
    share = detected / read
    scale = 1 + Z**2 / read
    centre = (share + Z**2 / (2 * read)) / scale
    half = Z * math.sqrt(share * (1 - share) / read + Z**2 / (4 * read**2)) / scale
    return max(0.0, centre - half), min(1.0, centre + half)


def rate_text(detected: int, read: int) -> str:
    """Return the share of read variants in which the defect is detected, with its interval."""
    if not read:
        return f"{detected} of {counted(read, 'variant')}, no rate"
    low, high = interval(detected, read)
    return (
        f"{detected} of {counted(read, 'variant')}, rate {detected / read:.2f} "
        f"(95% interval {low:.2f} to {high:.2f})"
    )


def rate_of(findings: int, words: int) -> str:
    """Return the number of findings per 1,000 words of a text, as text."""
    return f"{1000 * findings / words:.1f} for each 1,000 words"


def checks_text(checks: Json) -> str:
    """Return the number of findings of each check in brackets, or an empty string if none."""
    named = ", ".join(f"{check} {count}" for check, count in checks.items())
    return f" ({named})" if named else ""


def render(result: Json) -> str:
    """Return the measures from `measure` as text for a reader."""
    documents, clean = result["documents"], result["clean"]
    lines = [
        (
            f"E3: {counted(documents['all'], 'document')}. Read by {FRESH_READERS} fresh readers "
            f"or more, with no open obligation: {documents['read']}."
        )
    ]
    if result["unread"]:
        lines.append(f"Not read: {', '.join(result['unread'])}.")
    lines += ["", "Detection: a finding of a listed check at the place of the defect."]
    for group in GROUPS:
        own = [defect for defect in result["defects"] if defect["defect"] in group.defects]
        for defect in own:
            missed = f" Not detected: {', '.join(defect['missed'])}." if defect["missed"] else ""
            lines.append(
                f"- {defect['defect']} ({', '.join(defect['checks'])}): "
                f"{rate_text(len(defect['detected']), defect['read'])}.{missed}"
            )
        detected = sum(len(defect["detected"]) for defect in own)
        read = sum(defect["read"] for defect in own)
        threshold = (
            "These types have no threshold."
            if group.threshold is None
            else f"The threshold is {group.threshold:.2f} at least."
        )
        lines.append(
            f"- The {group.name} defects together: {rate_text(detected, read)}. {threshold}"
        )
    lines.append("")
    if not clean["read"]:
        return "\n".join([*lines, "Clean passages: no passage is read."])
    size = f"{clean['words']} words of {counted(clean['read'], 'passage')}"
    lines += [
        (
            f"Clean passages: {counted(clean['findings'], 'uptake finding')} in {size}, "
            f"{rate_of(clean['findings'], clean['words'])}{checks_text(clean['checks'])}. The "
            f"threshold is {CLEAN_THRESHOLD:.1f} at most."
        ),
        (
            f"Clean passages: {counted(clean['coherence']['findings'], 'finding')} of the checks "
            f"of the coherence for the profile {PROFILE}, "
            f"{rate_of(clean['coherence']['findings'], clean['words'])}"
            f"{checks_text(clean['coherence']['checks'])}."
        ),
        (
            f"Clean passages: {counted(clean['validity']['findings'], 'finding')} of the checks "
            f"of the validity, {rate_of(clean['validity']['findings'], clean['words'])}"
            f"{checks_text(clean['validity']['checks'])}."
        ),
    ]
    return "\n".join(lines)


def check(corpus: Path) -> tuple[str, bool]:
    """Return the size and faults of the set in `corpus` as text, and whether it has no fault.

    Raises:
        SetError: An entry of the variants file does not describe a variant.

    """
    items = load(corpus)
    found = faults(items, load_terms(corpus))
    sizes = ", ".join(
        f"{defect} {sum(1 for item in items if item.defect == defect)}" for defect in DEFECTS
    )
    clean = sum(1 for item in items if item.defect is None)
    head = (
        f"E3: {counted(clean, 'passage')}, {counted(len(items) - clean, 'variant')} ({sizes}). "
        + (f"{counted(len(found), 'fault')}." if found else "No fault.")
    )
    return "\n".join([head, *found]), not found


def main(argv: Sequence[str]) -> int:
    """Run a command of the script, and return its exit code."""
    parser = argparse.ArgumentParser(prog="e3.py", description="Evaluation set E3.")
    commands = parser.add_subparsers(dest="command", required=True)
    for name, text in (
        ("check", "Read the set and say what it has."),
        ("prepare", "Open each text of the set as a document of a workspace."),
        ("measure", "Print the measures for the readings of a workspace."),
    ):
        command = commands.add_parser(name, help=text)
        if name != "check":
            command.add_argument("workspace", type=Path, help="The directory of the workspace.")
        if name != "measure":
            command.add_argument("--corpus", type=Path, default=CORPUS, help="The set.")
    chosen = parser.parse_args(argv)
    try:
        if chosen.command == "check":
            text, is_sound = check(chosen.corpus)
            sys.stdout.write(text + "\n")
            return 0 if is_sound else 1
        home = cast("Path", chosen.workspace).resolve()
        settings = server.settings({store.HOME_VARIABLE: str(home)}, home)
        if chosen.command == "prepare":
            entries = anyio.run(prepare, settings, chosen.corpus)
            opened = counted(len(entries), "document")
            lines = [f"Opened {opened} in {home}. The file {INDEX} has their handles."]
            lines += [f"{entry['item']}\t{entry['doc']}" for entry in entries]
            sys.stdout.write("\n".join(lines) + "\n")
        else:
            sys.stdout.write(render(anyio.run(measure, settings)) + "\n")
    except SetError as fault:
        sys.stdout.write(f"{fault}\n")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
