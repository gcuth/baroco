"""Evaluation set E3 of the specification, section 17.2: seeded defects in clean passages.

The set has clean passages of argumentative prose. For each passage, it has a
variant for each defect type that applies: the passage with a small change
that puts one defect into the text, at a known place. This script measures
two things: the share of the variants of a defect type in which a check of
the readings gives a finding at the place of the defect, and the number of
findings of these checks in the clean passages. Three defect types are
defects of an inference: the checks of tier T4 find them in a reading with
forms, and `measure` runs the proofs of such a reading with Lean.

The readers are no part of the script. `prepare` gives the terms of the
passages to the lexicon of a workspace, and opens each text as a document of
the workspace. Blind readers then read each document through the MCP server.
`measure` reads the findings of the workspace.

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
"""The directory of the set: a file for each passage, and the file of the variants."""

VARIANTS = "variants.json"
"""The file of the variants, in the directory of a set."""

INDEX = "e3.json"
"""The file of a workspace that has the handle of each document of the set."""

TERMS = "terms.json"
"""The file of the terms, in the directory of a set: for each passage, the word of the term
that the passage defines. The checks of the definitions read the words with the register
`technical`, so `prepare` gives each of these words this register."""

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
"""The defect types of the set: for each, the checks whose finding at the place of the
defect is a detection. The set has the types for which this build has a check. The two
checks of a definition are at the use of a term that no unit defined before it: a reader
who finds a definition after the use gives the one, and a reader who finds none gives the
other. The last three types are defects of an inference: the checks of tier T4 find them in
a reading with forms."""


@dataclass(frozen=True, slots=True)
class Group:
    """The defect types that have one proposal of the specification, section 17.3."""

    name: str
    """What the defects of the group are about, as the specification names them."""
    milestone: str
    proposal: float | None
    """The rate of detection that the specification proposes for the milestone, if it
    proposes one."""
    defects: tuple[str, ...]


GROUPS = (
    Group("reference and attribution", "M3", 0.6, ("ambiguous-pronoun", "unclear-attribution")),
    Group(
        "definition, promise and supposition",
        "M4",
        0.8,
        ("deleted-definition", "late-definition", "open-supposition", "unkept-promise"),
    ),
    Group(
        "premise, quantifier and sense",
        "M5",
        None,
        ("dropped-premise", "quantifier-shift", "sense-shift"),
    ),
)
"""The groups of the defect types, in the order of their milestones."""

READINGS = ("READ-", "OBL-", "DIFF-", "ARG-", "LOG-")
"""The starts of the ids of the checks of the readings: those of the uptake (tier T2), those
of the coherence of a text (tier T3) and those of the validity of the steps (tier T4). The
tool `check` names the checks of tier T3."""

VALIDITY = "LOG-"
"""The start of the ids of the checks of the validity of the steps: those of tier T4."""

PROFILE = "specialist"
"""The profile of the reader that the checks of the coherence assume: that of the tools when
a caller names none."""

DECIDER = "e3"
"""The name under which `prepare` gives the registers of the terms to the lexicon."""

PASSAGES = 30
MIN_WORDS = 150
MAX_WORDS = 300
"""The size of the set, and the size of a passage in words (the specification)."""

FRESH_READERS = 2
"""A document is read when this number of fresh readers gave a complete reading of it."""

CLEAN_PROPOSAL = 4.0
"""The proposal of the specification, section 17.3, for milestone M3: the uptake findings for
each 1,000 words of the clean passages. The owner sets the thresholds."""

MARK = re.compile(r"\[\[(.+?)\]\]")
"""The mark of the words of a defect in the text of a place: `[[it]]`."""

WORD = re.compile(r"\w+(?:[-'\N{RIGHT SINGLE QUOTATION MARK}]\w+)*")
"""A word of a text, for the size of a passage."""


class SetError(Exception):
    """A fault of the set or of the workspace that stops the script. The message says why."""


@dataclass(frozen=True, slots=True)
class Item:
    """One text of the set: a clean passage, or a variant with a defect."""

    name: str
    """The name of the passage, or the name of the passage and the defect type."""
    passage: str
    """The name of the passage."""
    defect: str | None
    """The defect type of a variant. A clean passage has none."""
    text: str
    sites: tuple[tuple[int, int], ...]
    """The places of the defect: for each, the first character and the character after the
    last one. A check that finds the defect gives a finding at one of them."""


def word_count(text: str) -> int:
    """Return the number of words of a text."""
    return len(WORD.findall(text))


def variant_of(passage: str, clean: str | None, entry: Json) -> Item:
    """Return the variant that an entry of the file of the variants describes.

    `clean` is the text of the passage `passage`, or `None` if the set has no
    such passage. The variant is the passage with each edit of the entry: the
    text `old` of an edit is in the passage one time, and the text `new`
    takes its place. A place of the entry is some words of the variant with
    the marks `[[` and `]]` around the words of the defect.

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
    """Return the texts of the set in the directory `corpus`.

    The clean passages are the files with the ending `.md`, in the order of
    their names. Each passage is before its variants, and the variants of a
    passage are in the order of the defect types.

    Raises:
        SetError: An entry of the file of the variants describes no variant.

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
    """Return the term of each passage of the set in the directory `corpus`."""
    return cast("dict[str, str]", json.loads((corpus / TERMS).read_text(encoding="utf-8")))


def term_faults(clean: Sequence[Item], terms: Mapping[str, str]) -> list[str]:
    """Return the faults of the terms of the clean passages `clean`.

    Each passage has one term. The term is a word of its passage, and of no
    other passage: a word with the register `technical` raises a question in
    each document that has it.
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
    """Return what the texts `items` and the terms lack to be the set of the specification.

    The set has 30 passages of 150 to 300 words. Each passage has one variant
    of each defect type, and one term.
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
    """Return the place of some characters of the source of a document: a paragraph and words.

    The records of the workspace have the bytes of each block in the source,
    and the bytes of each token in its block.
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
    """Return the structured content of the result of a tool of the server.

    Raises:
        SetError: The tool gave an error.

    """
    result = await client.call_tool(tool, arguments)
    if result.is_error:
        message = f"The tool {tool} gave an error: {result.content}"
        raise SetError(message)
    return cast("Json", result.structured_content)


async def prepare(chosen: server.Settings, corpus: Path) -> list[Json]:
    """Open each text of the set in `corpus` as a document of a workspace.

    The lexicon of the workspace first gets the register `technical` for the
    term of each passage. The result has an entry for each text: its name,
    its passage, its defect type, the handle of its document, its paragraphs
    with a word, its number of words, and the place of each site as a
    paragraph and a span of words. The file `e3.json` of the workspace gets
    the entries.

    Raises:
        SetError: The workspace has the documents of a set.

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
    """Return the fresh readers with a complete reading of a document, in the order of the names.

    A reading is complete if it reads each paragraph with a word and has no
    open obligation. `report` is the report of the document, as JSON.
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
    """Say whether enough fresh readers gave a complete reading of a document."""
    return len(complete_readers(entry, report)) >= FRESH_READERS


def findings_of(report: Json) -> list[Json]:
    """Return the findings of the checks of the readings in a report.

    A finding with the flag `not-independent` rests only on a reading of the
    drafting session, so it does not count.
    """
    found = [item for group in report["paragraphs"] for item in group["findings"]]
    return [
        item
        for item in [*found, *report["document"]]
        if item["check"].startswith(READINGS) and "not-independent" not in item["flags"]
    ]


async def run_proofs(client: Client, chosen: server.Settings, doc: str) -> None:
    """Run the proof files that the verdicts of the readings of a document wait for.

    A report runs no proof file. So, for each reader of the document with
    forms, the measure first calls `check` with the tier T4: the server then
    runs Lean, and it keeps the runs with the document.
    """
    for reader, record in store.load_readings(chosen.workspace, doc).items():
        if "forms" in cast("Json", record):
            arguments = {"doc": doc, "reader": reader, "tiers": ["T4"], "profile": PROFILE}
            await call(client, "check", arguments)


async def coherence_checks(client: Client, entry: Json, report: Json) -> frozenset[str]:
    """Return the ids of the checks of the coherence of a text: those of tier T3.

    The tool `check` names them in each result. `report` is the report of the
    document of `entry`, which a fresh reader read.
    """
    reader = next(item["id"] for item in report["readers"] if item["independence"] == "fresh")
    arguments = {"doc": entry["doc"], "reader": reader, "tiers": ["T3"], "profile": PROFILE}
    return frozenset(cast("list[str]", (await call(client, "check", arguments))["checks"]))


def by_check(checks: Sequence[str]) -> Json:
    """Return the number of findings of each check, in the order of the ids."""
    return {check: checks.count(check) for check in sorted(set(checks))}


def is_detected(entry: Json, findings: Sequence[Json]) -> bool:
    """Say whether a listed check gives a finding at a place of the defect of a variant.

    A finding is at a place if it is in the paragraph of the place and has a
    word of the place.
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
    """Return the measures of the set for the readings of a workspace.

    The result has the number of documents and of documents that are read,
    the names of those that are not read, and for each defect type the
    variants that are read, with the names of those in which the defect is
    detected and of those in which it is missed. For the clean passages that
    are read, it has their words, their uptake findings by check, the
    findings of the checks of the coherence by check, and those of the checks
    of the validity by check.

    Raises:
        SetError: The workspace has no documents of a set.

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
"""The number of standard deviations of a 95% interval of the normal distribution."""


def interval(detected: int, read: int) -> tuple[float, float]:
    """Return the 95% interval of the rate `detected / read`: the score interval of Wilson.

    The set is small, so a rate is not exact: with 18 of 30 variants, the
    interval is from 0.42 to 0.75.
    """
    share = detected / read
    scale = 1 + Z**2 / read
    centre = (share + Z**2 / (2 * read)) / scale
    half = Z * math.sqrt(share * (1 - share) / read + Z**2 / (4 * read**2)) / scale
    return max(0.0, centre - half), min(1.0, centre + half)


def rate_text(detected: int, read: int) -> str:
    """Return the share of the variants that are read in which the defect is detected."""
    if not read:
        return f"{detected} of {counted(read, 'variant')}, no rate"
    low, high = interval(detected, read)
    return (
        f"{detected} of {counted(read, 'variant')}, rate {detected / read:.2f} "
        f"(95% interval {low:.2f} to {high:.2f})"
    )


def rate_of(findings: int, words: int) -> str:
    """Return the number of findings for each 1,000 words of a text, as text."""
    return f"{1000 * findings / words:.1f} for each 1,000 words"


def checks_text(checks: Json) -> str:
    """Return the number of findings of each check in brackets, or no text for no finding."""
    named = ", ".join(f"{check} {count}" for check, count in checks.items())
    return f" ({named})" if named else ""


def render(result: Json) -> str:
    """Return the measures of `measure` as text for a reader."""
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
        proposal = (
            "The specification has no proposal for these types."
            if group.proposal is None
            else f"The proposal of the specification for {group.milestone} is "
            f"{group.proposal:.2f} at least."
        )
        lines.append(
            f"- The {group.name} defects together: {rate_text(detected, read)}. {proposal}"
        )
    lines.append("")
    if not clean["read"]:
        return "\n".join([*lines, "Clean passages: no passage is read."])
    size = f"{clean['words']} words of {counted(clean['read'], 'passage')}"
    lines += [
        (
            f"Clean passages: {counted(clean['findings'], 'uptake finding')} in {size}, "
            f"{rate_of(clean['findings'], clean['words'])}{checks_text(clean['checks'])}. The "
            f"proposal of the specification for M3 is {CLEAN_PROPOSAL:.1f} at most."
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
    """Return the size of the set in `corpus` with its faults as text, and whether it has none.

    Raises:
        SetError: An entry of the file of the variants describes no variant.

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
