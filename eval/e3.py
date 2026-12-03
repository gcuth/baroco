"""Evaluation set E3 of the specification, section 17.2: seeded defects in clean passages.

The set has clean passages of argumentative prose. For each passage, it has a
variant for each defect type that applies: the passage with a small change
that puts one defect into the text, at a known place. This script measures
two things: the share of the variants of a defect type in which a check of
tier T2 gives a finding at the place of the defect, and the number of uptake
findings in the clean passages.

The readers are no part of the script. `prepare` opens each text as a
document of a workspace. Blind readers then read each document through the
MCP server. `measure` reads the findings of the workspace.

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
from collections.abc import Sequence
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

DEFECTS: dict[str, tuple[str, ...]] = {
    "ambiguous-pronoun": ("DIFF-REF",),
    "unclear-attribution": ("DIFF-ATTR", "DIFF-UNIT"),
}
"""The defect types of the set: for each, the checks whose finding at the place of the
defect is a detection. The set has the types for which this build has a check."""

UPTAKE = ("READ-", "OBL-", "DIFF-")
"""The starts of the ids of the checks of tier T2: their findings are the uptake findings."""

PASSAGES = 30
MIN_WORDS = 150
MAX_WORDS = 300
"""The size of the set, and the size of a passage in words (the specification)."""

FRESH_READERS = 2
"""A document is read when this number of fresh readers gave a complete reading of it."""

DETECTION_PROPOSAL = 0.6
CLEAN_PROPOSAL = 4.0
"""The proposals of the specification, section 17.3, for milestone M3: the rate of detection
of the reference and attribution defects, and the uptake findings for each 1,000 words of
the clean passages. The owner sets the thresholds."""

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


def faults(items: Sequence[Item]) -> list[str]:
    """Return what the texts `items` lack to be the set of the specification.

    The set has 30 passages of 150 to 300 words, and each passage has one
    variant of each defect type.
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
    return found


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

    The result has an entry for each text: its name, its passage, its defect
    type, the handle of its document, its paragraphs with a word, its number
    of words, and the place of each site as a paragraph and a span of words.
    The file `e3.json` of the workspace gets the entries.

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
    async with Client(server.build_server(chosen)) as client:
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


def is_read(entry: Json, report: Json) -> bool:
    """Say whether enough fresh readers gave a complete reading of a document.

    A reading is complete if it reads each paragraph with a word and has no
    open obligation. `report` is the report of the document, as JSON.
    """
    fresh = {reader["id"] for reader in report["readers"] if reader["independence"] == "fresh"}
    complete = [
        reading
        for reading in report["readings"]
        if reading["reader"] in fresh
        and set(entry["paras"]) <= set(reading["scope"])
        and not any(kind["open"] for kind in reading["obligations"])
    ]
    return len(complete) >= FRESH_READERS


def findings_of(report: Json) -> list[Json]:
    """Return the findings of a report that are a sign of what the text says to a reader.

    A finding with the flag `not-independent` rests only on a reading of the
    drafting session, so it does not count.
    """
    found = [item for group in report["paragraphs"] for item in group["findings"]]
    return [
        item for item in [*found, *report["document"]] if "not-independent" not in item["flags"]
    ]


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
    are read, it has their words and their uptake findings, by check.

    Raises:
        SetError: The workspace has no documents of a set.

    """
    index = chosen.workspace / INDEX
    if not index.exists():
        message = f"The workspace {chosen.workspace} has no file {INDEX}. Call prepare first."
        raise SetError(message)
    entries = cast("list[Json]", json.loads(index.read_text(encoding="utf-8")))
    read: list[tuple[Json, list[Json]]] = []
    async with Client(server.build_server(chosen)) as client:
        for entry in entries:
            response = await call(client, "report", {"doc": entry["doc"], "format": "json"})
            report = cast("Json", response["report"])
            if is_read(entry, report):
                read.append((entry, findings_of(report)))
    names = {entry["item"] for entry, _ in read}
    clean = [(entry, found) for entry, found in read if entry["defect"] is None]
    uptake = [
        item["check"] for _, found in clean for item in found if item["check"].startswith(UPTAKE)
    ]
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
            "checks": {check: uptake.count(check) for check in sorted(set(uptake))},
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
    for defect in result["defects"]:
        missed = f" Not detected: {', '.join(defect['missed'])}." if defect["missed"] else ""
        lines.append(
            f"- {defect['defect']} ({', '.join(defect['checks'])}): "
            f"{rate_text(len(defect['detected']), defect['read'])}.{missed}"
        )
    detected = sum(len(defect["detected"]) for defect in result["defects"])
    read = sum(defect["read"] for defect in result["defects"])
    lines += [
        (
            f"- Together: {rate_text(detected, read)}. The proposal of the specification for M3 is "
            f"{DETECTION_PROPOSAL:.2f} at least for the reference and attribution defects."
        ),
        "",
    ]
    if clean["read"]:
        by_check = ", ".join(f"{check} {count}" for check, count in clean["checks"].items())
        lines.append(
            f"Clean passages: {counted(clean['findings'], 'uptake finding')} in "
            f"{clean['words']} words of {counted(clean['read'], 'passage')}, "
            f"{1000 * clean['findings'] / clean['words']:.1f} for each 1,000 words"
            + (f" ({by_check})" if by_check else "")
            + f". The proposal of the specification for M3 is {CLEAN_PROPOSAL:.1f} at most."
        )
    else:
        lines.append("Clean passages: no passage is read.")
    return "\n".join(lines)


def check(corpus: Path) -> tuple[str, bool]:
    """Return the size of the set in `corpus` with its faults as text, and whether it has none.

    Raises:
        SetError: An entry of the file of the variants describes no variant.

    """
    items = load(corpus)
    found = faults(items)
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
