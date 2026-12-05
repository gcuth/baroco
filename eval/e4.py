"""Evaluation set E4 of the specification, section 17.2: the agreement of readers.

The set has 40 passages of philosophy prose: the 30 clean passages of the set
E3, and 10 more. Two fresh readers read each passage, a statistical parser
gives its rows for each paragraph, and a person answers a sample of 100
obligations. This script measures how frequently the readers agree: the two
fresh readers by kind of obligation, their chains, the rows of a syntax
reader and of the parser, and the person with each of the two fresh readers.
It then says whether readers of one model agree with each other more than
with the person (the falsification condition F5 of the specification).

The readers are no part of the script. `prepare` opens each passage as a
document of a workspace. `parse` runs the parser of the server on each
paragraph. `sample` chooses the obligations for the person. `measure` reads
the readings and the annotations of the workspace.

Usage, from the root of the repository:

    uv run --project mcp python eval/e4.py check
    uv run --project mcp python eval/e4.py prepare WORKSPACE
    uv run --project mcp python eval/e4.py parse WORKSPACE
    uv run --project mcp python eval/e4.py sample WORKSPACE
    uv run --project mcp python eval/e4.py measure WORKSPACE
"""

import argparse
import hashlib
import json
import os
import sys
from collections.abc import Collection, Mapping, Sequence
from itertools import combinations
from pathlib import Path
from typing import Any, cast

import anyio
from baroco_mcp import parser, server, store
from mcp import Client

import e3

Json = dict[str, Any]

CORPUS = Path(__file__).resolve().parent / "corpora" / "e4"
"""The directory of the passages that only this set has."""

INDEX = "e4.json"
"""The file of a workspace with the handle of the document of each passage."""

SAMPLE = "e4-sample.json"
"""The file of a workspace with the obligations for the person."""

PASSAGES = 40
SAMPLE_SIZE = 100
"""The sizes of the specification, section 17.2: the passages, and the sampled obligations."""

SEED = "e4"
"""The text that makes the order of the sample. The same seed gives the same sample."""

ANSWERS = ("REF", "CONN", "ATTR", "QUEST", "SCOPE", "MODAL")
"""The kinds of obligation whose answers `diff` compares with a rule of agreement."""

PARSER = "parser"
"""The name of the parser as a reader of the syntax layer."""

EXCESS = 0.10
"""The condition F5 of the specification, section 19: the agreement of the two fresh readers
is higher than their mean agreement with the person by this much or more."""

Mention = tuple[str, int, int]
"""A mention of a chain: its paragraph, its first word and the word after its last one."""

Row = tuple[str, int | None, str]
"""A row of an annotation: its part of speech, the number of its head in the paragraph (none
for a root), and its relation."""


# ---------------------------------------------------------------- the set


def load(corpus: Path, clean: Path = e3.CORPUS) -> list[tuple[str, str]]:
    """Return the passages of the set: the name and the text of each one.

    The first passages are the clean passages of the set E3 in the directory
    `clean`. The other passages are the files with the ending `.md` in the
    directory `corpus`, in the order of their names.
    """
    first = [(item.name, item.text) for item in e3.load(clean) if item.defect is None]
    own = [(path.stem, path.read_text(encoding="utf-8")) for path in sorted(corpus.glob("*.md"))]
    return first + own


def faults(passages: Sequence[tuple[str, str]]) -> list[str]:
    """Return the faults of the set, as text: an empty list for a set with no fault."""
    found: list[str] = []
    if len(passages) != PASSAGES:
        found.append(f"The set has {e3.counted(len(passages), 'passage')}, and not {PASSAGES}.")
    names = [name for name, _ in passages]
    found += [
        f"Two passages have the name {name}."
        for name in sorted({n for n in names if names.count(n) > 1})
    ]
    texts = [text for _, text in passages]
    found += [
        f"The passage {name} has the text of another passage."
        for index, (name, text) in enumerate(passages)
        if text in texts[:index]
    ]
    for name, text in passages:
        words = e3.word_count(text)
        if not e3.MIN_WORDS <= words <= e3.MAX_WORDS:
            found.append(
                f"The passage {name} has {words} words: a passage has {e3.MIN_WORDS} to "
                f"{e3.MAX_WORDS} words."
            )
    return found


def check(corpus: Path, clean: Path = e3.CORPUS) -> tuple[str, bool]:
    """Return the size of the set with its faults as text, and whether it has none."""
    passages = load(corpus, clean)
    found = faults(passages)
    words = sum(e3.word_count(text) for _, text in passages)
    head = f"E4: {e3.counted(len(passages), 'passage')}, {words} words. " + (
        f"{e3.counted(len(found), 'fault')}." if found else "No fault."
    )
    return "\n".join([head, *found]), not found


# ---------------------------------------------------------------- the workspace


def entries_of(chosen: server.Settings) -> list[Json]:
    """Return the entries of the documents of the set in a workspace.

    Raises:
        SetError: The workspace has no documents of the set.

    """
    index = chosen.workspace / INDEX
    if not index.exists():
        message = f"The workspace {chosen.workspace} has no file {INDEX}. Call prepare first."
        raise e3.SetError(message)
    return cast("list[Json]", json.loads(index.read_text(encoding="utf-8")))


async def prepare(chosen: server.Settings, corpus: Path, clean: Path = e3.CORPUS) -> list[Json]:
    """Open each passage of the set as a document of a workspace.

    The result has an entry for each passage: its name, the handle of its
    document, its paragraphs with a word, and its number of words. The file
    `e4.json` of the workspace gets the entries.

    Raises:
        SetError: The workspace has the documents of a set.

    """
    index = chosen.workspace / INDEX
    if index.exists():
        message = (
            f"The workspace {chosen.workspace} has the documents of a set: it has the file "
            f"{INDEX}. Use a new directory."
        )
        raise e3.SetError(message)
    entries: list[Json] = []
    async with Client(server.build_server(chosen)) as client:
        for name, text in load(corpus, clean):
            opened = await e3.call(client, "doc_open", {"text": text, "title": f"e4-{name}"})
            paras = [para for para in cast("list[Json]", opened["paras"]) if para["words"]]
            entries.append(
                {
                    "passage": name,
                    "doc": str(opened["doc"]),
                    "paras": [para["id"] for para in paras],
                    "words": sum(para["words"] for para in paras),
                }
            )
    index.write_text(json.dumps(entries, indent=2) + "\n", encoding="utf-8")
    return entries


async def parse(chosen: server.Settings) -> list[Json]:
    """Run the parser of the server on each paragraph of each document of the set.

    The rows of the parser are the annotation of the reader `parser`. The
    result has, for each paragraph, its document and whether the checks of an
    annotation accepted the rows.

    Raises:
        SetError: The workspace has no documents of the set, or the server has no parser.

    """
    entries = entries_of(chosen)
    if not chosen.parser:
        message = (
            f"The server has no parser. Set the environment variable {parser.VARIABLE} to the "
            "command of a parser of Universal Dependencies."
        )
        raise e3.SetError(message)
    done: list[Json] = []
    async with Client(server.build_server(chosen)) as client:
        for entry in entries:
            for para in entry["paras"]:
                arguments = {"doc": entry["doc"], "para": para, "reader": PARSER}
                put = await e3.call(client, "syntax_parse", arguments)
                done.append({"doc": entry["doc"], "para": para, "accepted": put["accepted"]})
    return done


def sample_order(passage: str, obligation: str) -> str:
    """Return the key of an obligation in the order of the sample.

    The key is a hash of the seed, the passage and the id of the obligation:
    the order has no pattern, and it is the same in each run.
    """
    return hashlib.sha256(f"{SEED}:{passage}:{obligation}".encode()).hexdigest()


async def sample(chosen: server.Settings, size: int = SAMPLE_SIZE) -> list[Json]:
    """Choose the obligations of the set for the person, and write them to the workspace.

    The obligations are those of the kinds whose answers have a rule of
    agreement. The sample has `size` of them, or each of them if the set has
    fewer, in the order of the passages and of the text. The file
    `e4-sample.json` of the workspace gets the sample.

    Raises:
        SetError: The workspace has no documents of the set.

    """
    entries = entries_of(chosen)
    found: list[Json] = []
    async with Client(server.build_server(chosen)) as client:
        for number, entry in enumerate(entries):
            arguments = {"doc": entry["doc"], "kinds": list(ANSWERS)}
            listed = await e3.call(client, "obligations", arguments)
            found += [
                {
                    "number": number,
                    "passage": entry["passage"],
                    "doc": entry["doc"],
                    **{name: item[name] for name in ("id", "kind", "para", "span", "question")},
                }
                for item in cast("list[Json]", listed["obligations"])
            ]
    found.sort(key=lambda item: sample_order(item["passage"], item["id"]))
    chosen_items = sorted(
        found[:size], key=lambda item: (item["number"], item["para"], item["span"])
    )
    items = [
        {name: value for name, value in item.items() if name != "number"} for item in chosen_items
    ]
    (chosen.workspace / SAMPLE).write_text(json.dumps(items, indent=2) + "\n", encoding="utf-8")
    return items


# ---------------------------------------------------------------- the measures of agreement


def f1(first: Collection[object], second: Collection[object]) -> float:
    """Return the F1 measure of two sets.

    The measure is 1 for two equal sets, and 0 for two sets with no item in
    common. Two empty sets agree, so their measure is 1.
    """
    one, other = set(first), set(second)
    if not one and not other:
        return 1.0
    common = len(one & other)
    return 2 * common / (len(one) + len(other))


def mentions_of(reading: Mapping[str, Any]) -> list[list[Mention]]:
    """Return the mentions of each chain of the record of a reading."""
    return [
        [(mention["para"], *mention["span"]) for mention in chain["mentions"]]
        for chain in reading.get("chains", [])
    ]


def links_of(chains: Sequence[Sequence[Mention]]) -> set[tuple[Mention, Mention]]:
    """Return the coreference links of some chains: each two mentions of one chain."""
    return {
        (min(pair), max(pair)) for chain in chains for pair in combinations(sorted(set(chain)), 2)
    }


def rows_of(conllu: str) -> list[Row]:
    """Return the rows of the CoNLL-U text of an annotation that the executable accepted.

    A row has its part of speech, the number of its head in the paragraph and
    its relation. A comment, a blank line and a range line are no rows.
    """
    rows: list[Row] = []
    first = 0
    for line in conllu.split("\n"):
        columns = line.split("\t")
        if line.startswith("#") or len(columns) < 8 or not columns[0].isdigit():  # noqa: PLR2004
            continue
        if columns[0] == "1":
            first = len(rows)
        head = int(columns[6])
        rows.append((columns[3], None if head == 0 else first + head - 1, columns[7]))
    return rows


def syntax_agreement(first: Sequence[Row], second: Sequence[Row]) -> Json:
    """Return the agreement of two annotations of one paragraph, as numbers of words.

    The result has the number of words, the words with the same part of
    speech, the words that neither annotation takes as a punctuation mark,
    and of these the words with the same head and the words with the same
    head and the same relation.
    """
    pairs = list(zip(first, second, strict=True))
    attached = [(one, other) for one, other in pairs if "PUNCT" not in {one[0], other[0]}]
    return {
        "words": len(pairs),
        "upos": sum(1 for one, other in pairs if one[0] == other[0]),
        "attached": len(attached),
        "head": sum(1 for one, other in attached if one[1] == other[1]),
        "labelled": sum(1 for one, other in attached if one[1:] == other[1:]),
    }


def added(total: dict[str, int], more: Mapping[str, int]) -> None:
    """Add the numbers of `more` to the numbers of `total`, by their names."""
    for name, number in more.items():
        total[name] = total.get(name, 0) + number


def syntax_of(annotations: Mapping[str, Any]) -> tuple[str, Json] | None:
    """Return the agreement of the parser with a reader for the annotations of a document.

    `annotations` has the text of each annotation, by reader and paragraph.
    The reader is the first one in the order of the names that is not the
    parser. The numbers are for the paragraphs that the two annotated. There
    is no result if the document has no such paragraph.
    """
    others = sorted(name for name in annotations if name != PARSER)
    if PARSER not in annotations or not others:
        return None
    total: dict[str, int] = {"paras": 0}
    for para, text in sorted(annotations[others[0]].items()):
        if para in annotations[PARSER]:
            added(total, {"paras": 1})
            added(total, syntax_agreement(rows_of(text), rows_of(annotations[PARSER][para])))
    return (others[0], total) if total["paras"] else None


async def rates_of(client: Client, doc: str, first: str, second: str) -> dict[str, int]:
    """Return the agreement of two readers of a document about answers with a rule.

    The result has the number of answers that `diff` compared, and the number
    of them that agree.
    """
    arguments = {"doc": doc, "a": first, "b": second, "kinds": list(ANSWERS)}
    rates = cast("list[Json]", (await e3.call(client, "diff", arguments))["rates"])
    return {
        "compared": sum(rate["compared"] for rate in rates),
        "agreed": sum(rate["agreed"] for rate in rates),
    }


async def measure(chosen: server.Settings) -> Json:
    """Return the measures of the set for the readings and the annotations of a workspace.

    A document is read if two fresh readers gave a complete reading of it:
    the first two in the order of their names are its pair. The result has
    the agreement of the pairs by kind, the mean agreement of their chains,
    the agreement of the parser with a syntax reader, and the agreement of
    each person with the two readers of a pair.

    Raises:
        SetError: The workspace has no documents of the set.

    """
    entries = entries_of(chosen)
    kinds: dict[str, dict[str, int]] = {}
    chains: list[tuple[float, float]] = []
    syntax: dict[str, int] = {}
    readers: set[str] = set()
    person: list[dict[str, int]] = [{}, {}]
    read = 0
    async with Client(server.build_server(chosen)) as client:
        for entry in entries:
            doc = entry["doc"]
            found = syntax_of(store.load_annotations(chosen.workspace, doc))
            if found is not None:
                readers.add(found[0])
                added(syntax, found[1])
            arguments = {"doc": doc, "format": "json"}
            report = cast("Json", (await e3.call(client, "report", arguments))["report"])
            pair = e3.complete_readers(entry, report)[: e3.FRESH_READERS]
            if len(pair) < e3.FRESH_READERS:
                continue
            read += 1
            compared = await e3.call(client, "diff", {"doc": doc, "a": pair[0], "b": pair[1]})
            for rate in cast("list[Json]", compared["rates"]):
                added(
                    kinds.setdefault(rate["kind"], {}),
                    {"compared": rate["compared"], "agreed": rate["agreed"]},
                )
            first, second = (
                mentions_of(store.load_reading(chosen.workspace, doc, name) or {}) for name in pair
            )
            spans = f1(
                [m for chain in first for m in chain], [m for chain in second for m in chain]
            )
            chains.append((spans, f1(links_of(first), links_of(second))))
            people = sorted(item["id"] for item in report["readers"] if item["role"] == "human")
            for name in people:
                for index, reader in enumerate(pair):
                    added(person[index], await rates_of(client, doc, name, reader))
    return {
        "documents": {"all": len(entries), "read": read},
        "kinds": [{"kind": kind, **numbers} for kind, numbers in kinds.items()],
        "chains": {
            "documents": len(chains),
            "mentions": sum(spans for spans, _ in chains) / len(chains) if chains else None,
            "links": sum(links for _, links in chains) / len(chains) if chains else None,
        },
        "syntax": {"readers": sorted(readers), **syntax},
        "person": [{"compared": 0, "agreed": 0} | numbers for numbers in person],
    }


# ---------------------------------------------------------------- the text of the measures


def rate_text(agreed: int, compared: int) -> str:
    """Return a number of agreements as text, with its rate and the interval of the rate."""
    if not compared:
        return "nothing to compare"
    low, high = e3.interval(agreed, compared)
    return (
        f"{agreed} of {compared}, rate {agreed / compared:.2f} "
        f"(95% interval {low:.2f} to {high:.2f})"
    )


def answers_of(result: Json) -> tuple[int, int]:
    """Return the agreement of the pairs about answers with a rule: agreed, and compared."""
    own = [item for item in result["kinds"] if item["kind"] in ANSWERS]
    return sum(item["agreed"] for item in own), sum(item["compared"] for item in own)


def person_lines(result: Json) -> list[str]:
    """Return the lines about the person, and about the condition F5 of the specification."""
    first, second = result["person"]
    agreed, compared = answers_of(result)
    if not (first["compared"] and second["compared"] and compared):
        return [
            "Person: no answer of a person to an obligation that the two fresh readers answered."
        ]
    rates = [numbers["agreed"] / numbers["compared"] for numbers in (first, second)]
    mean = sum(rates) / len(rates)
    excess = agreed / compared - mean
    verdict = "occurs" if excess >= EXCESS else "does not occur"
    with_first = rate_text(first["agreed"], first["compared"])
    with_second = rate_text(second["agreed"], second["compared"])
    return [
        f"Person and the first reader of each pair: {with_first}.",
        f"Person and the second reader of each pair: {with_second}.",
        (
            f"F5: the agreement of the two fresh readers is {agreed / compared:.2f}, and their "
            f"mean agreement with the person is {mean:.2f}. The difference is "
            f"{100 * excess:.0f} points: the condition F5 {verdict} (10 points or more)."
        ),
    ]


def render(result: Json) -> str:
    """Return the measures of `measure` as text for a reader."""
    documents = result["documents"]
    lines = [
        (
            f"E4: {e3.counted(documents['all'], 'document')}. Read by 2 fresh readers, with no "
            f"open obligation: {documents['read']}."
        ),
        "",
        "Agreement of the two fresh readers, by kind:",
    ]
    lines += [
        f"- {item['kind']}: {rate_text(item['agreed'], item['compared'])}."
        for item in result["kinds"]
    ]
    lines.append(
        f"- The answers with a rule of agreement together: {rate_text(*answers_of(result))}."
    )
    chains = result["chains"]
    if chains["documents"]:
        lines.append(
            "Chains of the two fresh readers, mean of "
            f"{e3.counted(chains['documents'], 'document')}: mentions F1 "
            f"{chains['mentions']:.2f}, coreference links F1 {chains['links']:.2f}."
        )
    syntax = result["syntax"]
    if syntax.get("words"):
        lines.append(
            f"Syntax: the parser and the readers {', '.join(syntax['readers'])}, "
            f"{e3.counted(syntax['paras'], 'paragraph')}. Part of speech: "
            f"{rate_text(syntax['upos'], syntax['words'])}. Head: "
            f"{rate_text(syntax['head'], syntax['attached'])}. Head and relation: "
            f"{rate_text(syntax['labelled'], syntax['attached'])}."
        )
    else:
        lines.append("Syntax: no paragraph has the rows of the parser and of another reader.")
    return "\n".join([*lines, *person_lines(result)])


# ---------------------------------------------------------------- the commands


def settings_for(home: Path, environ: Mapping[str, str]) -> server.Settings:
    """Return the settings of a server for the workspace `home`, with the parser of `environ`."""
    own = {store.HOME_VARIABLE: str(home)}
    if parser.VARIABLE in environ:
        own[parser.VARIABLE] = environ[parser.VARIABLE]
    return server.settings(own, home)


def run(command: str, chosen: server.Settings, corpus: Path) -> str:
    """Run a command of the script on a workspace, and return its text."""
    if command == "prepare":
        entries = anyio.run(prepare, chosen, corpus)
        opened = e3.counted(len(entries), "document")
        lines = [f"Opened {opened} in {chosen.workspace}. The file {INDEX} has their handles."]
        return "\n".join([*lines, *(f"{entry['passage']}\t{entry['doc']}" for entry in entries)])
    if command == "parse":
        done = anyio.run(parse, chosen)
        accepted = sum(1 for item in done if item["accepted"])
        return f"Parsed {e3.counted(len(done), 'paragraph')}: the rows of {accepted} are accepted."
    if command == "sample":
        items = anyio.run(sample, chosen)
        lines = [f"Sampled {e3.counted(len(items), 'obligation')}. The file {SAMPLE} has them."]
        return "\n".join(
            [*lines, *(f"{item['doc']}\t{item['id']}\t{item['question']}" for item in items)]
        )
    return render(anyio.run(measure, chosen))


def main(argv: Sequence[str]) -> int:
    """Run a command of the script, and return its exit code."""
    arguments = argparse.ArgumentParser(prog="e4.py", description="Evaluation set E4.")
    commands = arguments.add_subparsers(dest="command", required=True)
    for name, text in (
        ("check", "Read the set and say what it has."),
        ("prepare", "Open each passage of the set as a document of a workspace."),
        ("parse", "Run the parser of the server on each paragraph of the set."),
        ("sample", "Choose the obligations that a person answers."),
        ("measure", "Print the measures for the readings of a workspace."),
    ):
        command = commands.add_parser(name, help=text)
        if name != "check":
            command.add_argument("workspace", type=Path, help="The directory of the workspace.")
        if name in {"check", "prepare"}:
            command.add_argument("--corpus", type=Path, default=CORPUS, help="The set.")
    chosen = arguments.parse_args(argv)
    try:
        if chosen.command == "check":
            text, is_sound = check(chosen.corpus)
            sys.stdout.write(text + "\n")
            return 0 if is_sound else 1
        home = cast("Path", chosen.workspace).resolve()
        corpus = cast("Path", getattr(chosen, "corpus", CORPUS))
        sys.stdout.write(run(chosen.command, settings_for(home, os.environ), corpus) + "\n")
    except e3.SetError as fault:
        sys.stdout.write(f"{fault}\n")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
