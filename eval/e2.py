"""Evaluation set E2: short arguments with a known status.

The set measures how often the checks of tier T4 reach a verdict, and shows
that no verdict is wrong. Each argument states its premises and conclusion
twice, as English sentences and as forms, and records its status: `valid` if
the premises entail the conclusion, `invalid` otherwise. The arguments fall
into three classes: propositional forms, forms with one-place predicates, and
forms with relations or identity.

The targets are a verdict for at least 0.70 of the arguments and no wrong
verdict.

The script has two commands:

* `check` reads the set and prints its size, or its faults.
* `measure WORKSPACE` opens each argument through the server's tools as a
  document with a reading, runs the checks of tier T4 with Lean, and prints
  the share of arguments with a verdict, the wrong verdicts, and the coverage
  of the tactic set.

The reading of an argument has a unit for each sentence, a proposition for
each unit, one step from the premises to the conclusion, and the forms of the
set. It answers no other obligation, because the verdict of a step does not
depend on the answers.
"""

import argparse
import json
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

CORPUS = Path(__file__).resolve().parent / "corpora" / "e2"
"""Directory of the set."""

ARGUMENTS = "arguments.json"
"""Name of the arguments file inside the set directory."""

CLASSES = ("propositional", "monadic", "relational")
"""Classes of argument, by their forms: forms with no quantifier and no term, forms with
one-place predicates, and forms with a relation or identity."""

STATUSES = ("valid", "invalid")
"""Statuses of an argument: its premises entail its conclusion, or they do not."""

SMALLEST = 60
"""The set must have at least this many arguments."""

BALANCE = 0.1
"""Largest allowed distance between one half and the share of valid arguments in the set."""

THRESHOLD = 0.7
"""Smallest share of the arguments that must get a verdict. The same value bounds the
coverage of the tactic set: if it proves a smaller share of the valid arguments that need a
proof, the logic needs a tableau prover."""

READER: Json = {
    "id": "e2",
    "role": "formaliser",
    "independence": "shared",
    "saw": ["text", "files"],
}
"""Record of the reader that the script submits, which takes its forms from the set."""

NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
"""A name in the language of the forms."""


class SetError(Exception):
    """A fault in the set, or a failed tool call."""


@dataclass(frozen=True, slots=True)
class Item:
    """An argument of the set."""

    name: str
    kind: str
    """Class of the argument."""
    status: str
    title: str
    """Short description of the argument."""
    text: str
    """The argument as text: one sentence for each premise, then the conclusion."""
    signature: Json
    premises: tuple[str, ...]
    conclusion: str


def load(corpus: Path) -> list[Item]:
    """Return the arguments of the set in `corpus`.

    Raises:
        SetError: The arguments file is missing, or it is not a list of records with the
            fields of an argument.

    """
    path = corpus / ARGUMENTS
    if not path.is_file():
        message = f"The set has no file {path}."
        raise SetError(message)
    try:
        records = cast("list[Json]", json.loads(path.read_text(encoding="utf-8")))
        return [
            Item(
                str(record["id"]),
                str(record["class"]),
                str(record["status"]),
                str(record["name"]),
                str(record["text"]),
                cast("Json", record["sig"]),
                tuple(str(form) for form in record["premises"]),
                str(record["conclusion"]),
            )
            for record in records
        ]
    except (ValueError, KeyError, TypeError) as fault:
        message = f"The file {path} is not a list of arguments: {fault!r}."
        raise SetError(message) from fault


def class_of(item: Item) -> str:
    """Return the class of an argument, as its signature and forms determine it."""
    preds = cast("dict[str, Json]", item.signature.get("preds") or {})
    arities = [int(pred["arity"]) for pred in preds.values()]
    forms = " ".join([*item.premises, item.conclusion])
    if any(arity > 1 for arity in arities) or "=" in forms:
        return "relational"
    return "monadic" if any(arity == 1 for arity in arities) else "propositional"


def item_faults(item: Item) -> list[str]:
    """Return the faults of one argument, as sentences."""
    found: list[str] = []
    if item.status not in STATUSES:
        found.append(f"The argument {item.name} has the status {item.status!r}.")
    if item.kind not in CLASSES:
        found.append(f"The argument {item.name} has the class {item.kind!r}.")
    elif item.kind != class_of(item):
        found.append(
            f"The argument {item.name} has the class {item.kind}, and its forms are "
            f"{class_of(item)}."
        )
    if not item.premises:
        found.append(f"The argument {item.name} has no premise.")
    return found


def faults(items: Sequence[Item]) -> list[str]:
    """Return the faults of a set of arguments, as sentences.

    A sound set has at least 60 arguments, each with a unique name, and about
    half of them are valid. Every class has both valid and invalid arguments,
    and the class of each argument matches its forms.
    """
    found: list[str] = []
    names = [item.name for item in items]
    found += [
        f"The name {name} is the name of more than one argument."
        for name in sorted({name for name in names if names.count(name) > 1})
    ]
    if len(items) < SMALLEST:
        found.append(f"The set has {len(items)} arguments: it needs {SMALLEST} or more.")
    valid = sum(1 for item in items if item.status == "valid")
    if items and abs(valid / len(items) - 0.5) > BALANCE:
        found.append(
            f"The set has {valid} valid arguments of {len(items)}: it needs about one half."
        )
    found += [fault for item in items for fault in item_faults(item)]
    for kind in CLASSES:
        for status in STATUSES:
            if not any(item.kind == kind and item.status == status for item in items):
                found.append(f"The set has no {status} argument of the class {kind}.")
    return found


def symbols_of(item: Item, form: str) -> list[str]:
    """Return the signature symbols that occur in a form, each once, in order of occurrence."""
    declared = {
        *cast("dict[str, Json]", item.signature.get("preds") or {}),
        *cast("dict[str, Json]", item.signature.get("consts") or {}),
    }
    return list(dict.fromkeys(name for name in NAME.findall(form) if name in declared))


def reading_of(item: Item, sentences: Sequence[Json]) -> Json:
    """Return the reading of an argument: its units, its map and its forms.

    `sentences` holds the paragraph and the span of each sentence of the text,
    in text order. The last sentence is the conclusion and the others are
    premises. The lexical map marks every symbol as implicit, because the
    script does not know which words express it.

    Raises:
        SetError: The text does not have one sentence for each premise and one for the
            conclusion.

    """
    props = [*(f"P{number}" for number in range(1, len(item.premises) + 1)), "C"]
    if len(sentences) != len(props):
        message = (
            f"The text of the argument {item.name} has {len(sentences)} sentences: it needs a "
            f"sentence for each of its {len(item.premises)} premises, and one for its conclusion."
        )
        raise SetError(message)
    forms = [*item.premises, item.conclusion]
    return {
        "reader": READER,
        "units": [
            {
                "id": f"u{number}",
                "para": sentence["para"],
                "span": sentence["span"],
                "force": "assert",
                "holder": "author",
                "ctx": "root",
                "props": [prop],
            }
            for number, (sentence, prop) in enumerate(zip(sentences, props, strict=True), start=1)
        ],
        "map": {
            "props": {
                prop: {"gloss": f"The sentence {number}."} for number, prop in enumerate(props, 1)
            },
            "steps": [
                {
                    "id": "s1",
                    "prems": props[:-1],
                    "concl": "C",
                    "mode": "deductive",
                    "marker": None,
                    "ctx": "root",
                }
            ],
            "thesis": "C",
        },
        "forms": {
            "sig": item.signature,
            "props": {
                prop: {
                    "form": form,
                    "lex": [{"sym": name, "implicit": True} for name in symbols_of(item, form)],
                }
                for prop, form in zip(props, forms, strict=True)
            },
        },
    }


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


async def judge(client: Client, item: Item) -> Json:
    """Return what tier T4 finds for an argument: its verdict, and what the verdict rests on.

    The argument becomes a workspace document with a reading, and the server
    runs the proof files of its step. The result holds the name, class and
    status of the argument, the verdict, and either the certificate of the
    verdict or the stage at which the procedure stopped.

    Raises:
        SetError: A tool returned an error, or the server rejected the reading.

    """
    opened = await call(client, "doc_open", {"text": item.text + "\n", "title": f"e2-{item.name}"})
    doc = str(opened["doc"])
    asked = await call(client, "obligations", {"doc": doc, "kinds": ["UNIT"]})
    sentences = [
        {"para": obligation["para"], "span": obligation["span"]}
        for obligation in cast("list[Json]", asked["obligations"])
    ]
    put = await call(client, "reading_put", {"doc": doc, **reading_of(item, sentences)})
    if not put["accepted"]:
        message = (
            f"The server did not accept the reading of the argument {item.name}: {put['text']}"
        )
        raise SetError(message)
    checked = await call(
        client, "check", {"doc": doc, "reader": READER["id"], "tiers": ["T4"], "steps": ["s1"]}
    )
    (step,) = cast("list[Json]", checked["steps"])
    return {
        "item": item.name,
        "class": item.kind,
        "status": item.status,
        "verdict": step["verdict"],
        "basis": step.get("certificate") or step.get("stage"),
    }


async def measure(chosen: server.Settings, corpus: Path) -> list[Json]:
    """Return what tier T4 finds for each argument of the set in `corpus`.

    The documents of the arguments go into the workspace of `chosen`.

    Raises:
        SetError: A fault in the set, or a failed tool call. It is raised after the session
            with the server closes, because an error raised inside the session reaches the
            caller with a different type.

    """
    results: list[Json] = []
    fault: SetError | None = None
    async with Client(server.build_server(chosen)) as client:
        try:
            results = [await judge(client, item) for item in load(corpus)]
        except SetError as caught:
            fault = caught
    if fault is not None:
        raise fault
    return results


def counted(count: int, noun: str) -> str:
    """Return a count with its noun: `1 argument`, `2 arguments`."""
    return f"{count} {noun}{'' if count == 1 else 's'}"


def share(part: int, whole: int) -> str:
    """Return a share as text: `17 of 20 (0.85)`, or `0 of 0` if the whole is empty."""
    return f"{part} of {whole}" + (f" ({part / whole:.2f})" if whole else "")


def summary(results: Sequence[Json]) -> Json:
    """Return the measures of the set, from what tier T4 finds for each argument.

    * `decided`: the number of arguments with a verdict other than `unknown`.
    * `wrong`: the arguments whose verdict is not their status.
    * `needed` and `proved`: the number of valid arguments that the truth
      table does not show to be valid, and how many of them the tactic set
      proves.
    """
    decided = [result for result in results if result["verdict"] != "unknown"]
    needed = [
        result
        for result in results
        if result["status"] == "valid" and result["basis"] not in {"table", "trivial"}
    ]
    return {
        "items": len(results),
        "valid": sum(1 for result in results if result["status"] == "valid"),
        "decided": len(decided),
        "wrong": [result["item"] for result in decided if result["verdict"] != result["status"]],
        "undecided": [
            (result["item"], result["basis"])
            for result in results
            if result["verdict"] == "unknown"
        ],
        "classes": {
            kind: (
                sum(1 for result in decided if result["class"] == kind),
                sum(1 for result in results if result["class"] == kind),
            )
            for kind in CLASSES
        },
        "needed": len(needed),
        "proved": sum(1 for result in needed if result["basis"] == "script"),
    }


def render(results: Sequence[Json]) -> str:
    """Return the measures of the set as text."""
    found = summary(results)
    decided, items = int(found["decided"]), int(found["items"])
    proved, needed = int(found["proved"]), int(found["needed"])
    classes = cast("dict[str, tuple[int, int]]", found["classes"])
    undecided = cast("list[tuple[str, str]]", found["undecided"])
    wrong = cast("list[str]", found["wrong"])
    is_met = bool(items) and decided / items >= THRESHOLD
    size = (
        f"E2: {counted(items, 'argument')}, {found['valid']} valid and "
        f"{items - int(found['valid'])} invalid."
    )
    verdicts = (
        f"With a verdict: {share(decided, items)}. The threshold is "
        f"{THRESHOLD:.2f}: {'met' if is_met else 'not met'}."
    )
    tactics = (
        f"Tactic set: a proof for {share(proved, needed)} of the valid arguments that the truth "
        f"table does not show. Under {THRESHOLD:.2f}, the logic needs a tableau prover."
    )
    lines = [
        size,
        verdicts,
        "By class: " + "; ".join(f"{kind} {share(*classes[kind])}" for kind in CLASSES) + ".",
        f"Wrong verdicts: {len(wrong)}" + (f" ({', '.join(wrong)})." if wrong else "."),
        tactics,
    ]
    if undecided:
        lines.append(
            "No verdict: " + ", ".join(f"{name} ({basis})" for name, basis in undecided) + "."
        )
    return "\n".join(lines)


def check(corpus: Path) -> tuple[str, bool]:
    """Return the size of the set in `corpus` as text, or its faults, and whether it is sound."""
    try:
        items = load(corpus)
    except SetError as fault:
        return str(fault), False
    found = faults(items)
    if found:
        return "\n".join(found), False
    numbers = "; ".join(
        f"{kind} {sum(1 for item in items if item.kind == kind)}" for kind in CLASSES
    )
    valid = sum(1 for item in items if item.status == "valid")
    size = (
        f"E2: {counted(len(items), 'argument')}, {valid} valid and {len(items) - valid} "
        f"invalid. By class: {numbers}."
    )
    return size, True


def main(argv: Sequence[str]) -> int:
    """Run a command of the script, and return its exit code."""
    parser = argparse.ArgumentParser(prog="e2.py", description="Evaluation set E2.")
    commands = parser.add_subparsers(dest="command", required=True)
    for name, text in (
        ("check", "Read the set and say what it has."),
        ("measure", "Run the checks of tier T4 on each argument, and print the measures."),
    ):
        command = commands.add_parser(name, help=text)
        command.add_argument("--corpus", type=Path, default=CORPUS, help="The set.")
        if name == "measure":
            command.add_argument("workspace", type=Path, help="The directory of the workspace.")
    chosen = parser.parse_args(argv)
    if chosen.command == "check":
        text, is_sound = check(chosen.corpus)
        sys.stdout.write(text + "\n")
        return 0 if is_sound else 1
    home = cast("Path", chosen.workspace).resolve()
    settings = server.settings({store.HOME_VARIABLE: str(home)}, home)
    try:
        results = anyio.run(measure, settings, chosen.corpus)
    except SetError as fault:
        sys.stdout.write(f"{fault}\n")
        return 1
    sys.stdout.write(render(results) + "\n")
    return 1 if summary(results)["wrong"] else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
