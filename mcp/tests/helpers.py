"""Helpers that more than one test module uses."""

import re
from collections.abc import Sequence
from pathlib import Path
from typing import Any

from mcp.types import CallToolResult, TextContent

from baroco_mcp import prover, server
from tests import oracle

REPO = Path(__file__).resolve().parents[2]
BINARY = REPO / ".lake" / "build" / "bin" / "baroco"
LEXICON = REPO / "fixtures" / "lexicon"
"""The lexicon directory of the tests: the repository's base lexicon, triggers and common
words (as links), with an empty house lexicon. The owner edits `lexicon/house.json`; the
tests must not depend on it."""

PROFILES = REPO / "fixtures" / "profiles"
"""The profiles of the tests: the three profiles with empty background lists. The owner
edits the lists in `profiles/`; the tests must not depend on them."""

NO_CHECKER = ("no-such-kernel-checker",)
"""A command that cannot start: the server of a test has no kernel checker."""


def text_of(result: CallToolResult) -> str:
    """Return the text of a tool result."""
    (block,) = result.content
    assert isinstance(block, TextContent)
    return block.text


WORDS = 5000
"""The size of the draft of the performance conditions, in words."""

PROTOCOL_TOOLS = {
    "read-blind": {"guide", "blind_packet", "words", "obligations", "reading_put"},
    "annotate-syntax": {"guide", "doc_status", "words", "syntax_put"},
    "triage": {
        "guide",
        "report",
        "doc_status",
        "finding_set",
        "diff",
        "check",
        "reader_state",
        "reading_put",
        "syntax_put",
        "lexicon",
        "blind_packet",
    },
    "formalise": {"guide", "words", "reading_put", "check"},
    "review-forms": {"guide", "reading_put"},
    "revise": {
        "guide",
        "doc_revise",
        "doc_status",
        "report",
        "syntax_put",
        "intent_put",
        "blind_packet",
    },
}
"""The tools that each protocol text of the kit names."""


BLIND: dict[str, Any] = {"role": "blind", "independence": "fresh", "saw": ["text", "words"]}
"""The record of a blind reader, without its name."""

ITEM = re.compile(r'" \((\d+)\)')
"""The number of the first word of an item, in the question of an order of scope."""


def answer_of(obligation: dict[str, Any]) -> dict[str, Any]:
    """Return an answer of the form of the kind of an obligation, which names no unit.

    The answer is not a reading of the words: a test uses it where the form
    of an answer matters, and not what the answer says. An order of scope has
    the items in the order of the text: the question of the obligation names
    each item with the number of its first word.
    """
    place = {"para": obligation["para"], "span": obligation["span"]}
    if obligation["kind"] == "SCOPE":
        return {"order": [int(word) for word in ITEM.findall(obligation["question"])]}
    answers: dict[str, dict[str, Any]] = {
        "REF": {"type": "generic"},
        "CONN": {"type": "none"},
        "ATTR": {"holder": "source", "extent": place, "endorse": "neutral"},
        "STANCE": {"support": []},
        "QUEST": {"type": "open", "answer": None},
        "PROM": {"gloss": "something", "delivered": None},
        "BACK": {"target": None},
        "MODAL": {"modality": "other"},
        "QUANT": {"force": "some", "domain": "things"},
        "NEGC": {"claim": None},
        "TERM": {"type": "background"},
        "DEF": {"type": "familiar"},
        "CMP": {"standard": "another thing"},
        "EX": {"general": None},
        "QUOTE": {"source": None},
        "CITE": {"claim": None},
        "RANGE": {"scale": "a scale"},
    }
    return answers[obligation["kind"]]


def complete_reading(
    obligations: Sequence[dict[str, Any]],
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Return the units and the answers of a reading that leaves no obligation open.

    Each obligation has its id, its kind, its paragraph, its span and its
    question. The
    reading has a unit at the words of each obligation of the kind `UNIT`,
    with an id from its paragraph and its first word, and the answer of
    `answer_of` to each other obligation.
    """
    units = [
        {
            "id": f"u_{item['para']}_{item['span'][0]}",
            "para": item["para"],
            "span": item["span"],
            "force": "assert",
            "holder": "author",
            "ctx": "root",
        }
        for item in obligations
        if item["kind"] == "UNIT"
    ]
    answers = {item["id"]: answer_of(item) for item in obligations if item["kind"] != "UNIT"}
    return units, answers


def settings(  # noqa: PLR0913 - the fields of the settings
    binary: Path,
    workspace: Path,
    lexicon: Path = LEXICON,
    profiles: Path = PROFILES,
    *,
    lean: tuple[str, ...] = prover.COMMAND,
    checker: tuple[str, ...] = NO_CHECKER,
    parser: tuple[str, ...] = (),
) -> server.Settings:
    """Return the settings of a server for a test.

    `lean` is the command that runs Lean on a proof file: a test gives a
    stand-in for it. `checker` is the command of the kernel checker: without
    one, the server of a test has none. `parser` is the command of the parser
    of Universal Dependencies: without one, the server of a test has none.
    """
    return server.Settings(
        binary=binary,
        workspace=workspace,
        lexicon=lexicon,
        profiles=profiles,
        project=REPO,
        lean=lean,
        checker=checker,
        parser=parser,
    )


def long_draft() -> str:
    """Return a draft of more than 5,000 words: paragraphs of sentences of plain words.

    The words come from a fixed list, `fixtures/draft/words.txt`. A fixed rule
    chooses the next word, so the draft is the same in each run, and no two
    paragraphs are equal.
    """
    pool = (REPO / "fixtures" / "draft" / "words.txt").read_text(encoding="utf-8").split()
    paragraphs: list[str] = []
    place, count = 0, 0
    while count < WORDS:
        sentences: list[str] = []
        for length in (12, 17, 9, 21, 14):
            words = [pool[(place + step * step * 7 + step) % len(pool)] for step in range(length)]
            place += 31 * length + 5
            count += length
            sentences.append(" ".join(words).capitalize() + ".")
        paragraphs.append(" ".join(sentences))
    return "\n\n".join(paragraphs) + "\n"


def annotation_of(forms: list[str]) -> str:
    """Return a correct annotation of the words of a paragraph of plain sentences.

    Each sentence has three words or more and ends with a full stop. The
    second word of each sentence is its root, a finite verb. The first word is
    its subject, and each other word is an oblique noun.
    """
    lines: list[str] = []
    sentence: list[str] = []
    for form in forms:
        sentence.append(form)
        if form != ".":
            continue
        for number, word in enumerate(sentence, 1):
            if word == ".":
                lines.append(oracle.row(number, word, "PUNCT", 2, "punct"))
            elif number == 2:  # noqa: PLR2004
                lines.append(oracle.row(number, word, "VERB", 0, "root", feats=oracle.FINITE))
            else:
                relation = "nsubj" if number == 1 else "obl"
                lines.append(oracle.row(number, word, "NOUN", 2, relation))
        lines.append("")
        sentence = []
    return "\n".join(lines)
