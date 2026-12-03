"""Helpers that more than one test module uses."""

import re
from pathlib import Path

from baroco_mcp import server
from tests import oracle

REPO = Path(__file__).resolve().parents[2]
BINARY = REPO / ".lake" / "build" / "bin" / "baroco"
LEXICON = REPO / "lexicon"

PENDING_TOOLS: frozenset[str] = frozenset()
"""The subcommands of the executable that the server does not yet offer as tools."""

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
        "reading_put",
        "syntax_put",
        "lexicon",
        "blind_packet",
    },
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


def settings(binary: Path, workspace: Path, lexicon: Path = LEXICON) -> server.Settings:
    """Return the settings of a server for a test."""
    return server.Settings(binary=binary, workspace=workspace, lexicon=lexicon)


def long_draft() -> str:
    """Return a draft of more than 5,000 words: paragraphs of sentences of common words.

    The words are those of the README of the repository. A fixed rule chooses
    the next word, so the draft is the same in each run, and no two paragraphs
    are equal.
    """
    readme = (REPO / "README.md").read_text(encoding="utf-8")
    pool = sorted(set(re.findall(r"[a-z]{3,}", readme)))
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
