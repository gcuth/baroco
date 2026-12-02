"""The acceptance of milestone M2: syntax and structural style.

The specification, section 18, gives the conditions: the fixtures pass, and
the checks `SYN-*` reject ten malformed files with the right word id. A
session uses the syntax layer on one document, from the first annotation to
a certified pack; each rule that needs the layer has fixture cases with an
annotation; the server rejects each malformed file; and a draft of 5,000
words with an annotation of each paragraph gets its style check in time.
"""

import json
import time
from pathlib import Path
from typing import Any, cast

import pytest
from mcp.client import Client
from mcp.types import TextContent

from baroco_mcp import server, store
from tests import oracle
from tests.helpers import BINARY, REPO, WORDS, long_draft, settings

pytestmark = pytest.mark.anyio

SECONDS = 2.0
"""The time limit of the performance condition: the limit of milestone M1 for `doc_open`."""

MALFORMED = {
    path.stem: path.read_text(encoding="utf-8")
    for path in (REPO / "fixtures" / "syntax" / "malformed").glob("*.conllu")
}
"""The malformed annotations of the milestone: the text of each file, by its name."""

RULES = {
    path.stem: json.loads(path.read_text(encoding="utf-8"))
    for path in (REPO / "fixtures" / "rules").glob("*.json")
}
"""The fixture file of each rule."""

MINIMUM = 3
"""The number of cases of each kind that a rule that needs the syntax layer has."""

FINITE, PAST = oracle.FINITE, oracle.PAST
PASSIVE = "Tense=Past|VerbForm=Part|Voice=Pass"

FIRST = "The plan was approved. The report was written. It ended, highlighting the key role."
SECOND = "The code that people write daily fails."
DRAFT = f"{FIRST}\n\n{SECOND}\n"


def passive(noun: str, verb: str, lemma: str) -> list[str]:
    """Return the rows of a sentence of the form `The plan was approved`."""
    return [
        oracle.row(1, "The", "DET", 2, "det"),
        oracle.row(2, noun, "NOUN", 4, "nsubj:pass"),
        oracle.row(3, "was", "AUX", 4, "aux:pass", lemma="be", feats=PAST),
        oracle.row(4, verb, "VERB", 0, "root", lemma=lemma, feats=PASSIVE),
        oracle.row(5, ".", "PUNCT", 4, "punct"),
    ]


FIRST_ROWS = oracle.conllu(
    passive("plan", "approved", "approve"),
    passive("report", "written", "write"),
    [
        oracle.row(1, "It", "PRON", 2, "nsubj"),
        oracle.row(2, "ended", "VERB", 0, "root", lemma="end", feats=PAST),
        oracle.row(3, ",", "PUNCT", 4, "punct"),
        oracle.row(4, "highlighting", "VERB", 2, "advcl", lemma="highlight", feats="VerbForm=Ger"),
        oracle.row(5, "the", "DET", 7, "det"),
        oracle.row(6, "key", "ADJ", 7, "amod"),
        oracle.row(7, "role", "NOUN", 4, "obj"),
        oracle.row(8, ".", "PUNCT", 2, "punct"),
    ],
)
"""The annotation of the first paragraph of the draft."""

SECOND_ROWS = oracle.daily_rows("Alt=5:advmod:live")
"""The annotation of the second paragraph: the word `daily` has a live alternative."""


async def test_a_session_uses_the_syntax_layer(tmp_path: Path) -> None:
    """A session gives annotations, reads the findings of the tree, and certifies a pack."""
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": DRAFT})
        handle = opened.structured_content["doc"]
        refused = await client.call_tool(
            "syntax_put",
            {"doc": handle, "para": "p01", "reader": "s1", "conllu": SECOND_ROWS},
        )
        for para, rows in (("p01", FIRST_ROWS), ("p02", SECOND_ROWS)):
            put = await client.call_tool(
                "syntax_put", {"doc": handle, "para": para, "reader": "s1", "conllu": rows}
            )
            assert put.structured_content["accepted"] is True
        checked = await client.call_tool("style_check", {"doc": handle})
        audit = await client.call_tool("lexicon", {"op": "audit", "doc": handle})
        verbs = [word["word"] for word in audit.structured_content["verbs"]]
        decided = await client.call_tool(
            "lexicon",
            {"op": "put", "entries": {"register": dict.fromkeys(verbs, "plain")}, "reader": "b1"},
        )
        report = await client.call_tool("report", {"doc": handle})
        revised = await client.call_tool(
            "doc_revise", {"doc": handle, "text": DRAFT.replace("daily", "each day")}
        )
        status = await client.call_tool("doc_status", {"doc": revised.structured_content["doc"]})
    # An annotation of other words is rejected, and the result names the rows to correct.
    assert refused.structured_content["accepted"] is False
    assert {item["check"] for item in refused.structured_content["findings"]} <= {
        "SYN-ECHO",
        "SYN-COVER",
    }
    # Without the annotations, the rules that need the syntax layer do not run.
    before = {rule["id"]: rule["status"] for rule in opened.structured_content["rules"]}
    after = {rule["id"]: rule["status"] for rule in checked.structured_content["rules"]}
    needing = {rule for rule, state in before.items() if state == "not-run"}
    assert {"STY-S07", "STY-S10", "STY-S18", "STY-T07"} <= needing
    assert all(after[rule] == "run" for rule in needing)
    assert checked.structured_content["in_force"] == [
        {"para": "p01", "reader": "s1"},
        {"para": "p02", "reader": "s1"},
    ]
    found = {item["check"]: item for item in checked.structured_content["findings"]}
    assert {"STY-S07", "STY-S10", "STY-S18", "STY-T06"} <= set(found)
    assert found["STY-S10"]["quote"] == "was written"
    assert found["STY-S07"]["quote"] == "highlighting the key role"
    # The relative clause is bare only with the first analysis of the word `daily`.
    assert found["STY-S18"]["flags"] == ["analysis-dependent"]
    assert found["STY-S18"]["readers"] == ["s1"]
    # The finding of the words keeps its id: the rule gives it without the annotation too.
    words_only = next(
        item for item in opened.structured_content["findings"] if item["check"] == "STY-T06"
    )
    assert (found["STY-T06"]["id"], found["STY-T06"]["readers"]) == (words_only["id"], [])
    # The audit asks about the verbs, and the decisions of a reader answer it.
    assert verbs
    assert not decided.is_error
    (text,) = report.content
    assert isinstance(text, TextContent)
    assert "- Syntax in force: s1 for p01, p02." in text.text
    assert "- Each verb has a decision on the class animate." in text.text
    assert "- The pack clarity is certified for this document: " in text.text
    # The annotation of a paragraph with other words is stale in the next version.
    assert revised.structured_content["stale"] == [{"reader": "s1", "para": "p02"}]
    assert status.structured_content["next"] == "syntax_put"


def test_each_rule_that_needs_the_syntax_layer_has_cases_with_an_annotation() -> None:
    """A rule that reads the tree has cases with an annotation: with a hit, and with none."""
    rules = {rule["id"]: rule for rule in oracle.catalogue()}
    reading = [name for name, rule in rules.items() if oracle.reads_syntax(rule)]
    assert len(reading) > MINIMUM
    for name in reading:
        with_layer = [case for case in RULES[name]["cases"] if "syntax" in case]
        hits = sum(1 for case in with_layer if case["hits"])
        none = sum(1 for case in with_layer if not case["hits"])
        if rules[name].get("needs") == "syntax":
            assert min(hits, none) >= MINIMUM, name
        elif "find" in rules[name] and name not in oracle.SENTENCE_RULES:
            assert min(hits, none) >= 1, name


@pytest.mark.parametrize("name", sorted(MALFORMED))
async def test_the_server_rejects_a_malformed_annotation(name: str, tmp_path: Path) -> None:
    """`syntax_put` rejects the file with each expected check at its word, and stores nothing."""
    annotation = MALFORMED[name]
    comments = [line.removeprefix("# ") for line in annotation.splitlines() if line[:2] == "# "]
    paragraph = " ".join(item.removeprefix("text = ") for item in comments if "text = " in item)
    expected = [item.removeprefix("expect = ").split(" ") for item in comments if "expect" in item]
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": paragraph + "\n"})
        handle = opened.structured_content["doc"]
        refused = await client.call_tool(
            "syntax_put", {"doc": handle, "para": "p01", "reader": "s1", "conllu": annotation}
        )
    content = refused.structured_content
    assert content["accepted"] is False
    assert [
        [item["check"], str(item["span"][0]), str(item["span"][1])] for item in content["findings"]
    ] == expected
    assert store.load_annotations(tmp_path, handle) == {}


def test_the_milestone_has_ten_malformed_files() -> None:
    """The directory of malformed annotations has ten files or more."""
    assert len(MALFORMED) >= 10  # noqa: PLR2004


def annotation_of(forms: list[str]) -> str:
    """Return a correct annotation of the words of a paragraph of the long draft.

    The second word of each sentence is its root, a finite verb. The first
    word is its subject, and each other word is an oblique noun.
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
                lines.append(oracle.row(number, word, "VERB", 0, "root", feats=FINITE))
            else:
                relation = "nsubj" if number == 1 else "obl"
                lines.append(oracle.row(number, word, "NOUN", 2, relation))
        lines.append("")
        sentence = []
    return "\n".join(lines)


async def test_a_style_check_with_a_full_syntax_layer_ends_in_time(tmp_path: Path) -> None:
    """`style_check` reads an annotation of each paragraph of a draft of 5,000 words in time."""
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": long_draft()})
        handle = opened.structured_content["doc"]
        paras = [para["id"] for para in opened.structured_content["paras"]]
        for para in paras:
            table = store.load_record(tmp_path, handle, f"{para}.words")
            forms = [str(word["form"]) for word in cast("list[dict[str, Any]]", table["words"])]
            store.save_annotation(
                tmp_path, handle, {"reader": "s1", "para": para, "conllu": annotation_of(forms)}
            )
        started = time.monotonic()
        checked = await client.call_tool("style_check", {"doc": handle})
        elapsed = time.monotonic() - started
    content = checked.structured_content
    assert sum(para["words"] for para in opened.structured_content["paras"]) >= WORDS
    assert [item["para"] for item in content["in_force"]] == paras
    assert all(rule["status"] != "not-run" for rule in content["rules"])
    assert elapsed < SECONDS, f"style_check took {elapsed:.2f} seconds with a full syntax layer"
