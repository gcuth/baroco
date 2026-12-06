"""The evaluation set E4 and its script, `eval/e4.py`.

The readers of the set are model sessions, a parser and a person, and a test
cannot run them. These tests make sure of the set (40 passages of the right
size) and of the measures: with readings and annotations that a test writes,
the script counts the agreements, and it says whether the condition of
forecast F5 (see `eval/README.md`) occurs.
"""

import json
import shutil
from pathlib import Path
from typing import Any, cast

import e3
import e4
import pytest
from mcp import Client

from baroco_mcp import server, store
from tests.helpers import BINARY, BLIND, complete_reading, settings
from tests.test_parser import stand_in

pytestmark = pytest.mark.anyio

Json = dict[str, Any]

PERSON: Json = {"id": "h1", "role": "human", "independence": "fresh", "saw": ["text", "words"]}
"""The record of the person who answers the sampled obligations."""


def small_set(directory: Path) -> tuple[Path, Path]:
    """Return a set with two passages: a directory of this set, and one of clean passages."""
    corpus, clean = directory / "e4", directory / "e3"
    corpus.mkdir()
    clean.mkdir()
    shutil.copy(e4.CORPUS / "31.md", corpus / "31.md")
    shutil.copy(e3.CORPUS / "01.md", clean / "01.md")
    (clean / e3.VARIANTS).write_text("[]", encoding="utf-8")
    return corpus, clean


async def call(client: Client, tool: str, arguments: Json) -> Json:
    """Return the structured content of the result of a tool."""
    result = await client.call_tool(tool, arguments)
    assert not result.is_error, result.content
    return cast("Json", result.structured_content)


def place(para: str, start: int) -> Json:
    """Return the place of one word of a paragraph."""
    return {"para": para, "span": [start, start + 1]}


# ---------------------------------------------------------------- the set


def test_the_set_has_40_passages_of_the_right_size() -> None:
    """The set is the 30 clean passages of the set E3 and 10 passages of its own."""
    passages = e4.load(e4.CORPUS)
    text, is_sound = e4.check(e4.CORPUS)
    assert is_sound, text
    assert [name for name, _ in passages] == [f"{number:02d}" for number in range(1, 41)]
    assert text.startswith("E4: 40 passages, ")
    assert text.endswith(" words. No fault.")
    assert all(passage.count("\n\n") == 1 for _, passage in passages[30:])


def test_a_set_of_another_size_has_a_fault(tmp_path: Path) -> None:
    """A set with too few passages, a short passage and a copy of a passage is not sound."""
    corpus, clean = small_set(tmp_path)
    (corpus / "32.md").write_text("A short passage.\n", encoding="utf-8")
    shutil.copy(corpus / "31.md", corpus / "33.md")
    text, is_sound = e4.check(corpus, clean)
    assert not is_sound
    assert text.splitlines() == [
        "E4: 4 passages, 540 words. 3 faults.",
        "The set has 4 passages, and not 40.",
        "The passage 33 has the text of another passage.",
        "The passage 32 has 3 words: a passage has 150 to 300 words.",
    ]
    assert e4.faults([("01", "x"), ("01", "y")])[1] == "Two passages have the name 01."


# ---------------------------------------------------------------- the measures of agreement


def test_f1_compares_two_sets() -> None:
    """Two equal sets have the measure 1, and two sets with no common item have 0."""
    assert e4.f1([], []) == 1.0
    assert e4.f1([1, 2], [2, 1]) == 1.0
    assert e4.f1([1], [2]) == 0.0
    assert e4.f1([1, 2], [2, 3, 4]) == pytest.approx(0.4)
    assert e4.f1([1], []) == 0.0


def test_the_links_of_a_chain_are_each_two_of_its_mentions() -> None:
    """A chain with three mentions has three links, and a chain with one mention has none."""
    reading = {
        "chains": [
            {"mentions": [place("p01", 4), place("p01", 0), place("p02", 3)]},
            {"mentions": [place("p01", 9)]},
        ]
    }
    chains = e4.mentions_of(reading)
    assert chains == [[("p01", 4, 5), ("p01", 0, 1), ("p02", 3, 4)], [("p01", 9, 10)]]
    assert e4.links_of(chains) == {
        (("p01", 0, 1), ("p01", 4, 5)),
        (("p01", 0, 1), ("p02", 3, 4)),
        (("p01", 4, 5), ("p02", 3, 4)),
    }
    assert e4.mentions_of({}) == []


def test_the_rows_of_an_annotation_have_their_heads_in_the_paragraph() -> None:
    """The head of a row of the second sentence is a word of the paragraph."""
    text = (
        "# a comment\n1\tIt\tit\tPRON\t_\t_\t2\tnsubj\t_\t_\n"
        "2\tfollows\tfollow\tVERB\t_\t_\t0\troot\t_\t_\n"
        "\n1-2\tdon't\t_\t_\t_\t_\t_\t_\t_\t_\n1\tSo\tso\tADV\t_\t_\t2\tadvmod\t_\t_\n"
        "2\twhat\twhat\tPRON\t_\t_\t0\troot\t_\t_\n3\t?\t?\tPUNCT\t_\t_\t2\tpunct\t_\t_\n"
    )
    rows = e4.rows_of(text)
    assert rows == [
        ("PRON", 1, "nsubj"),
        ("VERB", None, "root"),
        ("ADV", 3, "advmod"),
        ("PRON", None, "root"),
        ("PUNCT", 3, "punct"),
    ]
    other = [rows[0], rows[1], ("ADV", 1, "advmod"), ("NOUN", None, "root"), ("PUNCT", 1, "punct")]
    assert e4.syntax_agreement(rows, other) == {
        "words": 5,
        "upos": 4,
        "attached": 4,
        "head": 3,
        "labelled": 3,
    }


def test_the_order_of_the_sample_is_the_same_in_each_run() -> None:
    """The key of an obligation in the order of the sample is a function of its names."""
    first = e4.sample_order("01", "O:p01:REF:3")
    assert first == e4.sample_order("01", "O:p01:REF:3")
    assert first != e4.sample_order("02", "O:p01:REF:3")
    assert first != e4.sample_order("01", "O:p01:REF:4")


# ---------------------------------------------------------------- the workspace


async def read(client: Client, doc: str, reader: str, changes: Json, chains: list[Json]) -> Json:
    """Give a complete reading of a document by a blind reader, and return its answers.

    The reading has a unit for each sentence and an answer to each other
    obligation. `changes` has the answers that are not those of
    `complete_reading`, by the ids of their obligations.
    """
    listed = await call(client, "obligations", {"doc": doc})
    units, answers = complete_reading(listed["obligations"])
    sent = {"doc": doc, "reader": BLIND | {"id": reader}, "units": units, "chains": chains}
    put = await call(client, "reading_put", sent | {"answers": answers | changes})
    assert put["accepted"], put["text"]
    assert put["open_total"] == 0
    return answers | changes


async def read_set(chosen: server.Settings, first: str, second: str) -> tuple[Json, list[str]]:
    """Give the readings and the annotation of a test to two documents of a workspace.

    The readers `b1` and `b2` read the two documents. They give two answers
    to one reference of the first document, and the chain of `b2` has one
    mention more. A person answers some obligations of the first document as
    `b1` does. The syntax reader `s1` gives the rows of the parser for one
    paragraph, with another head for one word. The result has the answers of
    the person, and the lines of the annotation.
    """
    async with Client(server.build_server(chosen)) as client:
        listed = (await call(client, "obligations", {"doc": first, "kinds": ["REF"]}))[
            "obligations"
        ]
        pronoun = listed[0]["id"]
        chain = {"id": "e1", "label": "a thing", "kind": "abstract"}
        mentions = [place("p01", 0), place("p01", 2), place("p01", 4)]
        answers = await read(client, first, "b1", {}, [chain | {"mentions": mentions[:2]}])
        other = {pronoun: {"type": "expletive"}}
        await read(client, first, "b2", other, [chain | {"mentions": mentions}])
        await read(client, second, "b1", {}, [])
        await read(client, second, "b2", {}, [])
        own = {
            name: answer
            for name, answer in answers.items()
            if name.split(":")[2] in {"REF", "MODAL", "QUEST"}
        }
        put = await call(client, "reading_put", {"doc": first, "reader": PERSON, "answers": own})
        assert put["accepted"], put["text"]
        rows = cast("dict[str, str]", store.load_annotations(chosen.workspace, first)["parser"])
        lines = rows["p01"].splitlines()
        lines[2] = lines[2].replace("\t1\tdep\t", "\t2\tdep\t")
        sent = {"doc": first, "para": "p01", "reader": "s1", "conllu": "\n".join(lines) + "\n"}
        assert (await call(client, "syntax_put", sent))["accepted"]
    return own, lines


async def test_the_measures_count_the_agreements_of_a_workspace(tmp_path: Path) -> None:
    """With two readers, a parser, a syntax reader and a person, each measure has its numbers."""
    corpus, clean = small_set(tmp_path)
    chosen = settings(BINARY, tmp_path / "workspace", parser=stand_in(tmp_path, "rows"))

    entries = await e4.prepare(chosen, corpus, clean)
    assert [entry["passage"] for entry in entries] == ["01", "31"]
    assert json.loads((chosen.workspace / e4.INDEX).read_text(encoding="utf-8")) == entries
    with pytest.raises(e3.SetError, match="has the documents of a set"):
        await e4.prepare(chosen, corpus, clean)

    # The parser gives its rows for each paragraph.
    parsed = await e4.parse(chosen)
    assert [item["accepted"] for item in parsed] == [True] * sum(
        len(entry["paras"]) for entry in entries
    )

    # The person gets some obligations of the kinds with a rule of agreement.
    items = await e4.sample(chosen, 5)
    assert len(items) == 5  # noqa: PLR2004 - the size of the sample of the test
    assert items == json.loads((chosen.workspace / e4.SAMPLE).read_text(encoding="utf-8"))
    assert {item["kind"] for item in items} <= set(e4.ANSWERS)
    assert items == await e4.sample(chosen, 5)

    own, lines = await read_set(chosen, entries[0]["doc"], entries[1]["doc"])

    result = await e4.measure(chosen)

    assert result["documents"] == {"all": 2, "read": 2}
    kinds = {item["kind"]: item for item in result["kinds"]}
    assert kinds["REF"]["compared"] - kinds["REF"]["agreed"] == 1
    assert kinds["UNIT"]["compared"] == kinds["UNIT"]["agreed"] > 0
    assert result["chains"] == {
        "documents": 2,
        "mentions": pytest.approx((0.8 + 1.0) / 2),
        "links": pytest.approx((0.5 + 1.0) / 2),
    }
    words = len(lines) - lines.count("")
    assert result["syntax"] == {
        "readers": ["s1"],
        "paras": 1,
        "words": words,
        "upos": words,
        "attached": words,
        "head": words - 1,
        "labelled": words - 1,
    }
    with_first, with_second = result["person"]
    assert with_first["compared"] == with_first["agreed"] == len(own)
    assert (with_second["compared"], with_second["agreed"]) == (len(own), len(own) - 1)

    text = e4.render(result)
    assert text.splitlines()[0] == (
        "E4: 2 documents. Read by 2 fresh readers, with no open obligation: 2."
    )
    assert "- REF: " in text
    assert "Chains of the two fresh readers, mean of 2 documents: mentions F1 0.90" in text
    assert "Syntax: the parser and the readers s1, 1 paragraph. Part of speech: " in text
    assert f"Person and the first reader of each pair: {len(own)} of {len(own)}, rate 1.00" in text
    assert "the condition F5 does not occur (10 points or more)." in text


def test_the_text_says_what_a_workspace_does_not_have() -> None:
    """With no reading, no annotation and no person, the text says so. F5 occurs at 10 points."""
    empty: Json = {
        "documents": {"all": 2, "read": 0},
        "kinds": [],
        "chains": {"documents": 0, "mentions": None, "links": None},
        "syntax": {"readers": []},
        "person": [{"compared": 0, "agreed": 0}, {"compared": 0, "agreed": 0}],
    }
    assert e4.render(empty).splitlines() == [
        "E4: 2 documents. Read by 2 fresh readers, with no open obligation: 0.",
        "",
        "Agreement of the two fresh readers, by kind:",
        "- The answers with a rule of agreement together: nothing to compare.",
        "Syntax: no paragraph has the rows of the parser and of another reader.",
        "Person: no answer of a person to an obligation that the two fresh readers answered.",
    ]
    apart = empty | {
        "kinds": [{"kind": "REF", "compared": 10, "agreed": 9}],
        "person": [{"compared": 10, "agreed": 8}, {"compared": 10, "agreed": 7}],
    }
    assert e4.render(apart).splitlines()[-1] == (
        "F5: the agreement of the two fresh readers is 0.90, and their mean agreement with the "
        "person is 0.75. The difference is 15 points: the condition F5 occurs (10 points or more)."
    )


async def test_a_workspace_with_no_set_and_a_server_with_no_parser(tmp_path: Path) -> None:
    """A command says what the workspace needs."""
    chosen = settings(BINARY, tmp_path / "workspace")
    with pytest.raises(e3.SetError, match=r"has no file e4\.json\. Call prepare first\."):
        await e4.measure(chosen)
    corpus, clean = small_set(tmp_path)
    await e4.prepare(chosen, corpus, clean)
    with pytest.raises(e3.SetError, match="The server has no parser"):
        await e4.parse(chosen)


def test_the_script_has_a_command_for_each_step(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """`check` prints the size of the set, and a command on a workspace with no set says so."""
    assert e4.main(["check"]) == 0
    assert capsys.readouterr().out.startswith("E4: 40 passages, ")
    corpus, _ = small_set(tmp_path)
    assert e4.main(["check", "--corpus", str(corpus)]) == 1
    assert "and not 40." in capsys.readouterr().out
    for command in ("parse", "sample", "measure"):
        assert e4.main([command, str(tmp_path / "none")]) == 1
        assert "has no file e4.json. Call prepare first." in capsys.readouterr().out
    assert e4.settings_for(tmp_path, {"BAROCO_PARSER": "udpipe --tag"}).parser == (
        "udpipe",
        "--tag",
    )
    assert e4.settings_for(tmp_path, {}).parser == ()
