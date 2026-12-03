"""The evaluation set E3 and its script, `eval/e3.py`.

The readers of the set are model sessions, and a test cannot run them. These
tests make sure of the set (each variant is its passage with one change, and
the server puts a question to a reader at the place of each defect) and of
the measure (with readings that a test writes, the script counts the
detections and the findings of the clean passages).
"""

import json
import shutil
from pathlib import Path
from typing import Any, cast

import e3
import pytest
from mcp import Client

from baroco_mcp import server
from tests.helpers import BINARY, settings

pytestmark = pytest.mark.anyio

Json = dict[str, Any]

BLIND = {"role": "blind", "independence": "fresh", "saw": ["text", "words"]}
"""The record of a blind reader, without its name."""


def small_corpus(directory: Path, passages: tuple[str, ...] = ("01", "02")) -> Path:
    """Return a corpus with some passages of the set and their variants."""
    directory.mkdir()
    for name in passages:
        shutil.copy(e3.CORPUS / f"{name}.md", directory / f"{name}.md")
    variants = json.loads((e3.CORPUS / "variants.json").read_text(encoding="utf-8"))
    kept = [entry for entry in variants if entry["passage"] in passages]
    (directory / "variants.json").write_text(json.dumps(kept), encoding="utf-8")
    return directory


def changed(corpus: Path, change: Json, variant: int = 0) -> Path:
    """Return the corpus with a change of the fields of one of its variants."""
    path = corpus / "variants.json"
    variants = json.loads(path.read_text(encoding="utf-8"))
    variants[variant] |= change
    path.write_text(json.dumps(variants), encoding="utf-8")
    return corpus


async def call(client: Client, tool: str, arguments: Json) -> Json:
    """Return the structured content of the result of a tool."""
    result = await client.call_tool(tool, arguments)
    assert not result.is_error, result.content
    return cast("Json", result.structured_content)


def answer_of(obligation: Json) -> Json:
    """Return an answer of the form of the kind of an obligation, which names no unit."""
    place = {"para": obligation["para"], "span": obligation["span"]}
    answers: dict[str, Json] = {
        "REF": {"type": "generic"},
        "CONN": {"type": "none"},
        "ATTR": {"holder": "source", "extent": place, "endorse": "neutral"},
        "STANCE": {"support": []},
        "QUEST": {"type": "open", "answer": None},
        "PROM": {"gloss": "something", "delivered": None},
        "BACK": {"target": None},
    }
    return answers[obligation["kind"]]


async def read(client: Client, doc: str, reader: str, answers: Json | None = None) -> None:
    """Give a complete reading of a document by a blind reader.

    The reading has a unit for each sentence and an answer to each other
    obligation. `answers` has the answers that are not those of `answer_of`,
    by the ids of their obligations.
    """
    listed = await call(client, "obligations", {"doc": doc})
    obligations = cast("list[Json]", listed["obligations"])
    units = [
        {
            "id": f"u{number}",
            "para": item["para"],
            "span": item["span"],
            "force": "assert",
            "holder": "author",
            "ctx": "root",
        }
        for number, item in enumerate(item for item in obligations if item["kind"] == "UNIT")
    ]
    given = {item["id"]: answer_of(item) for item in obligations if item["kind"] != "UNIT"}
    response = await call(
        client,
        "reading_put",
        {
            "doc": doc,
            "reader": BLIND | {"id": reader},
            "units": units,
            "answers": given | (answers or {}),
        },
    )
    assert response["accepted"]
    assert response["open_total"] == 0


# ---------------------------------------------------------------- the set


def test_the_set_has_thirty_passages_and_a_variant_of_each_defect_type() -> None:
    """Each passage has 150 to 300 words, and one variant for each defect type of this build."""
    items = e3.load(e3.CORPUS)
    assert e3.faults(items) == []
    clean = [item for item in items if item.defect is None]
    assert [item.name for item in clean] == [f"{number:02d}" for number in range(1, 31)]
    assert all(e3.MIN_WORDS <= e3.word_count(item.text) <= e3.MAX_WORDS for item in clean)
    assert set(e3.DEFECTS) == {"ambiguous-pronoun", "unclear-attribution"}
    for defect in e3.DEFECTS:
        variants = [item for item in items if item.defect == defect]
        assert [item.passage for item in variants] == [item.name for item in clean]
        assert all(item.name == f"{item.passage}-{defect}" for item in variants)
    assert len(items) == len(clean) * (1 + len(e3.DEFECTS))


def test_a_variant_is_its_passage_with_one_change_and_the_places_of_the_defect() -> None:
    """The edits of a variant change its passage, and each place is some words of the variant."""
    items = {item.name: item for item in e3.load(e3.CORPUS)}
    clean, variant = items["01"], items["01-ambiguous-pronoun"]
    assert clean.sites == ()
    assert variant.text == clean.text.replace(
        "the robber would acquire a claim", "he would acquire a claim"
    )
    assert [variant.text[start:stop] for start, stop in variant.sites] == ["he"]
    unclear = items["01-unclear-attribution"]
    assert [unclear.text[start:stop] for start, stop in unclear.sites] == [
        "argues",
        (
            "The wrong lies with the person who made the threat, and the promise itself keeps "
            "its force."
        ),
    ]
    # A variant differs from its passage, and a clean passage has no place of a defect.
    assert all(
        (item.defect is None) == (item.text == items[item.passage].text) for item in items.values()
    )
    assert all((item.defect is None) == (item.sites == ()) for item in items.values())


@pytest.mark.parametrize(
    ("change", "message"),
    [
        (
            {"edits": [{"old": "no such words", "new": "x"}]},
            (
                'The variant 01-ambiguous-pronoun has an edit whose text "no such words" is 0 '
                "times in the passage. It must be there one time."
            ),
        ),
        (
            {"edits": [{"old": "the promise", "new": "it"}]},
            (
                'The variant 01-ambiguous-pronoun has an edit whose text "the promise" is 4 times '
                "in the passage. It must be there one time."
            ),
        ),
        (
            {"sites": ["[[he]] would not"]},
            (
                'The variant 01-ambiguous-pronoun has the place "he would not", which is 0 times '
                "in its text. It must be there one time."
            ),
        ),
        (
            {"sites": ["he would acquire a claim to the money"]},
            (
                'The variant 01-ambiguous-pronoun has the place "he would acquire a claim to the '
                'money" with no mark. Put [[ and ]] around the words of the defect, one time.'
            ),
        ),
        (
            {"sites": []},
            "The variant 01-ambiguous-pronoun names no place of its defect.",
        ),
        (
            {"defect": "bad-grammar"},
            (
                "The variant 01-bad-grammar has the defect type bad-grammar. The types are: "
                "ambiguous-pronoun, unclear-attribution."
            ),
        ),
        (
            {"passage": "09"},
            (
                "The variant 09-ambiguous-pronoun is of the passage 09, and the set has no such "
                "passage."
            ),
        ),
        (
            {"edits": []},
            "The variant 01-ambiguous-pronoun has no edit: its text is the text of its passage.",
        ),
    ],
)
def test_a_fault_of_a_variant_stops_the_load_with_a_message(
    tmp_path: Path, change: Json, message: str
) -> None:
    """A variant that the script cannot make from its passage is an error that names it."""
    corpus = changed(small_corpus(tmp_path / "corpus"), change)
    with pytest.raises(e3.SetError) as raised:
        e3.load(corpus)
    assert str(raised.value) == message


def test_the_faults_of_a_set_name_what_is_missing(tmp_path: Path) -> None:
    """A small set is not the set of the specification, and the faults say why."""
    corpus = small_corpus(tmp_path / "corpus")
    variants = json.loads((corpus / "variants.json").read_text(encoding="utf-8"))
    # The second passage has two variants of one type, and no variant of the other type.
    variants[3] |= {"defect": "ambiguous-pronoun"}
    (corpus / "variants.json").write_text(json.dumps(variants), encoding="utf-8")
    (corpus / "03.md").write_text("Too short a text.\n", encoding="utf-8")
    assert e3.faults(e3.load(corpus)) == [
        "The set has 3 passages, and not 30.",
        "The passage 03 has 4 words: a passage has 150 to 300 words.",
        "The passage 02 has 2 variants of the type ambiguous-pronoun.",
        "The passage 02 has no variant of the type unclear-attribution.",
        "The passage 03 has no variant of the type ambiguous-pronoun.",
        "The passage 03 has no variant of the type unclear-attribution.",
    ]


def test_check_prints_the_size_of_the_set(capsys: pytest.CaptureFixture[str]) -> None:
    """The command `check` reads the set and says what it has."""
    assert e3.main(["check"]) == 0
    assert capsys.readouterr().out == (
        "E3: 30 passages, 60 variants (ambiguous-pronoun 30, unclear-attribution 30). No fault.\n"
    )


def test_check_names_the_faults_of_a_set(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """The command `check` fails for a set with a fault, and it prints the fault."""
    corpus = small_corpus(tmp_path / "corpus")
    assert e3.main(["check", "--corpus", str(corpus)]) == 1
    assert capsys.readouterr().out.splitlines() == [
        "E3: 2 passages, 4 variants (ambiguous-pronoun 2, unclear-attribution 2). 1 fault.",
        "The set has 2 passages, and not 30.",
    ]
    assert e3.main(["check", "--corpus", str(changed(corpus, {"sites": []}))]) == 1
    assert capsys.readouterr().out == (
        "The variant 01-ambiguous-pronoun names no place of its defect.\n"
    )


# ---------------------------------------------------------------- the workspace


async def test_prepare_opens_each_text_and_the_server_asks_at_each_place(tmp_path: Path) -> None:
    """Each text of the set is a document, and each place of a defect has an obligation.

    The pronoun of a variant is the words of an obligation of the kind `REF`.
    The word of an attribution is in the words of an obligation of the kind
    `ATTR`, and the sentence with no clear holder is a sentence for the
    server: it has an obligation of the kind `UNIT`.
    """
    chosen = settings(BINARY, tmp_path / "home")
    entries = await e3.prepare(chosen, e3.CORPUS)
    assert json.loads((chosen.workspace / e3.INDEX).read_text(encoding="utf-8")) == entries
    assert [entry["item"] for entry in entries] == [item.name for item in e3.load(e3.CORPUS)]
    assert len({entry["doc"] for entry in entries}) == len(entries)
    assert all(e3.MIN_WORDS <= entry["words"] <= e3.MAX_WORDS for entry in entries)
    async with Client(server.build_server(chosen)) as client:
        for entry in entries:
            if entry["defect"] is None:
                assert entry["sites"] == []
                continue
            listed = await call(client, "obligations", {"doc": entry["doc"]})
            spans = {
                kind: [
                    (item["para"], *item["span"])
                    for item in listed["obligations"]
                    if item["kind"] == kind
                ]
                for kind in ("REF", "ATTR", "UNIT")
            }
            places = [(site["para"], *site["span"]) for site in entry["sites"]]
            if entry["defect"] == "ambiguous-pronoun":
                assert len(places) == 1, entry["item"]
                assert places[0] in spans["REF"], entry["item"]
            else:
                trigger, sentence = places
                assert any(
                    para == trigger[0] and start <= trigger[1] and trigger[2] <= stop
                    for para, start, stop in spans["ATTR"]
                ), entry["item"]
                assert sentence in spans["UNIT"], entry["item"]


async def test_prepare_does_not_open_a_set_two_times(tmp_path: Path) -> None:
    """A workspace has the documents of one set."""
    chosen = settings(BINARY, tmp_path / "home")
    corpus = small_corpus(tmp_path / "corpus", ("01",))
    await e3.prepare(chosen, corpus)
    with pytest.raises(e3.SetError) as raised:
        await e3.prepare(chosen, corpus)
    assert str(raised.value) == (
        f"The workspace {chosen.workspace} has the documents of a set: it has the file "
        "e3.json. Use a new directory."
    )


async def test_measure_counts_the_detections_and_the_findings_of_the_clean_passages(
    tmp_path: Path,
) -> None:
    """A defect is detected if a listed check gives a finding at its place.

    The set has two passages. Two blind readers read the first passage and its
    variants: they do not agree about the pronoun of the first variant, and
    they agree about each other thing. One reader reads the clean second
    passage, so this passage is not read, and nobody reads its variants.
    """
    chosen = settings(BINARY, tmp_path / "home")
    entries = {
        entry["item"]: entry
        for entry in await e3.prepare(chosen, small_corpus(tmp_path / "corpus"))
    }
    pronoun = entries["01-ambiguous-pronoun"]
    (site,) = pronoun["sites"]
    question = f"O:{site['para']}:REF:{site['span'][0]}"
    first = {"type": "discourse", "range": {"para": site["para"], "span": [0, 3]}}
    second = {"type": "discourse", "range": {"para": site["para"], "span": [5, 7]}}
    async with Client(server.build_server(chosen)) as client:
        for reader in ("b1", "b2"):
            await read(client, entries["01"]["doc"], reader)
            await read(client, entries["01-unclear-attribution"]["doc"], reader)
        await read(client, pronoun["doc"], "b1", {question: first})
        await read(client, pronoun["doc"], "b2", {question: second})
        await read(client, entries["02"]["doc"], "b1")
    result = await e3.measure(chosen)
    assert result["documents"] == {"all": 6, "read": 3}
    assert result["unread"] == ["02", "02-ambiguous-pronoun", "02-unclear-attribution"]
    assert result["defects"] == [
        {
            "defect": "ambiguous-pronoun",
            "checks": ["DIFF-REF"],
            "variants": 2,
            "read": 1,
            "detected": ["01-ambiguous-pronoun"],
            "missed": [],
        },
        {
            "defect": "unclear-attribution",
            "checks": ["DIFF-ATTR", "DIFF-UNIT"],
            "variants": 2,
            "read": 1,
            "detected": [],
            "missed": ["01-unclear-attribution"],
        },
    ]
    assert result["clean"] == {
        "passages": 2,
        "read": 1,
        "words": entries["01"]["words"],
        "findings": 0,
        "checks": {},
    }
    assert e3.render(result).splitlines() == [
        "E3: 6 documents. Read by 2 fresh readers or more, with no open obligation: 3.",
        "Not read: 02, 02-ambiguous-pronoun, 02-unclear-attribution.",
        "",
        "Detection: a finding of a listed check at the place of the defect.",
        "- ambiguous-pronoun (DIFF-REF): 1 of 1 variant, rate 1.00 (95% interval 0.21 to 1.00).",
        (
            "- unclear-attribution (DIFF-ATTR, DIFF-UNIT): 0 of 1 variant, rate 0.00 "
            "(95% interval 0.00 to 0.79). Not detected: 01-unclear-attribution."
        ),
        (
            "- Together: 1 of 2 variants, rate 0.50 (95% interval 0.09 to 0.91). The proposal of "
            "the specification for M3 is 0.60 at least for the reference and attribution defects."
        ),
        "",
        (
            f"Clean passages: 0 uptake findings in {entries['01']['words']} words of 1 passage, "
            "0.0 for each 1,000 words. The proposal of the specification for M3 is 4.0 at most."
        ),
    ]


async def test_a_finding_at_another_place_is_no_detection(tmp_path: Path) -> None:
    """The readers do not agree about a word that is not the place of the defect.

    The finding is a finding of a listed check, and the variant is not
    detected. In the clean passage, the same finding is an uptake finding.
    """
    chosen = settings(BINARY, tmp_path / "home")
    entries = {
        entry["item"]: entry
        for entry in await e3.prepare(chosen, small_corpus(tmp_path / "corpus", ("01",)))
    }
    async with Client(server.build_server(chosen)) as client:
        for name in ("01", "01-ambiguous-pronoun"):
            doc = entries[name]["doc"]
            listed = await call(client, "obligations", {"doc": doc, "kinds": ["REF"]})
            other = next(
                item
                for item in listed["obligations"]
                if [{"para": item["para"], "span": item["span"]}] != entries[name]["sites"]
            )
            ranges = [
                {"type": "discourse", "range": {"para": "p01", "span": span}}
                for span in ([0, 2], [4, 6])
            ]
            await read(client, doc, "b1", {other["id"]: ranges[0]})
            await read(client, doc, "b2", {other["id"]: ranges[1]})
    result = await e3.measure(chosen)
    assert result["defects"][0]["missed"] == ["01-ambiguous-pronoun"]
    assert result["clean"]["findings"] == 1
    assert result["clean"]["checks"] == {"DIFF-REF": 1}
    assert "1 uptake finding in" in e3.render(result)
    assert "(DIFF-REF 1)" in e3.render(result)


@pytest.mark.parametrize(
    ("detected", "read", "interval"),
    [
        (18, 30, (0.42, 0.75)),
        (30, 30, (0.89, 1.0)),
        (0, 30, (0.0, 0.11)),
        (1, 2, (0.09, 0.91)),
    ],
)
def test_the_interval_of_a_rate_is_the_score_interval_of_wilson(
    detected: int, read: int, interval: tuple[float, float]
) -> None:
    """A rate of a small number of variants has a wide interval, and the text shows it."""
    low, high = e3.interval(detected, read)
    assert (round(low, 2), round(high, 2)) == interval
    assert 0 <= low <= detected / read <= high <= 1


def test_a_type_with_no_variant_that_is_read_has_no_rate() -> None:
    """The text does not divide by zero."""
    assert e3.rate_text(0, 0) == "0 of 0 variants, no rate"


async def test_measure_needs_a_prepared_workspace(tmp_path: Path) -> None:
    """A workspace with no documents of a set is an error that says what to do."""
    chosen = settings(BINARY, tmp_path / "home")
    with pytest.raises(e3.SetError) as raised:
        await e3.measure(chosen)
    assert str(raised.value) == (
        f"The workspace {chosen.workspace} has no file e3.json. Call prepare first."
    )


def test_the_commands_prepare_and_measure_print_what_they_did(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """The commands take the directory of a workspace."""
    corpus = small_corpus(tmp_path / "corpus", ("01",))
    home = tmp_path / "home"
    assert e3.main(["prepare", str(home), "--corpus", str(corpus)]) == 0
    lines = capsys.readouterr().out.splitlines()
    assert lines[0] == f"Opened 3 documents in {home}. The file e3.json has their handles."
    assert lines[1].startswith("01\te3-01-")
    assert len(lines) == 4  # noqa: PLR2004 - the first line and the three documents
    assert e3.main(["measure", str(home)]) == 0
    assert capsys.readouterr().out.startswith(
        "E3: 3 documents. Read by 2 fresh readers or more, with no open obligation: 0.\n"
        "Not read: 01, 01-ambiguous-pronoun, 01-unclear-attribution.\n"
    )
    assert e3.main(["prepare", str(home), "--corpus", str(corpus)]) == 1
    assert capsys.readouterr().out.endswith("Use a new directory.\n")
