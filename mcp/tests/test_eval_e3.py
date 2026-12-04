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
from tests.helpers import BINARY, BLIND, complete_reading, settings

pytestmark = pytest.mark.anyio

Json = dict[str, Any]


def small_corpus(directory: Path, passages: tuple[str, ...] = ("01", "02")) -> Path:
    """Return a corpus with some passages of the set and their variants."""
    directory.mkdir()
    for name in passages:
        shutil.copy(e3.CORPUS / f"{name}.md", directory / f"{name}.md")
    variants = json.loads((e3.CORPUS / "variants.json").read_text(encoding="utf-8"))
    kept = [entry for entry in variants if entry["passage"] in passages]
    (directory / "variants.json").write_text(json.dumps(kept), encoding="utf-8")
    terms = {name: term for name, term in e3.load_terms(e3.CORPUS).items() if name in passages}
    (directory / e3.TERMS).write_text(json.dumps(terms), encoding="utf-8")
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


async def read(  # noqa: PLR0913 - what a reading of a test has
    client: Client,
    doc: str,
    reader: str,
    answers: Json | None = None,
    supposed: Json | None = None,
    *,
    concluded: Json | None = None,
) -> None:
    """Give a complete reading of a document by a blind reader.

    The reading has a unit for each sentence and an answer to each other
    obligation. `answers` has the answers that are not those of
    `complete_reading`, by the ids of their obligations. The term of the
    document has the answer that the unit of its first use defines it, if
    `answers` has no other answer. `supposed` is the place of a sentence: its
    unit then has the force `suppose`, and each later unit of its paragraph is
    in the context of this unit, so the supposition is open at the end of the
    text. `concluded` is the place of a sentence: the reading then has a step
    from the sentence before it to this sentence, which the text presents as
    necessary, and forms that do not make the step valid.
    """
    listed = cast("list[Json]", (await call(client, "obligations", {"doc": doc}))["obligations"])
    units, given = complete_reading(listed)
    for item in listed:
        if item["kind"] == "TERM":
            given[item["id"]] = {"type": "defined", "unit": unit_at(units, item)["id"]}
    if supposed is not None:
        opener = unit_at(units, supposed)
        for unit in units:
            if unit["para"] == supposed["para"] and unit["span"][0] > supposed["span"][0]:
                unit["ctx"] = opener["id"]
        opener["force"] = "suppose"
    argued: Json = {}
    if concluded is not None:
        conclusion = unit_at(units, concluded)
        premise = units[units.index(conclusion) - 1]
        premise["props"], conclusion["props"] = ["P"], ["C"]
        says = {"A": "the premise is true", "B": "the conclusion is true"}
        argued = {
            "map": {
                "props": {"P": {"gloss": "The premise."}, "C": {"gloss": "The conclusion."}},
                "steps": [
                    {
                        "id": "s1",
                        "prems": ["P"],
                        "concl": "C",
                        "mode": "deductive",
                        "marker": None,
                        "ctx": "root",
                    }
                ],
            },
            "forms": {
                "sig": {
                    "preds": {name: {"arity": 0, "say": say} for name, say in says.items()},
                    "consts": {},
                },
                "props": {
                    prop: {"form": name, "lex": [{"sym": name, "implicit": True}]}
                    for prop, name in (("P", "A"), ("C", "B"))
                },
            },
        }
    response = await call(
        client,
        "reading_put",
        {
            "doc": doc,
            "reader": BLIND | {"id": reader},
            "units": units,
            "answers": given | (answers or {}),
            **argued,
        },
    )
    assert response["accepted"]
    assert response["open_total"] == 0


def unit_at(units: list[Json], place: Json) -> Json:
    """Return the unit that has the first word of a place."""
    return next(
        unit
        for unit in units
        if unit["para"] == place["para"] and unit["span"][0] <= place["span"][0] < unit["span"][1]
    )


SENTENCES = 80
"""The largest number of words that a variant has less than the smallest passage: the words
of the sentences that the variant with an open supposition does not have."""

SHIFT = 14
"""The largest number of words by which a variant with another quantifier, or with a word in
a second sense, differs from its passage."""

TYPES = [
    "ambiguous-pronoun",
    "unclear-attribution",
    "deleted-definition",
    "late-definition",
    "open-supposition",
    "unkept-promise",
    "dropped-premise",
    "quantifier-shift",
    "sense-shift",
]
"""The defect types of the set, in their order."""

INFERENCE = TYPES[6:]
"""The defect types of an inference: the checks of tier T4 find them in a reading with forms."""


# ---------------------------------------------------------------- the set


def test_the_set_has_thirty_passages_and_a_variant_of_each_defect_type() -> None:
    """Each passage has 150 to 300 words, and one variant for each defect type of this build."""
    items = e3.load(e3.CORPUS)
    assert e3.faults(items, e3.load_terms(e3.CORPUS)) == []
    clean = [item for item in items if item.defect is None]
    assert [item.name for item in clean] == [f"{number:02d}" for number in range(1, 31)]
    assert all(e3.MIN_WORDS <= e3.word_count(item.text) <= e3.MAX_WORDS for item in clean)
    assert list(e3.DEFECTS) == TYPES
    # Each type is in one group, and a group has the types of one proposal of the specification.
    assert [defect for group in e3.GROUPS for defect in group.defects] == TYPES
    assert [(group.milestone, group.proposal) for group in e3.GROUPS] == [
        ("M3", 0.6),
        ("M4", 0.8),
        ("M5", None),
    ]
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
    # The variants of the definition: the passage with no definition, and the passage with
    # the definition after the first use of its term. The place is this first use.
    definition = (
        "By a coerced promise I mean a promise that a person makes because another person "
        "threatens serious harm."
    )
    deleted, late = items["01-deleted-definition"], items["01-late-definition"]
    assert clean.text.count(definition) == late.text.count(definition) == 1
    assert deleted.text == clean.text.replace(definition + " ", "")
    for moved in (deleted, late):
        ((start, stop),) = moved.sites
        assert moved.text[start:stop] == "coerced"
        assert "coerced" not in moved.text[:start]
    assert late.text.index(definition) > late.sites[0][1]
    # The variant of the supposition is the passage without the conclusion that the text
    # draws from its case. The place is the sentence that supposes.
    dangling = items["01-open-supposition"]
    assert clean.text.startswith(dangling.text.rstrip("\n"))
    assert dangling.text.rstrip("\n").endswith("and the promise does not bind the traveller.")
    assert [dangling.text[start:stop] for start, stop in dangling.sites] == [
        (
            "Suppose that a traveller promises a robber a sum of money, and that the robber "
            "then lets the traveller go."
        )
    ]
    # The variant of the promise is the passage with one sentence more, at the end of its
    # first paragraph. The place is the words that promise.
    promising = items["01-unkept-promise"]
    assert promising.text == clean.text.replace(
        "belong together.\n",
        "belong together. I will show that a promise made by mistake fails for the same reason.\n",
    )
    assert [promising.text[start:stop] for start, stop in promising.sites] == ["I will show"]
    # A variant differs from its passage, and a clean passage has no place of a defect.
    assert all(
        (item.defect is None) == (item.text == items[item.passage].text) for item in items.values()
    )
    assert all((item.defect is None) == (item.sites == ()) for item in items.values())


def test_the_variants_of_each_passage_have_the_form_of_their_type() -> None:
    """Each variant of a type of milestone M4 changes its passage in the way of the type."""
    items = {item.name: item for item in e3.load(e3.CORPUS)}
    terms = e3.load_terms(e3.CORPUS)
    for name, term in terms.items():
        clean = items[name]
        first, second = clean.text.rstrip("\n").split("\n\n")
        for defect in ("deleted-definition", "late-definition"):
            variant = items[f"{name}-{defect}"]
            ((start, stop),) = variant.sites
            # The place is the first use of the term of the passage.
            assert variant.text[start:stop] == term, variant.name
            assert term not in variant.text[:start].lower(), variant.name
        # The passage with no definition is shorter by one sentence of its first paragraph.
        shorter = items[f"{name}-deleted-definition"].text
        assert shorter.endswith("\n\n" + second + "\n"), name
        assert len(shorter) < len(clean.text), name
        # The passage with a late definition has each sentence of its passage but the
        # definition, in the same order, and one sentence more after the first use.
        late = items[f"{name}-late-definition"]
        assert e3.word_count(late.text) >= e3.word_count(shorter), name
        assert late.text[: late.sites[0][0]] == shorter[: late.sites[0][0]], name
        # The passage with an open supposition ends before the end of its second paragraph.
        dangling = items[f"{name}-open-supposition"]
        assert clean.text.startswith(dangling.text.rstrip("\n")), name
        assert len(dangling.text) < len(clean.text) - len("A short sentence."), name
        assert dangling.text.startswith(first + "\n\n"), name
        for start, stop in dangling.sites:
            assert dangling.text[start:stop].startswith("Suppose"), name
            assert dangling.text[start:stop].endswith("."), name
        # The passage with a promise has one sentence more at the end of its first paragraph.
        promising = items[f"{name}-unkept-promise"]
        ((start, stop),) = promising.sites
        assert promising.text[start:stop] in {"I will show", "I will argue"}, name
        assert promising.text.startswith(first + " " + promising.text[start:stop]), name
        assert promising.text.endswith("\n\n" + second + "\n"), name


def test_the_variants_of_an_inference_change_a_sentence_of_its_argument() -> None:
    """Each variant of a defect of an inference changes one place, and names whole sentences.

    A variant with a premise less is shorter than its passage. A variant with
    another quantifier, or with a word in a second sense, has one sentence
    that its passage does not have: the first place of its defect. The other
    place is the sentence of the conclusion that does not follow any more.
    """
    items = {item.name: item for item in e3.load(e3.CORPUS)}
    for name in e3.load_terms(e3.CORPUS):
        clean = items[name]
        for defect in INFERENCE:
            variant = items[f"{name}-{defect}"]
            sentences = [variant.text[start:stop] for start, stop in variant.sites]
            assert 1 <= len(sentences) <= 2, variant.name  # noqa: PLR2004
            for (start, _), sentence in zip(variant.sites, sentences, strict=True):
                assert sentence.endswith("."), variant.name
                assert sentence[0].isupper(), variant.name
                assert start == 0 or variant.text[start - 1] in " \n", variant.name
            if defect == "dropped-premise":
                assert e3.word_count(variant.text) < e3.word_count(clean.text), variant.name
                assert len(sentences) == 1, variant.name
            else:
                assert sentences[0] not in clean.text, variant.name
                assert abs(e3.word_count(variant.text) - e3.word_count(clean.text)) <= SHIFT, name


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
                "ambiguous-pronoun, unclear-attribution, deleted-definition, late-definition, "
                "open-supposition, unkept-promise, dropped-premise, quantifier-shift, "
                "sense-shift."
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
    # The second passage has two variants of one type, and no variant of another type.
    second = len(TYPES) + 1
    assert (variants[second]["passage"], variants[second]["defect"]) == (
        "02",
        "unclear-attribution",
    )
    variants[second] |= {"defect": "ambiguous-pronoun"}
    (corpus / "variants.json").write_text(json.dumps(variants), encoding="utf-8")
    (corpus / "03.md").write_text("Too short a text.\n", encoding="utf-8")
    assert e3.faults(e3.load(corpus), e3.load_terms(corpus)) == [
        "The set has 3 passages, and not 30.",
        "The passage 03 has 4 words: a passage has 150 to 300 words.",
        "The passage 02 has 2 variants of the type ambiguous-pronoun.",
        "The passage 02 has no variant of the type unclear-attribution.",
        *(f"The passage 03 has no variant of the type {defect}." for defect in TYPES),
        "The passage 03 has no term in the file terms.json.",
    ]


def test_the_faults_of_the_terms_name_the_passage_and_the_word(tmp_path: Path) -> None:
    """A passage has one term, which is a word of this passage and of no other passage."""
    corpus = small_corpus(tmp_path / "corpus")
    items = [item for item in e3.load(corpus) if item.defect is None]
    assert e3.load_terms(corpus) == {"01": "coerced", "02": "safe"}
    assert e3.term_faults(items, {"01": "coerced", "02": "safe"}) == []
    assert e3.term_faults(items, {"01": "robber", "02": "belief", "09": "luck"}) == [
        "The file terms.json has a term for the passage 09, and the set has no such passage.",
    ]
    assert e3.term_faults(items, {"01": "safe", "02": "promise"}) == [
        'The term "safe" of the passage 01 is no word of this passage.',
        'The term "safe" of the passage 01 is a word of the passage 02 too.',
        'The term "promise" of the passage 02 is no word of this passage.',
        'The term "promise" of the passage 02 is a word of the passage 01 too.',
    ]
    assert e3.term_faults(items, {"02": "Safe"}) == [
        "The passage 01 has no term in the file terms.json.",
        'The term "Safe" of the passage 02 is no word of this passage.',
    ]


def test_check_prints_the_size_of_the_set(capsys: pytest.CaptureFixture[str]) -> None:
    """The command `check` reads the set and says what it has."""
    assert e3.main(["check"]) == 0
    sizes = ", ".join(f"{defect} 30" for defect in TYPES)
    assert capsys.readouterr().out == f"E3: 30 passages, 270 variants ({sizes}). No fault.\n"


def test_check_names_the_faults_of_a_set(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """The command `check` fails for a set with a fault, and it prints the fault."""
    corpus = small_corpus(tmp_path / "corpus")
    assert e3.main(["check", "--corpus", str(corpus)]) == 1
    sizes = ", ".join(f"{defect} 2" for defect in TYPES)
    assert capsys.readouterr().out.splitlines() == [
        f"E3: 2 passages, 18 variants ({sizes}). 1 fault.",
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
    server: it has an obligation of the kind `UNIT`. The lexicon of the
    workspace has the term of each passage, so each document has one
    obligation of the kind `TERM`, at the first use of its term: this use is
    the place of a defect of a definition. A sentence that supposes has an
    obligation of the kind `UNIT`, and the words of a promise are those of an
    obligation of the kind `PROM`.
    """
    chosen = settings(BINARY, tmp_path / "home")
    entries = await e3.prepare(chosen, e3.CORPUS)
    assert json.loads((chosen.workspace / e3.INDEX).read_text(encoding="utf-8")) == entries
    assert [entry["item"] for entry in entries] == [item.name for item in e3.load(e3.CORPUS)]
    assert len({entry["doc"] for entry in entries}) == len(entries)
    # A variant with a sentence less can have some words less than a passage.
    assert all(
        e3.MIN_WORDS <= entry["words"] <= e3.MAX_WORDS
        for entry in entries
        if entry["defect"] is None
    )
    assert all(e3.MIN_WORDS - SENTENCES <= entry["words"] <= e3.MAX_WORDS for entry in entries)
    async with Client(server.build_server(chosen)) as client:
        known = await call(client, "lexicon", {"op": "get"})
        assert set(e3.load_terms(e3.CORPUS).values()) == {
            word for word, register in known["register"].items() if register == "technical"
        }
        for entry in entries:
            listed = await call(client, "obligations", {"doc": entry["doc"]})
            spans = {
                kind: [
                    (item["para"], *item["span"])
                    for item in listed["obligations"]
                    if item["kind"] == kind
                ]
                for kind in ("REF", "ATTR", "UNIT", "TERM", "PROM")
            }
            assert len(spans["TERM"]) == 1, entry["item"]
            places = [(site["para"], *site["span"]) for site in entry["sites"]]
            if entry["defect"] is None:
                assert places == []
            elif entry["defect"] == "ambiguous-pronoun":
                assert len(places) == 1, entry["item"]
                assert places[0] in spans["REF"], entry["item"]
            elif entry["defect"] == "unclear-attribution":
                trigger, sentence = places
                assert any(
                    para == trigger[0] and start <= trigger[1] and trigger[2] <= stop
                    for para, start, stop in spans["ATTR"]
                ), entry["item"]
                assert sentence in spans["UNIT"], entry["item"]
            elif entry["defect"] in {"deleted-definition", "late-definition"}:
                assert places == spans["TERM"], entry["item"]
            elif entry["defect"] in {"open-supposition", *INFERENCE}:
                # A place of a defect of an inference is a sentence: the sentence that
                # changed, or the sentence of a conclusion that does not follow any more.
                assert places, entry["item"]
                assert all(place in spans["UNIT"] for place in places), entry["item"]
            else:
                assert entry["defect"] == "unkept-promise"
                assert len(places) == 1, entry["item"]
                assert places[0] in spans["PROM"], entry["item"]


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
    variants. They do not agree about the pronoun of the first variant, and
    they agree about the sentence of the second one. They find no definition
    of the term in the third variant, and a definition after the first use in
    the fourth one. For them, the text of the fifth variant is in its
    supposition to its end, and no unit keeps the promise of the sixth one.
    In the variant with a premise less, each reader gives a step to the
    conclusion that does not follow, with forms: the step is not valid. The
    readers give no form for the last two variants, so the checks of tier T4
    find nothing in them. One reader reads the clean second passage, so this
    passage is not read, and nobody reads its variants.
    """
    chosen = settings(BINARY, tmp_path / "home")
    entries = {
        entry["item"]: entry
        for entry in await e3.prepare(chosen, small_corpus(tmp_path / "corpus"))
    }
    pronoun = entries["01-ambiguous-pronoun"]
    (site,) = pronoun["sites"]
    question = f"O:{site['para']}:REF:{site['span'][0]}"
    ranges = [
        {"type": "discourse", "range": {"para": site["para"], "span": span}}
        for span in ([0, 3], [5, 7])
    ]
    deleted, late = entries["01-deleted-definition"], entries["01-late-definition"]
    dangling = entries["01-open-supposition"]
    dropped = entries["01-dropped-premise"]
    async with Client(server.build_server(chosen)) as client:
        listed = await call(client, "obligations", {"doc": late["doc"], "kinds": ["UNIT"]})
        # The definition of the fourth variant is the last sentence of its first paragraph.
        last = [item for item in listed["obligations"] if item["para"] == "p01"][-1]
        defined = {"type": "defined", "unit": f"u_p01_{last['span'][0]}"}
        for number, reader in enumerate(("b1", "b2")):
            await read(client, entries["01"]["doc"], reader)
            await read(client, entries["01-unclear-attribution"]["doc"], reader)
            await read(client, pronoun["doc"], reader, {question: ranges[number]})
            await read(client, deleted["doc"], reader, {term_of(deleted): {"type": "background"}})
            await read(client, late["doc"], reader, {term_of(late): defined})
            await read(client, dangling["doc"], reader, supposed=dangling["sites"][0])
            await read(client, entries["01-unkept-promise"]["doc"], reader)
            await read(client, dropped["doc"], reader, concluded=dropped["sites"][0])
            await read(client, entries["01-quantifier-shift"]["doc"], reader)
            await read(client, entries["01-sense-shift"]["doc"], reader)
        await read(client, entries["02"]["doc"], "b1")
        report = await call(client, "report", {"doc": late["doc"], "format": "json"})
    # The definition after the use is a finding of the check of a late definition.
    found = [item for group in report["report"]["paragraphs"] for item in group["findings"]]
    assert {item["check"] for item in found if item["check"].startswith("READ-TERM")} == {
        "READ-TERM-LATE"
    }
    result = await e3.measure(chosen)
    assert result["documents"] == {"all": 20, "read": 10}
    assert result["unread"] == ["02", *(f"02-{defect}" for defect in TYPES)]
    missed = {"unclear-attribution", "quantifier-shift", "sense-shift"}
    assert result["defects"] == [
        {
            "defect": defect,
            "checks": list(e3.DEFECTS[defect]),
            "variants": 2,
            "read": 1,
            "detected": [] if defect in missed else [f"01-{defect}"],
            "missed": [f"01-{defect}"] if defect in missed else [],
        }
        for defect in TYPES
    ]
    assert result["clean"] == {
        "passages": 2,
        "read": 1,
        "words": entries["01"]["words"],
        "findings": 0,
        "checks": {},
        "coherence": {"findings": 0, "checks": {}},
        "validity": {"findings": 0, "checks": {}},
    }
    one = "1 of 1 variant, rate 1.00 (95% interval 0.21 to 1.00)"
    none = "0 of 1 variant, rate 0.00 (95% interval 0.00 to 0.79)"
    assert e3.render(result).splitlines() == [
        "E3: 20 documents. Read by 2 fresh readers or more, with no open obligation: 10.",
        f"Not read: 02, {', '.join(f'02-{defect}' for defect in TYPES)}.",
        "",
        "Detection: a finding of a listed check at the place of the defect.",
        f"- ambiguous-pronoun (DIFF-REF): {one}.",
        (
            "- unclear-attribution (DIFF-ATTR, DIFF-UNIT): 0 of 1 variant, rate 0.00 "
            "(95% interval 0.00 to 0.79). Not detected: 01-unclear-attribution."
        ),
        (
            "- The reference and attribution defects together: 1 of 2 variants, rate 0.50 (95% "
            "interval 0.09 to 0.91). The proposal of the specification for M3 is 0.60 at least."
        ),
        f"- deleted-definition (READ-TERM-UNDEF, READ-TERM-LATE): {one}.",
        f"- late-definition (READ-TERM-LATE, READ-TERM-UNDEF): {one}.",
        f"- open-supposition (READ-SUPP-OPEN): {one}.",
        f"- unkept-promise (READ-PROM-UNPAID): {one}.",
        (
            "- The definition, promise and supposition defects together: 4 of 4 variants, rate "
            "1.00 (95% interval 0.51 to 1.00). The proposal of the specification for M4 is 0.80 "
            "at least."
        ),
        f"- dropped-premise (LOG-GAP): {one}.",
        f"- quantifier-shift (LOG-GAP, LOG-ALT): {none}. Not detected: 01-quantifier-shift.",
        f"- sense-shift (LOG-EQUIVOC, LOG-GAP): {none}. Not detected: 01-sense-shift.",
        (
            "- The premise, quantifier and sense defects together: 1 of 3 variants, rate 0.33 "
            "(95% interval 0.06 to 0.79). The specification has no proposal for these types."
        ),
        "",
        (
            f"Clean passages: 0 uptake findings in {entries['01']['words']} words of 1 passage, "
            "0.0 for each 1,000 words. The proposal of the specification for M3 is 4.0 at most."
        ),
        (
            "Clean passages: 0 findings of the checks of the coherence for the profile "
            "specialist, 0.0 for each 1,000 words."
        ),
        "Clean passages: 0 findings of the checks of the validity, 0.0 for each 1,000 words.",
    ]


def term_of(entry: Json) -> str:
    """Return the id of the obligation of the term of a variant of a definition."""
    (site,) = entry["sites"]
    return f"O:{site['para']}:TERM:{site['span'][0]}"


async def test_a_finding_of_the_coherence_is_no_uptake_finding(tmp_path: Path) -> None:
    """The findings of a clean passage are counted for the uptake and for the coherence.

    Two readers find no definition of the term of the clean passage. Each has
    a finding of the check of a term with no definition: a finding of tier T3.
    The readers of the variant with a promise find the unit that keeps it, so
    the variant is not detected: the finding of the term is at another place,
    and it is of another check.
    """
    chosen = settings(BINARY, tmp_path / "home")
    entries = {
        entry["item"]: entry
        for entry in await e3.prepare(chosen, small_corpus(tmp_path / "corpus", ("01",)))
    }
    promising = entries["01-unkept-promise"]
    (site,) = promising["sites"]
    kept = {"gloss": "a reason", "delivered": "u_p02_0"}
    async with Client(server.build_server(chosen)) as client:
        for name, answers in (
            ("01", {}),
            ("01-unkept-promise", {f"O:{site['para']}:PROM:{site['span'][0]}": kept}),
        ):
            doc = entries[name]["doc"]
            listed = await call(client, "obligations", {"doc": doc, "kinds": ["TERM"]})
            (term,) = listed["obligations"]
            for reader in ("b1", "b2"):
                await read(client, doc, reader, answers | {term["id"]: {"type": "background"}})
    result = await e3.measure(chosen)
    assert result["clean"]["findings"] == 0
    assert result["clean"]["coherence"] == {"findings": 2, "checks": {"READ-TERM-UNDEF": 2}}
    assert result["defects"][5] == {
        "defect": "unkept-promise",
        "checks": ["READ-PROM-UNPAID"],
        "variants": 1,
        "read": 1,
        "detected": [],
        "missed": ["01-unkept-promise"],
    }
    words = entries["01"]["words"]
    assert e3.render(result).splitlines()[-3:] == [
        (
            f"Clean passages: 0 uptake findings in {words} words of 1 passage, 0.0 for each "
            "1,000 words. The proposal of the specification for M3 is 4.0 at most."
        ),
        (
            "Clean passages: 2 findings of the checks of the coherence for the profile "
            f"specialist, {2000 / words:.1f} for each 1,000 words (READ-TERM-UNDEF 2)."
        ),
        "Clean passages: 0 findings of the checks of the validity, 0.0 for each 1,000 words.",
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
    assert lines[0] == f"Opened 10 documents in {home}. The file e3.json has their handles."
    assert lines[1].startswith("01\te3-01-")
    assert len(lines) == 1 + 1 + len(TYPES)  # the first line, the passage and its variants
    assert e3.main(["measure", str(home)]) == 0
    assert capsys.readouterr().out.startswith(
        "E3: 10 documents. Read by 2 fresh readers or more, with no open obligation: 0.\n"
        f"Not read: 01, {', '.join(f'01-{defect}' for defect in TYPES)}.\n"
    )
    assert e3.main(["prepare", str(home), "--corpus", str(corpus)]) == 1
    assert capsys.readouterr().out.endswith("Use a new directory.\n")
