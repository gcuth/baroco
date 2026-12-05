"""The model of the obligations gives what cases that are made by hand state.

The Lean tests of `Baroco/Oblig/Gen.lean` state the same cases for the
library. So the library and the model of the oracle have one set of
expectations, and the golden cases compare the two on whole responses.
"""

from tests import oracle_oblig as oblig
from tests import oracle_syntax as syntax

WORKED = (
    "Every event has a cause . So there is something that caused every event . "
    "If something caused every event , it existed before anything else . "
    "Therefore something existed before anything else ."
)
"""The words of the worked example of the specification, appendix C."""

TRIGGERS: dict[str, list[oblig.Trigger]] = {
    "REF": [
        ("it", {}),
        ("this", {}),
        ("that", {"narrow": ["PRON", "DET"]}),
        ("one", {"narrow": ["PRON"]}),
    ],
    "CONN": [
        ("so", {}),
        ("if", {}),
        ("even if", {}),
        ("therefore", {}),
        ("it follows that", {}),
        ("before", {"narrow": ["SCONJ", "CCONJ"]}),
    ],
    "ATTR": [("on this view", {}), ("on * 's account", {})],
}


def view(
    words: str, rows: list[syntax.Word] | None = None, breaks: tuple[int, ...] = ()
) -> oblig.Para:
    """Return the view of a paragraph with the id `p01`.

    `words` holds the words with a space between each two of them. A sentence
    ends after a full stop or a question mark, or before a word whose number
    is in `breaks` if the paragraph has rows.
    """
    forms = words.split(" ")
    ends = [number + 1 for number, form in enumerate(forms) if form in {".", "?"}]
    if rows is not None:
        ends = [*breaks, len(forms)]
    elif not ends or ends[-1] != len(forms):
        ends.append(len(forms))
    sentences = [
        oblig.Sentence(
            start,
            stop,
            sum(1 for form in forms[start:stop] if form[0].isalnum()),
            forms[stop - 1] == "?",
        )
        for start, stop in zip([0, *ends], ends, strict=False)
    ]
    return oblig.Para(
        "p01",
        [form.lower() for form in forms],
        [form[0].isalnum() for form in forms],
        sentences,
        lambda start, stop: " ".join(forms[start:stop]),
        rows,
    )


def rows_of(*rows: tuple[str, int | None, str]) -> list[syntax.Word]:
    """Return typed rows: each row is its part of speech, its head and its relation."""
    return [
        syntax.Word(number, "", "", upos, {}, head, relation, None)
        for number, (upos, head, relation) in enumerate(rows)
    ]


def ids(para: oblig.Para) -> list[str]:
    """Return the ids of the obligations of a paragraph."""
    return [item["id"] for item in oblig.raised(para, TRIGGERS)[0]]


def test_the_worked_example_gives_eight_obligations_and_three_silent_places() -> None:
    """Appendix C: four units, three connectives and one reference; `that` and `before` twice."""
    found, silent = oblig.raised(view(WORKED), TRIGGERS)
    assert [item["id"] for item in found] == [
        "O:p01:UNIT:0",
        "O:p01:UNIT:6",
        "O:p01:CONN:6",
        "O:p01:UNIT:15",
        "O:p01:CONN:15",
        "O:p01:REF:21",
        "O:p01:UNIT:27",
        "O:p01:CONN:27",
    ]
    assert silent == [("REF", "that"), ("CONN", "before"), ("CONN", "before")]
    assert oblig.silent_counts(silent) == [
        {"kind": "REF", "trigger": "that", "count": 1},
        {"kind": "CONN", "trigger": "before", "count": 2},
    ]


def test_a_record_has_the_fields_of_its_kind() -> None:
    """A unit has no trigger; a connective has the text of its trigger and quotes the words."""
    found, _ = oblig.raised(view(WORKED), TRIGGERS)
    assert found[0] == {
        "id": "O:p01:UNIT:0",
        "kind": "UNIT",
        "para": "p01",
        "span": [0, 6],
        "question": "What does this sentence say, with what force, and who says it?",
        "answer_type": "units",
        "source": "sentence",
    }
    assert found[2] == {
        "id": "O:p01:CONN:6",
        "kind": "CONN",
        "para": "p01",
        "span": [6, 7],
        "question": 'Which relation does "So" signal, and between which units?',
        "answer_type": "relation",
        "source": "trigger",
        "trigger": "so",
    }


def test_a_question_mark_raises_a_question() -> None:
    """A sentence that ends in a question mark raises a question after its unit."""
    assert ids(view("It follows . So what ? We ask .")) == [
        "O:p01:UNIT:0",
        "O:p01:REF:0",
        "O:p01:UNIT:3",
        "O:p01:CONN:3",
        "O:p01:QUEST:3",
        "O:p01:UNIT:6",
    ]
    assert ids(view("? !")) == []


def test_the_longest_trigger_wins_in_one_kind() -> None:
    """`Even if` is one connective, and the kinds do not hide each other."""
    assert ids(view("Even if it holds , so what ?")) == [
        "O:p01:UNIT:0",
        "O:p01:CONN:0",
        "O:p01:QUEST:0",
        "O:p01:REF:2",
        "O:p01:CONN:5",
    ]
    assert ids(view("It follows that the point holds .")) == [
        "O:p01:UNIT:0",
        "O:p01:REF:0",
        "O:p01:CONN:0",
    ]
    assert ids(view("On this view the point holds .")) == [
        "O:p01:UNIT:0",
        "O:p01:ATTR:0",
        "O:p01:REF:1",
    ]


def test_a_trigger_can_have_a_form_for_any_word() -> None:
    """The form `*` is one word with a letter or a digit."""
    found, _ = oblig.raised(view("On Smith 's account the point holds ."), TRIGGERS)
    assert found[1]["span"] == [0, 4]
    assert found[1]["trigger"] == "on * 's account"
    assert ids(view("On , 's account the point holds .")) == ["O:p01:UNIT:0"]


def test_the_head_of_a_clause_raises_a_unit() -> None:
    """With rows, each clause has a unit at its head, and a narrow form reads its row."""
    rows = rows_of(
        ("SCONJ", 2, "mark"),
        ("PRON", 2, "nsubj"),
        ("VERB", 7, "advcl"),
        ("DET", 4, "det"),
        ("NOUN", 2, "obj"),
        ("PUNCT", 2, "punct"),
        ("PRON", 7, "nsubj"),
        ("VERB", None, "root"),
        ("ADP", 9, "case"),
        ("PRON", 7, "obl"),
        ("ADV", 9, "advmod"),
        ("PUNCT", 7, "punct"),
    )
    para = view("If something caused every event , it existed before anything else .", rows)
    found, silent = oblig.raised(para, TRIGGERS)
    assert [(item["id"], item["source"]) for item in found] == [
        ("O:p01:UNIT:0", "sentence"),
        ("O:p01:CONN:0", "trigger"),
        ("O:p01:UNIT:2", "clause"),
        ("O:p01:REF:6", "trigger"),
        ("O:p01:UNIT:7", "clause"),
    ]
    assert found[2]["span"] == [2, 3]
    assert found[2]["question"] == (
        'What does the clause with the head "caused" say, with what force, and who says it?'
    )
    assert silent == [("CONN", "before")]


def test_a_clause_at_the_first_word_has_the_unit_of_the_sentence() -> None:
    """A sentence whose first word is the head of a clause has one unit at this word."""
    rows = rows_of(
        ("VERB", None, "root"),
        ("PRON", 3, "nsubj"),
        ("PRON", 3, "nsubj"),
        ("VERB", 0, "ccomp"),
        ("PUNCT", 0, "punct"),
    )
    found, silent = oblig.raised(view("Recall that it holds .", rows), TRIGGERS)
    assert [(item["id"], item["source"], item["span"]) for item in found] == [
        ("O:p01:UNIT:0", "clause", [0, 1]),
        ("O:p01:REF:1", "trigger", [1, 2]),
        ("O:p01:REF:2", "trigger", [2, 3]),
        ("O:p01:UNIT:3", "clause", [3, 4]),
    ]
    assert silent == []


def test_the_lines_of_a_result() -> None:
    """The text counts the obligations by kind, and the silent places by trigger."""
    found, silent = oblig.raised(view(WORKED), TRIGGERS)
    assert oblig.count_line(found) == "Obligations: 8 (UNIT 4, REF 1, CONN 3)."
    assert oblig.count_line([]) == "Obligations: 0."
    assert oblig.line(found[5]) == 'O:p01:REF:21 [21, 22) What does "it" refer to?'
    assert oblig.silent_line(oblig.silent_counts(silent)) == (
        "Places where a narrow form raised no obligation: 3 (REF that 1, CONN before 2)."
    )
    assert oblig.silent_line([]) == "Places where a narrow form raised no obligation: 0."
    assert oblig.kind_counts(found) == {
        "UNIT": 4,
        "REF": 1,
        "CONN": 3,
        "ATTR": 0,
        "STANCE": 0,
        "QUEST": 0,
        "PROM": 0,
        "BACK": 0,
        "SCOPE": 0,
        "MODAL": 0,
        "QUANT": 0,
        "NEGC": 0,
        "TERM": 0,
        "DEF": 0,
        "CMP": 0,
        "EX": 0,
        "QUOTE": 0,
        "CITE": 0,
        "RANGE": 0,
    }


BEARING: dict[str, list[oblig.Trigger]] = TRIGGERS | {
    "MODAL": [("must", {})],
    "QUANT": [("every", {}), ("few", {}), ("a few", {})],
    "SCOPE": [
        ("something", {}),
        ("anything", {}),
        ("no one", {}),
        ("not", {}),
        ("if", {}),
        ("never", {"narrow": ["ADV"]}),
        ("a", {"weak": True}),
        ("some", {"weak": True}),
        ("must", {"weak": True}),
        ("few", {"narrow": ["ADJ"]}),
    ],
}
"""The triggers of the tests, with scope-bearing forms of the three kinds. The forms `never`
and `few` of the kind `SCOPE` are narrow, and the forms `a`, `some` and `must` are weak."""


def scopes(para: oblig.Para) -> list[tuple[list[int], list[list[int]]]]:
    """Return the words and the items of each obligation of the kind `SCOPE` of a paragraph."""
    found, _ = oblig.raised(para, BEARING)
    return [(item["span"], item["items"]) for item in found if item["kind"] == "SCOPE"]


def test_a_sentence_with_two_scope_bearing_items_raises_an_order() -> None:
    """Appendix C: each sentence of the worked example raises an order of scope."""
    found, _ = oblig.raised(view(WORKED), BEARING)
    assert scopes(view(WORKED)) == [
        ([0, 6], [[0, 1], [3, 4]]),
        ([6, 15], [[9, 10], [12, 13]]),
        ([15, 27], [[15, 16], [16, 17], [18, 19], [24, 25]]),
        ([27, 34], [[28, 29], [31, 32]]),
    ]
    first = next(item for item in found if item["kind"] == "SCOPE")
    assert first == {
        "id": "O:p01:SCOPE:0",
        "kind": "SCOPE",
        "para": "p01",
        "span": [0, 6],
        "question": 'Which takes scope over which: "Every" (0), "a" (3)?',
        "answer_type": "order",
        "source": "sentence",
        "items": [[0, 1], [3, 4]],
    }
    assert [item["id"] for item in found][:3] == ["O:p01:UNIT:0", "O:p01:SCOPE:0", "O:p01:QUANT:0"]
    assert not any("items" in item for item in found if item["kind"] != "SCOPE")


def test_weak_items_alone_raise_no_order() -> None:
    """A weak form is an item only with an item that is not weak in its sentence."""
    assert scopes(view("A dog bit a man .")) == []
    assert scopes(view("Some dog bit a man .")) == []
    assert scopes(view("Every dog barks .")) == []
    assert scopes(view("Every dog barks . It is not so .")) == []
    assert scopes(view("A dog did not bite a man .")) == [([0, 8], [[0, 1], [3, 4], [5, 6]])]


def test_the_forms_of_the_three_kinds_match_as_one_list() -> None:
    """The longest match wins: `a few` is one item, and so is `no one`."""
    assert scopes(view("A few dogs bit a man .")) == [([0, 7], [[0, 2], [4, 5]])]
    assert scopes(view("No one must go .")) == [([0, 5], [[0, 2], [2, 3]])]
    found, _ = oblig.raised(view("No one must go ."), BEARING)
    assert [item["question"] for item in found if item["kind"] == "SCOPE"] == [
        'Which takes scope over which: "No one" (0), "must" (2)?'
    ]


def test_an_item_is_weak_only_if_each_of_its_forms_is_weak() -> None:
    """The word `must` is a weak form of the kind `SCOPE`, and a modal word that is not weak."""
    assert scopes(view("It must be a dog .")) == [([0, 6], [[1, 2], [3, 4]])]


def test_a_narrow_scope_bearing_form_counts_where_its_row_has_its_part_of_speech() -> None:
    """Each other place of the form is a silent place, unless another form raises there."""
    words = "It never fits every case ."
    tags = ("PRON", "ADV", "VERB", "DET", "NOUN", "PUNCT")
    rows = rows_of(*((tag, None if number == 1 else 1, "dep") for number, tag in enumerate(tags)))
    assert scopes(view(words)) == []
    assert oblig.raised(view(words), BEARING)[1] == [("SCOPE", "never")]
    assert scopes(view(words, rows)) == [([0, 6], [[1, 2], [3, 4]])]
    assert oblig.raised(view(words, rows), BEARING)[1] == []
    # The word `few` is a quantifier too: the place is an item, and no silent place.
    assert scopes(view("Few dogs bit a man .")) == [([0, 6], [[0, 1], [3, 4]])]
    assert oblig.raised(view("Few dogs bit a man ."), BEARING)[1] == []


DENYING: dict[str, list[oblig.Trigger]] = {
    "REF": [("it", {})],
    "NEGC": [
        ("not", {}),
        ("n't", {}),
        ("no", {}),
        ("hardly", {"narrow": ["ADV"]}),
        ("but", {"correction": True}),
        ("rather", {"correction": True}),
        ("instead", {"correction": True}),
        ("—", {"correction": True}),
        (";", {"correction": True}),
    ],
}
"""The triggers of the tests of the kind `NEGC`: negations, a narrow negation, and correction
forms."""


def denials(para: oblig.Para) -> list[list[int]]:
    """Return the words of each obligation of the kind `NEGC` of a paragraph."""
    found, _ = oblig.raised(para, DENYING)
    return [item["span"] for item in found if item["kind"] == "NEGC"]


def test_a_negation_with_a_correction_form_raises_a_denial() -> None:
    """The obligation has the words from the negation to the correction form."""
    found, _ = oblig.raised(view("It is not a bug , but a feature ."), DENYING)
    assert [item for item in found if item["kind"] == "NEGC"] == [
        {
            "id": "O:p01:NEGC:2",
            "kind": "NEGC",
            "para": "p01",
            "span": [2, 7],
            "question": (
                'Was the claim that the text denies with "not", before "but", put forward, '
                "and where?"
            ),
            "answer_type": "denial",
            "source": "trigger",
            "trigger": "not",
        }
    ]
    assert denials(view("It is not a bug — it is a feature .")) == [[2, 6]]
    assert denials(view("The plan is not valid ; the second premise is false .")) == [[3, 6]]
    assert denials(view("It is n't a bug , but a feature .")) == [[2, 7]]


def test_the_correction_form_can_open_the_next_sentence() -> None:
    """A correction form at another place of the next sentence corrects nothing."""
    assert denials(view("The mind is not a machine . Rather , it is a process .")) == [[3, 8]]
    assert denials(view("We do not ban them . Instead we tax them .")) == [[2, 7]]
    assert denials(view("The mind is not a machine . It is rather a process .")) == []
    assert denials(view("It is not so . It is so . Rather , it is so .")) == []


def test_a_negation_alone_and_a_correction_form_alone_raise_nothing() -> None:
    """A denial needs the two, in this order."""
    assert denials(view("It is not a bug .")) == []
    assert denials(view("It is a bug , but a small one .")) == []
    assert denials(view("It is a bug ; but it is not a large one .")) == []
    assert [item["id"] for item in oblig.raised(view("But it works ."), DENYING)[0]] == [
        "O:p01:UNIT:0",
        "O:p01:REF:1",
    ]


def test_no_other_form_of_the_kind_is_between_the_negation_and_the_correction() -> None:
    """Of two negations, the second one has the correction; of two corrections, the first."""
    assert denials(view("It is not that he did not try , but that he failed .")) == [[6, 10]]
    assert denials(view("It is not a bug , but a feature — a good one .")) == [[2, 7]]
    assert denials(view("It is not red but blue , and not big but small .")) == [[2, 5], [8, 11]]


def test_a_narrow_negation_needs_its_part_of_speech() -> None:
    """Each other place of a narrow negation is a silent place."""
    words = "It hardly fits , but it works ."
    tags = ("PRON", "ADV", "VERB", "PUNCT", "CCONJ", "PRON", "VERB", "PUNCT")
    rows = rows_of(*((tag, None if number == 1 else 1, "dep") for number, tag in enumerate(tags)))
    assert denials(view(words)) == []
    assert oblig.raised(view(words), DENYING)[1] == [("NEGC", "hardly")]
    assert denials(view(words, rows)) == [[1, 5]]
    assert oblig.raised(view(words, rows), DENYING)[1] == []


TECHNICAL = {"supervenience", "premise"}
"""The words with the register `technical` in the tests of the kind `TERM`."""


def lemmatized(words: str, lemmas: str) -> oblig.Para:
    """Return the view of a paragraph with rows, where each word has a lemma.

    The rows are one sentence with no verb.
    """
    forms = words.split(" ")
    rows = [
        syntax.Word(number, form, lemma, "X", {}, None if number == 0 else 0, "dep", None)
        for number, (form, lemma) in enumerate(zip(forms, lemmas.split(" "), strict=True))
    ]
    plain = view(words, rows)
    return oblig.Para(
        plain.id, plain.keys, plain.lexical, plain.sentences, plain.quote, rows, lemmas.split(" ")
    )


def test_the_first_use_of_a_technical_term_raises_a_question() -> None:
    """A later use raises nothing, and the terms of earlier paragraphs are known."""
    para = view("Supervenience is a relation . Smith says that supervenience holds .")
    found, seen = oblig.of_terms(para, TECHNICAL, [])
    assert found == [
        {
            "id": "O:p01:TERM:0",
            "kind": "TERM",
            "para": "p01",
            "span": [0, 1],
            "question": 'In which sense does the text use the term "Supervenience"?',
            "answer_type": "sense",
            "source": "term",
            "term": "supervenience",
        }
    ]
    assert seen == ["supervenience"]
    later = view("So supervenience and the premise hold .")
    assert [item["id"] for item in oblig.of_terms(later, TECHNICAL, seen)[0]] == ["O:p01:TERM:4"]
    assert oblig.of_terms(later, TECHNICAL, seen)[1] == ["supervenience", "premise"]
    assert oblig.of_terms(later, TECHNICAL, ["supervenience", "premise"])[0] == []


def test_the_lemma_of_a_word_names_its_term() -> None:
    """With rows, two forms of one lemma are one term; with no rows, a term is a form."""
    words = "The premises hold . A premise holds ."
    assert [item["id"] for item in oblig.of_terms(view(words), TECHNICAL, [])[0]] == [
        "O:p01:TERM:5"
    ]
    para = lemmatized(words, "the premise hold . a premise hold .")
    found, seen = oblig.of_terms(para, TECHNICAL, [])
    assert [(item["id"], item["term"]) for item in found] == [("O:p01:TERM:1", "premise")]
    assert seen == ["premise"]


def test_the_terms_of_a_paragraph_are_in_the_order_of_its_obligations() -> None:
    """The caller gives the obligations of the terms, and the model puts them in text order."""
    para = view("So supervenience holds .")
    terms, _ = oblig.of_terms(para, TECHNICAL, [])
    found, _ = oblig.raised(para, TRIGGERS, terms)
    assert [item["id"] for item in found] == ["O:p01:UNIT:0", "O:p01:CONN:0", "O:p01:TERM:1"]


def test_a_term_with_senses_raises_a_question_at_each_use() -> None:
    """The question names the senses, and the record has their ids."""
    senses = {"premise": ["given", "assumed", "shown"], "smith": ["one", "two"]}
    para = view("The premise holds . So the premise fails , and supervenience too .")
    found, seen = oblig.of_terms(para, TECHNICAL, [], senses)
    assert [(item["id"], item.get("senses")) for item in found] == [
        ("O:p01:TERM:1", ["given", "assumed", "shown"]),
        ("O:p01:TERM:6", ["given", "assumed", "shown"]),
        ("O:p01:TERM:10", None),
    ]
    assert found[0]["question"] == (
        'In which sense does the text use the term "premise": given, assumed or shown?'
    )
    assert seen == ["premise", "supervenience"]
    # A term that an earlier paragraph uses has a question here too, if it has senses.
    later, _ = oblig.of_terms(view("A premise and supervenience ."), TECHNICAL, seen, senses)
    assert [item["id"] for item in later] == ["O:p01:TERM:1"]
    two, _ = oblig.of_terms(view("A premise ."), TECHNICAL, [], {"premise": ["given", "shown"]})
    assert two[0]["question"] == (
        'In which sense does the text use the term "premise": given or shown?'
    )
    # A word with senses that is no technical term raises nothing.
    assert oblig.of_terms(view("Smith holds it ."), TECHNICAL, [], senses)[0] == []
