"""The model of the syntax layer gives what cases that are made by hand state.

The Lean tests of `Baroco/Syntax/Edit.lean`, `Baroco/Syntax/Wf.lean` and
`Baroco/Wire/Conllu.lean` state the same cases for the library. So the library
and the model of the oracle have one set of expectations, and the golden
cases compare the two on whole responses.
"""

import pytest

from tests import oracle
from tests import oracle_syntax as syntax

Found = tuple[str, tuple[int, int]]
"""The check and the span of a finding."""

FINITE = "Mood=Ind|Tense=Pres|VerbForm=Fin"
EMPTY_NODE = 'The id "1.1" is the id of an empty node. An annotation has no empty nodes.'
BAD_HEAD = 'The head "_" must be the id of a row of the sentence, or 0 for the root.'
BAD_ALT = 'The alternative "Alt=2:live" must have the form Alt=<head>:<relation>:<live|remote>.'
BAD_FEATS = (
    'The column FEATS "Number" must be "_" or features with "|" between them, such as '
    "Tense=Past|VerbForm=Fin, each feature once."
)


def line(columns: str, feats: str = "_", misc: str = "_") -> str:
    """Return a row of a CoNLL-U text.

    `columns` holds the id, the form, the part of speech, the head and the
    relation, with a space between each two of them. The lemma is the form.
    """
    number, form, upos, head, deprel = columns.split(" ")
    return f"{number}\t{form}\t{form}\t{upos}\t_\t{feats}\t{head}\t{deprel}\t_\t{misc}"


def text(*sentences: str) -> str:
    """Return a CoNLL-U text. A sentence is its rows as `line` reads them, with `;` between."""
    return "\n\n".join(
        "\n".join(line(columns.strip()) for columns in sentence.split(";"))
        for sentence in sentences
    )


def lexical(form: str) -> bool:
    """Say whether a form is a word for the word count."""
    return oracle.LEXICAL.search(form) is not None


def checked(words: str, annotation: str) -> tuple[list[Found], bool]:
    """Return the check and the span of each finding of an annotation, and whether it is accepted.

    `words` holds the words of the paragraph, with a space between each two of them.
    """
    sentences, faults = syntax.read_conllu(annotation)
    assert faults == []
    found, accepted = syntax.validate(words.split(), sentences, lexical)
    return [(fault.check, fault.span) for fault in found], accepted


def chain(count: int, tagged: tuple[int, ...] = (), attached: tuple[int, ...] = ()) -> str:
    """Return the annotation of `count` words `w`, where the head of a word is the word before it.

    The words with the numbers `tagged` have the tag X, and the words with the
    numbers `attached` have the relation `dep`.
    """
    return "\n".join(
        line(
            f"{number + 1} w {'X' if number in tagged else 'NOUN'} {number} "
            + ("root" if number == 0 else "dep" if number in attached else "nmod")
        )
        for number in range(count)
    )


# ---------------------------------------------------------------- CoNLL-U text


def test_reader_gives_the_rows_of_each_sentence() -> None:
    """A blank line ends a sentence, a comment is no row, and a range line is no row."""
    annotation = (
        "# text = It doesn't.\r\n"
        + line("1 It PRON 2 nsubj")
        + "\r\n2-3\tdoesn't\t_\t_\t_\t_\t_\t_\t_\t_\r\n"
        + line("2 does AUX 0 root", FINITE, "Alt=1:dep:live|SpaceAfter=No")
        + "\n"
        + line("3 n't PART 2 advmod")
        + "\n\n\n"
        + line("1 . PUNCT 0 root")
    )
    sentences, faults = syntax.read_conllu(annotation)
    assert faults == []
    assert [[row.form for row in sentence] for sentence in sentences] == [
        ["It", "does", "n't"],
        ["."],
    ]
    assert sentences[0][1].feats == {"Mood": "Ind", "Tense": "Pres", "VerbForm": "Fin"}
    assert sentences[0][1].alts == (syntax.Alt(1, "dep", live=True),)


@pytest.mark.parametrize(
    ("annotation", "expected"),
    [
        (line("1 One NOUN 0 root") + "\n" + line("1.1 two NOUN 1 dep"), [(2, EMPTY_NODE)]),
        (line("1 One NOUN _ root"), [(1, BAD_HEAD)]),
        (line("1 One NOUN 0 root", "Number"), [(1, BAD_FEATS)]),
        ("1\t\tone\tNOUN\t_\t_\t0\troot\t_\t_", [(1, "The column FORM is empty.")]),
        ("1\tOne\t\tNOUN\t_\t_\t0\troot\t_\t_", [(1, "The column LEMMA is empty.")]),
        (
            "2-3\tab\t_\t_\t_\t_\t_\t_\t_\t_\n" + line("1 a NOUN 0 root"),
            [(1, "The range 2-3 must start at the next id of the sentence, which is 1.")],
        ),
        (
            "1-1\ta\t_\t_\t_\t_\t_\t_\t_\t_\n" + line("1 a NOUN 0 root"),
            [(1, "The range 1-1 must end after its first id.")],
        ),
        (
            "1-2\tab\t_\t_\t_\t_\t_\t_\t_\t_\n" + line("1 a NOUN 0 root"),
            [(1, "The range 1-2 ends at the id 2, and the sentence has 1 row.")],
        ),
        (line("1 One NOUN 0 root", misc="Alt=2:live"), [(1, BAD_ALT)]),
        (
            line("2 One NOUN 0 root"),
            [(1, "The row has the id 2, and the next id of the sentence is 1.")],
        ),
    ],
)
def test_reader_names_the_line_of_a_fault(annotation: str, expected: list[tuple[int, str]]) -> None:
    """A fault of the form has the number of its line and a message."""
    assert syntax.read_conllu(annotation)[1] == expected


def test_reader_gives_each_line_with_a_fault() -> None:
    """The faults are in the order of the lines."""
    annotation = "1 a\n" + line("1 One NOUN x root") + "\n\n" + line("5 Two NOUN 0 root")
    assert [number for number, _ in syntax.read_conllu(annotation)[1]] == [1, 2, 4]


@pytest.mark.parametrize(
    ("annotation", "expected"),
    [
        ("a\tb\nc", "a\tb\nc\n"),
        ("a\r\nb\r\n", "a\nb\n"),
        ("# a comment\na\n\nb\n\n \n\n", "# a comment\na\n\nb\n"),
        ("\na\n\n\nb", "\na\n\n\nb\n"),
        ("", ""),
        ("\n \n", ""),
    ],
)
def test_text_for_a_file_has_line_feeds_and_no_blank_line_at_its_end(
    annotation: str, expected: str
) -> None:
    """Each line ends with a line feed, and the blank lines at the end are not in the file."""
    assert syntax.conllu_file(annotation) == expected


# ---------------------------------------------------------------- the edit report

EDITS: list[tuple[str, str, list[tuple[str, int, str, str]]]] = [
    ("It does n't follow .", "It does n't follow .", []),
    ("", "", []),
    ("It does not follow .", "It do not follow .", [("changed", 1, "does", "do")]),
    ("It does not follow .", "does not follow .", [("missing", 0, "It", "")]),
    ("It does not follow .", "It does follow .", [("missing", 2, "not", "")]),
    ("It does not follow .", "It does not follow", [("missing", 4, ".", "")]),
    ("It does not follow .", "So It does not follow .", [("extra", 0, "", "So")]),
    ("It does not follow .", "It does really not follow .", [("extra", 2, "", "really")]),
    ("It does not follow .", "It does not follow . .", [("extra", 5, "", ".")]),
    ("a b", "", [("missing", 0, "a", ""), ("missing", 1, "b", "")]),
    ("", "a b", [("extra", 0, "", "a"), ("extra", 0, "", "b")]),
    (
        "a b c d e f",
        "a x c d f g",
        [("changed", 1, "b", "x"), ("missing", 4, "e", ""), ("extra", 6, "", "g")],
    ),
    (
        "It does n't follow .",
        "It doesn't follow .",
        [("missing", 1, "does", ""), ("changed", 2, "n't", "doesn't")],
    ),
    ("a b", "b a", [("missing", 0, "a", ""), ("extra", 2, "", "a")]),
    ("the the cat", "the cat", [("missing", 1, "the", "")]),
    ("it", "It", [("changed", 0, "it", "It")]),
]


@pytest.mark.parametrize(("source", "got", "expected"), EDITS)
def test_edit_report(source: str, got: str, expected: list[tuple[str, int, str, str]]) -> None:
    """The edit report is a shortest list of edits, in the order of the words."""
    found = syntax.edits(source.split(), got.split())
    assert [(edit.kind, edit.word, edit.form, edit.got) for edit in found] == expected


def test_edit_report_has_the_first_difference_past_the_limit() -> None:
    """A table that is larger than the limit is not made."""
    source, got = ["a"] * 30 + ["b", "c"], ["a"] * 30 + ["x", "y"]
    assert syntax.edits(source, got, limit=3) == [syntax.Edit("changed", 30, "b", "x")]
    assert syntax.edits(source, got, limit=4) == [
        syntax.Edit("changed", 30, "b", "x"),
        syntax.Edit("changed", 31, "c", "y"),
    ]


# ---------------------------------------------------------------- the validation

GOOD = (
    text("1 It PRON 2 nsubj; 2 follows NOUN 0 root; 3 . PUNCT 2 punct")
    + "\n\n"
    + text("1 So ADV 2 advmod; 2 what PRON 0 root; 3 ? PUNCT 2 punct")
)

ERRORS: list[tuple[str, str, list[Found]]] = [
    ("It follows . So what ?", GOOD, []),
    (
        "It follows .",
        text("1 It PRON 2 nsubj; 2 follow NOUN 0 root; 3 . PUNCT 2 punct"),
        [("SYN-ECHO", (1, 2))],
    ),
    ("It follows .", text("1 It PRON 2 nsubj; 2 follows NOUN 0 root"), [("SYN-COVER", (2, 3))]),
    (
        "It follows",
        text("1 It PRON 2 nsubj; 2 follows NOUN 0 root; 3 . PUNCT 2 punct"),
        [("SYN-COVER", (1, 2))],
    ),
    (
        "It follows .",
        text("1 It PRON 2 nsubj; 2 follows NOUN 1 dep; 3 . PUNCT 2 punct"),
        [("SYN-ROOT", (0, 3)), ("SYN-CYCLE", (0, 1))],
    ),
    (
        "It follows .",
        text("1 It PRON 0 root; 2 follows NOUN 0 root; 3 . PUNCT 0 root"),
        [("SYN-ROOT", (1, 2)), ("SYN-ROOT", (2, 3))],
    ),
    (
        "It follows .",
        text("1 It PRON 2 nsubj; 2 follows NOUN 0 ccomp; 3 . PUNCT 2 punct"),
        [("SYN-ROOT", (1, 2))],
    ),
    (
        "It follows .",
        text("1 It PRON 2 root; 2 follows NOUN 0 root; 3 . PUNCT 2 punct"),
        [("SYN-ROOT", (0, 1))],
    ),
    (
        "It follows .",
        text("1 It PRON 2 nsubj; 2 follows NOUN 3 root; 3 . PUNCT 2 punct"),
        [("SYN-ROOT", (0, 3)), ("SYN-ROOT", (1, 2)), ("SYN-CYCLE", (1, 2))],
    ),
    (
        "It follows .",
        text("1 It PRON 2 nsubj; 2 follows NOUN 0 predicate; 3 . PUNCT 2 punct"),
        [("SYN-LABEL", (1, 2))],
    ),
    (
        "It follows .",
        text("1 It PRON 7 nsubj; 2 follows NOUN 0 root; 3 . PUNCT 2 punct"),
        [("SYN-CYCLE", (0, 1))],
    ),
    (
        "It follows . So what ?",
        text("1 It PRON 2 nsubj; 2 follows NOUN 0 root; 3 . PUNCT 2 punct")
        + "\n\n"
        + text("1 So ADV 4 advmod; 2 what PRON 0 root; 3 ? PUNCT 2 punct"),
        [("SYN-CYCLE", (3, 4))],
    ),
    (
        "a b c d e f",
        text("1 a X 2 dep; 2 b X 1 dep; 3 c X 0 root; 4 d X 5 dep; 5 e X 6 dep; 6 f X 4 dep"),
        [("SYN-CYCLE", (0, 1)), ("SYN-CYCLE", (3, 4))],
    ),
    (
        "It follows .",
        text("1 It NN 2 nsubj; 2 follows NOUN 0 predicate; 3 . PUNCT 2 punct"),
        [("SYN-LABEL", (0, 1)), ("SYN-LABEL", (1, 2))],
    ),
    (
        "It follows .",
        "\n".join(
            [
                line("1 It PRON 2 nsubj", misc="Alt=0:obj:live"),
                line("2 follows NOUN 0 root", misc="Alt=1:root:remote"),
                line("3 . PUNCT 2 punct"),
            ]
        ),
        [("SYN-ROOT", (0, 1)), ("SYN-ROOT", (1, 2))],
    ),
    (
        "It follows .",
        "\n".join(
            [
                line("1 It PRON 2 nsubj", misc="Alt=2:root:live"),
                line("2 follows NOUN 0 root", misc="Alt=0:obj:live"),
                line("3 . PUNCT 2 punct"),
            ]
        ),
        [("SYN-ROOT", (0, 1)), ("SYN-ROOT", (1, 2))],
    ),
    (
        "It follows now .",
        "\n".join(
            [
                line("1 It PRON 2 nsubj"),
                line("2 follows NOUN 0 root", misc="Alt=0:root:remote"),
                line("3 now ADV 2 advmod", misc="Alt=1:advmod:live"),
                line("4 . PUNCT 2 punct"),
            ]
        ),
        [],
    ),
    (
        "We know it works .",
        "\n".join(
            [
                line("1 We PRON 2 nsubj"),
                line("2 know NOUN 0 root"),
                line("3 it PRON 4 nsubj"),
                line("4 works NOUN 2 ccomp", misc="Alt=3:dep:live"),
                line("5 . PUNCT 2 punct"),
            ]
        ),
        [("SYN-CYCLE", (3, 4))],
    ),
    (
        "a b c d",
        "\n".join(
            [
                line("1 a X 0 root"),
                line("2 b X 1 dep", misc="Alt=4:dep:live|Alt=9:dep:live|Alt=2:dep:remote"),
                line("3 c X 2 dep"),
                line("4 d X 3 dep"),
            ]
        ),
        [("SYN-CYCLE", (1, 2)), ("SYN-CYCLE", (1, 2)), ("SYN-CYCLE", (1, 2))],
    ),
]


@pytest.mark.parametrize(("words", "annotation", "expected"), ERRORS)
def test_validation_gives_the_errors_at_their_words(
    words: str, annotation: str, expected: list[Found]
) -> None:
    """An annotation with an error is not accepted, and each error is at its words."""
    assert checked(words, annotation) == (expected, expected == [])


REMARKS: list[tuple[str, str, list[str]]] = [
    ("It follows .", "1 It PRON 2 nsubj; 2 follows VERB 0 root; 3 . PUNCT 2 punct", ["SYN-FEAT"]),
    ("It follows .", "1 It PRON 2 nsubj; 2 follows AUX 0 root; 3 . PUNCT 2 punct", ["SYN-FEAT"]),
    ("It follows .", "1 It PRON 2 nmod; 2 follows NOUN 3 nmod; 3 . PUNCT 0 root", ["SYN-PUNCT"]),
    ("What ? !", "1 What PRON 0 root; 2 ? PUNCT 1 punct; 3 ! PUNCT 2 punct", []),
    ("a b", "1 a NOUN 0 root; 2 b NOUN 1 dep:alt", ["SYN-LABEL", "SYN-ESCAPE"]),
    (
        "a b c d",
        "1 a NOUN 0 root; 2 b NOUN 4 nmod; 3 c NOUN 1 nmod; 4 d NOUN 1 nmod",
        ["SYN-NONPROJ"],
    ),
    ("a b c", "1 a NOUN 2 nmod; 2 b NOUN 0 root; 3 c NOUN 1 nmod", ["SYN-NONPROJ"]),
    ("a b c d", "1 a NOUN 0 root; 2 b NOUN 1 nmod; 3 c NOUN 4 nmod; 4 d NOUN 1 nmod", []),
    ("a b c d", "1 a NOUN 0 root; 2 b NOUN 3 nmod; 3 c NOUN 1 nmod; 4 d NOUN 3 nmod", []),
    (
        "a b c .",
        "1 a VERB 0 root; 2 b X 4 obl:tmod; 3 c NOUN 1 obj; 4 . PUNCT 1 punct",
        ["SYN-LABEL", "SYN-FEAT", "SYN-PUNCT", "SYN-ESCAPE", "SYN-NONPROJ"],
    ),
]


@pytest.mark.parametrize(("words", "sentence", "expected"), REMARKS)
def test_accepted_annotation_has_its_warnings_and_notes(
    words: str, sentence: str, expected: list[str]
) -> None:
    """An annotation with no error is accepted, and its findings are in the order of the checks."""
    found, accepted = checked(words, text(sentence))
    assert ([check for check, _ in found], accepted) == (expected, True)


@pytest.mark.parametrize(
    ("feats", "expected"),
    [
        (FINITE, 0),
        ("VerbForm=Fin", 1),
        ("VerbForm=Inf", 0),
        ("Tense=Pres|VerbForm=Part", 0),
        ("Mood=Imp|VerbForm=Fin", 0),
    ],
)
def test_finite_verb_has_a_tense(feats: str, expected: int) -> None:
    """A finite verb has the feature Tense, but not in the imperative mood."""
    annotation = "\n".join(
        [line("1 It PRON 2 nsubj"), line("2 follows VERB 0 root", feats), line("3 . PUNCT 2 punct")]
    )
    assert len(checked("It follows .", annotation)[0]) == expected


@pytest.mark.parametrize(
    ("count", "tagged", "attached", "expected"),
    [
        (50, (7,), (), 0),
        (50, (7,), (9,), 1),
        (49, (3,), (), 1),
        (100, (1, 2), (), 0),
        (50, (7,), (7,), 0),
    ],
)
def test_escape_labels_have_a_limit(
    count: int, tagged: tuple[int, ...], attached: tuple[int, ...], expected: int
) -> None:
    """More than 2 words in 100 with the tag X or the relation dep give one warning."""
    found, accepted = checked(" ".join(["w"] * count), chain(count, tagged, attached))
    assert accepted
    assert [check for check, _ in found].count("SYN-ESCAPE") == expected


@pytest.mark.parametrize(("count", "expected"), [(60, []), (61, [("SYN-LONG", (3, 65))])])
def test_long_sentence_gives_a_note(count: int, expected: list[Found]) -> None:
    """A sentence of more than 60 words gives a note. A punctuation mark is no word here."""
    first = [
        line("1 It PRON 2 nsubj"),
        line("2 follows VERB 0 root", FINITE),
        line("3 . PUNCT 2 punct"),
    ]
    second = [*chain(count).split("\n"), line(f"{count + 1} . PUNCT 1 punct")]
    words = "It follows . " + " ".join(["w"] * count) + " ."
    assert checked(words, "\n".join(first) + "\n\n" + "\n".join(second)) == (expected, True)


# ---------------------------------------------------------------- the views


def words(*sentences: str) -> list[syntax.Word]:
    """Return the words of an annotation with no error. A sentence is its rows, with `;` between."""
    read, faults = syntax.read_conllu("\n\n".join(text(sentence) for sentence in sentences))
    assert faults == []
    return syntax.typed(read)


def named(found: list[syntax.Word], form: str) -> syntax.Word:
    """Return the first word with a form."""
    return next(word for word in found if word.form == form)


MAN = words(
    "1 The DET 2 det; 2 man NOUN 5 nsubj; 3 who PRON 4 nsubj; 4 came VERB 2 acl:relcl; "
    "5 left VERB 0 root; 6 and CCONJ 7 cc; 7 saw VERB 5 conj; 8 the DET 10 det; "
    "9 first ADJ 10 amod; 10 cause NOUN 7 obj; 11 of ADP 13 case; 12 those DET 13 det; "
    "13 events NOUN 10 nmod; 14 in ADP 15 case; 15 May PROPN 13 nmod; 16 . PUNCT 5 punct"
)
COPULAR = words(
    "1 Cats NOUN 5 nsubj; 2 and CCONJ 3 cc; 3 dogs NOUN 1 conj; 4 are AUX 5 cop; "
    "5 mammals NOUN 0 root; 6 . PUNCT 5 punct",
    "1 To PART 2 mark; 2 err VERB 4 csubj; 3 is AUX 4 cop; 4 human ADJ 0 root; 5 ! PUNCT 4 punct",
)
CONTROL = words(
    "1 This PRON 2 nsubj; 2 lets VERB 0 root; 3 the DET 4 det; 4 concept NOUN 2 obj; "
    "5 do VERB 2 xcomp; 6 work NOUN 5 obj; 7 . PUNCT 2 punct",
    "1 She PRON 2 nsubj; 2 seems VERB 0 root; 3 happy ADJ 2 xcomp; 4 and CCONJ 5 cc; "
    "5 wants VERB 2 conj; 6 to PART 7 mark; 7 go VERB 5 xcomp; 8 . PUNCT 2 punct",
)
OUTER = words(
    "1 The DET 2 det; 2 problem NOUN 6 nsubj:outer; 3 is AUX 6 cop; 4 that SCONJ 6 mark; "
    "5 he PRON 6 nsubj; 6 left VERB 0 root; 7 . PUNCT 6 punct"
)


def test_views_give_the_heads_of_the_clauses() -> None:
    """A clause on a noun is a clause, and a conjunct of a noun is none."""
    heads = [
        [word.form for word in found if syntax.is_clause_head(found, word)]
        for found in (MAN, COPULAR, CONTROL)
    ]
    assert heads == [
        ["came", "left", "saw"],
        ["mammals", "err", "human"],
        ["lets", "do", "seems", "wants", "go"],
    ]


@pytest.mark.parametrize(
    ("found", "clause", "expected"),
    [
        (MAN, "left", "man"),
        (MAN, "came", "who"),
        (MAN, "saw", "man"),
        (COPULAR, "mammals", "Cats"),
        (COPULAR, "human", "err"),
        (CONTROL, "do", "concept"),
        (CONTROL, "go", "She"),
        (OUTER, "left", "he"),
        (CONTROL, "happy", "She"),
    ],
)
def test_views_give_the_subject_of_a_clause(
    found: list[syntax.Word], clause: str, expected: str
) -> None:
    """A conjunct and an open complement share the subject of another clause."""
    subject = syntax.subject_of(found, named(found, clause))
    assert subject is not None
    assert subject.form == expected


def test_views_give_the_words_of_a_noun_phrase() -> None:
    """A nominal modifier is in the phrase with its own words; a clause on the noun is not."""
    phrases = {
        head: [word.form for word in syntax.noun_phrase(MAN, named(MAN, head))]
        for head in ("cause", "events", "man", "May")
    }
    assert phrases == {
        "cause": ["the", "first", "cause", "of", "those", "events", "in", "May"],
        "events": ["those", "events", "in", "May"],
        "man": ["The", "man"],
        "May": ["May"],
    }
    assert syntax.span_of(syntax.noun_phrase(MAN, named(MAN, "cause"))) == (7, 15)
    assert [word.form for word in syntax.subtree(MAN, named(MAN, "man").word)] == [
        "The",
        "man",
        "who",
        "came",
    ]
    assert [word.form for word in syntax.children(MAN, named(MAN, "left").word)] == [
        "man",
        "saw",
        ".",
    ]
