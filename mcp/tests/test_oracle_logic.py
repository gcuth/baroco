"""The model of the language of the forms gives what cases that are made by hand state.

The Lean tests of `Baroco/Logic/Parse.lean`, `Baroco/Logic/Form.lean` and
`Baroco/Logic/Say.lean` state the same cases for the library. So the library
and the model of the oracle have one set of expectations, and the golden
cases compare the two on whole responses.
"""

import pytest

from tests import oracle_logic as logic

SIGNATURE: logic.Json = {
    "preds": {
        "Event": {"arity": 1, "say": "{0} is an event"},
        "Causes": {"arity": 2, "say": "{0} caused {1}"},
        "Before": {"arity": 2, "say": "{0} existed before {1}"},
        "Rain": {"arity": 0, "say": "it rains"},
        "Wet": {"arity": 0, "say": "the street is wet"},
    },
    "consts": {"socrates": {"say": "Socrates"}, "plato": {"say": "Plato"}},
    "modals": {
        "K": {"frame": "S5", "box": "it is known that {0}", "dia": "it can be that {0}"},
        "B": {"frame": "KD45", "box": "it is held that {0}", "dia": "it is open that {0}"},
    },
}
"""The signature of the tests: the predicates of the worked example of the specification, two
predicates with no argument, two constants and two modalities."""

FALSE: logic.Form = ("fls",)
TRUE: logic.Form = ("not", FALSE)
NO_TERM = 'The name "{}" is no variable of a quantifier around it and no constant of the signature.'
MORE = "The form ends before this place, and the text has more characters."


def var(index: int) -> logic.Form:
    """Return the variable of the quantifier with the number `index`, from the innermost one."""
    return ("var", index)


def const(name: str) -> logic.Form:
    """Return the constant with a symbol."""
    return ("const", name)


def atom(name: str, *terms: logic.Form) -> logic.Form:
    """Return the atom of a predicate with its terms."""
    return ("atom", name, list(terms))


def differ(left: logic.Form, right: logic.Form) -> logic.Form:
    """Return the form that says that two terms are two things."""
    return ("not", ("eq", left, right))


RAIN = atom("Rain")
WET = atom("Wet")
EVENT = atom("Event", var(0))


def fault_of(text: str) -> tuple[int, str]:
    """Return the place and the message of the fault of a text that is no form."""
    with pytest.raises(logic.FormFault) as raised:
        logic.parse(SIGNATURE, text)
    return raised.value.place, raised.value.message


def test_lexer_gives_the_tokens_with_their_places() -> None:
    """A name is a letter and then letters, digits and `_`. A word of the language is no name."""
    assert [token[:2] for token in logic.lex("all x1. Event(x_1)")] == [
        ("word", "all"),
        ("name", "x1"),
        ("mark", "."),
        ("name", "Event"),
        ("mark", "("),
        ("name", "x_1"),
        ("mark", ")"),
    ]
    assert logic.lex("a<->b -> c != d") == [
        ("name", "a", 0),
        ("mark", "<->", 1),
        ("name", "b", 4),
        ("mark", "->", 6),
        ("name", "c", 9),
        ("mark", "!=", 11),
        ("name", "d", 14),
    ]
    marks = [token[1] for token in logic.lex(" ~(p|q)&r,\ts=t[K] ")]
    assert marks == ["~", "(", "p", "|", "q", ")", "&", "r", ",", "s", "=", "t", "[", "K", "]"]
    assert logic.lex("") == [] == logic.lex("  \n ")
    assert logic.lex("p & exists") == [("name", "p", 0), ("mark", "&", 2), ("name", "exists", 4)]


@pytest.mark.parametrize(
    ("text", "place", "character"),
    [("Event(x) # y", 9, "#"), ("p - q", 2, "-"), ("1x", 0, "1"), ("é", 0, "é")],
)
def test_lexer_names_a_character_that_is_no_part_of_a_form(
    text: str, place: int, character: str
) -> None:
    """A text with such a character has the fault of the first one."""
    with pytest.raises(logic.FormFault) as raised:
        logic.lex(text)
    assert raised.value == logic.FormFault(
        place, f'The character "{character}" is no part of a form.'
    )


def test_name_is_a_letter_and_then_letters_digits_and_underscores() -> None:
    """A symbol of a signature is a name, and a word of the language is none."""
    assert all(logic.is_name(text) for text in ("Causes", "x_1", "a"))
    assert not any(logic.is_name(text) for text in ("", "1x", "_x", "a-b", "é", "a\n"))
    assert not any(logic.is_name(word) for word in logic.KEYWORDS)


@pytest.mark.parametrize(
    ("template", "places"),
    [
        ("{0} caused {1}", [0, 1]),
        ("{1} is after {0}, and {0} is first", [1, 0, 0]),
        ("it rains", []),
        ("{12} and {} and {x} and {3", [12]),
        ("{{2}} and {0}{1}", [2, 0, 1]),
        ("{00} and {01} and {10} and {0}", [10, 0]),
    ],
)
def test_template_has_the_places_of_its_arguments(template: str, places: list[int]) -> None:
    """A place is `{`, a number with no zero before its first digit, and `}`."""
    assert logic.places_of(template) == places


@pytest.mark.parametrize(
    ("text", "form"),
    [
        # The forms of the worked example of the specification.
        (
            "all e. Event(e) -> ex c. Causes(c, e)",
            ("all", ("imp", EVENT, ("ex", atom("Causes", var(0), var(1))))),
        ),
        (
            "ex c. all e. Event(e) -> Causes(c, e)",
            ("ex", ("all", ("imp", EVENT, atom("Causes", var(1), var(0))))),
        ),
        (
            "all c. (all e. Event(e) -> Causes(c, e)) -> all y. y != c -> Before(c, y)",
            (
                "all",
                (
                    "imp",
                    ("all", ("imp", EVENT, atom("Causes", var(1), var(0)))),
                    ("all", ("imp", differ(var(0), var(1)), atom("Before", var(1), var(0)))),
                ),
            ),
        ),
        (
            "ex x. all y. y != x -> Before(x, y)",
            ("ex", ("all", ("imp", differ(var(0), var(1)), atom("Before", var(1), var(0))))),
        ),
        # `&` binds more than `|`, `|` more than `->`, and `->` more than `<->`.
        ("Rain & Wet | Rain", ("or", ("and", RAIN, WET), RAIN)),
        ("Rain | Wet & Rain", ("or", RAIN, ("and", WET, RAIN))),
        ("Rain | Wet -> Rain & Wet", ("imp", ("or", RAIN, WET), ("and", RAIN, WET))),
        ("Rain -> Wet <-> Wet | Rain", ("iff", ("imp", RAIN, WET), ("or", WET, RAIN))),
        # `&` and `|` join to the left, and `->` to the right.
        ("Rain & Wet & Rain", ("and", ("and", RAIN, WET), RAIN)),
        ("Rain | Wet | Rain", ("or", ("or", RAIN, WET), RAIN)),
        ("Rain -> Wet -> Rain", ("imp", RAIN, ("imp", WET, RAIN))),
        # `~` binds most, and brackets group.
        ("~Rain & Wet", ("and", ("not", RAIN), WET)),
        ("~~(Rain & Wet)", ("not", ("not", ("and", RAIN, WET)))),
        ("(Rain -> Wet) -> Rain", ("imp", ("imp", RAIN, WET), RAIN)),
        ("true -> false", ("imp", TRUE, FALSE)),
        # The body of a quantifier goes as far to the right as it can.
        ("Rain & all x. Event(x) -> Wet", ("and", RAIN, ("all", ("imp", EVENT, WET)))),
        ("(all x. Event(x)) -> Wet", ("imp", ("all", EVENT), WET)),
        ("~ex x. Event(x) & Rain", ("not", ("ex", ("and", EVENT, RAIN)))),
        # A quantifier can bind some variables: the first one has the outermost quantifier.
        ("all x, y. Causes(x, y)", ("all", ("all", atom("Causes", var(1), var(0))))),
        ("all x. all y. Causes(x, y)", ("all", ("all", atom("Causes", var(1), var(0))))),
        (
            "ex x, y, z. Causes(x, z) & Before(y, x)",
            (
                "ex",
                (
                    "ex",
                    (
                        "ex",
                        ("and", atom("Causes", var(2), var(0)), atom("Before", var(1), var(2))),
                    ),
                ),
            ),
        ),
        # A variable of an inner quantifier hides the variable with the same name around it.
        (
            "all x. Event(x) & ex x. Causes(x, x)",
            ("all", ("and", EVENT, ("ex", atom("Causes", var(0), var(0))))),
        ),
        # A name that no quantifier binds is a constant of the signature.
        (
            "Event(socrates) & socrates != plato",
            ("and", atom("Event", const("socrates")), differ(const("socrates"), const("plato"))),
        ),
        (
            "all x. x = plato -> Causes(x, socrates)",
            (
                "all",
                (
                    "imp",
                    ("eq", var(0), const("plato")),
                    atom("Causes", var(0), const("socrates")),
                ),
            ),
        ),
        # A variable hides a constant with the same name.
        ("all plato. Event(plato)", ("all", EVENT)),
        # The parser reads the modal operators. A name is the name of a modality of the
        # signature, and an operator with no name has the first modality.
        ("box Rain -> dia Wet", ("imp", ("box", "K", RAIN), ("dia", "K", WET))),
        ("box[K] ~dia[B] Rain", ("box", "K", ("not", ("dia", "B", RAIN)))),
    ],
)
def test_parser_gives_the_form_of_a_text(text: str, form: logic.Form) -> None:
    """A text of the language has the form that the grammar of the specification gives it."""
    assert logic.parse(SIGNATURE, text) == form


def test_name_of_a_variable_does_not_change_the_form() -> None:
    """Two texts that differ only in the names of their bound variables have one form."""
    first = logic.parse(SIGNATURE, "all a. ex b. Causes(b, a)")
    assert first == logic.parse(SIGNATURE, "all e. ex c. Causes(c, e)")


@pytest.mark.parametrize(
    ("text", "place", "message"),
    [
        # A name of a term is a variable of a quantifier around it, or a constant.
        ("all e. Causes(c, e)", 14, NO_TERM.format("c")),
        ("(all x. Event(x)) & Event(x)", 26, NO_TERM.format("x")),
        ("x = socrates", 0, NO_TERM.format("x")),
        # A predicate has the number of arguments of the signature.
        (
            "Causes(socrates)",
            0,
            'The predicate "Causes" has 2 arguments in the signature, and 1 here.',
        ),
        (
            "all x. Event(x, x)",
            7,
            'The predicate "Event" has 1 argument in the signature, and 2 here.',
        ),
        ("Rain(plato)", 0, 'The predicate "Rain" has 0 arguments in the signature, and 1 here.'),
        ("Event & Rain", 0, 'The predicate "Event" has 1 argument in the signature, and 0 here.'),
        ("Snow -> Wet", 0, 'The signature has no predicate "Snow".'),
        ("all x. socrates(x)", 7, 'The signature has no predicate "socrates".'),
        # A part of the grammar is absent.
        ("", 0, "The form ends where a form must come."),
        ("Rain ->", 7, "The form ends where a form must come."),
        ("Rain & | Wet", 7, 'The form has "|" where a form must come.'),
        ("(Rain & Wet", 11, "The form ends where a closing bracket must come."),
        ("all . Rain", 4, 'The form has "." where the name of a variable must come.'),
        ("all x Rain", 6, 'The form has "Rain" where a comma or a full stop must come.'),
        ("all x, . Rain", 7, 'The form has "." where the name of a variable must come.'),
        (
            "Causes(socrates plato)",
            16,
            'The form has "plato" where a comma or a closing bracket must come.',
        ),
        ("Causes(socrates,", 16, "The form ends where the name of a term must come."),
        ("Event()", 6, 'The form has ")" where the name of a term must come.'),
        ("socrates = ", 11, "The form ends where the name of a term must come."),
        ("all x. x != (x)", 12, 'The form has "(" where the name of a term must come.'),
        ("all all. Rain", 4, 'The form has "all" where the name of a variable must come.'),
        ("box[ Rain", 9, "The form ends where a closing square bracket must come."),
        ("box[] Rain", 4, 'The form has "]" where the name of a modality must come.'),
        ("Rain & dia[O] Rain", 11, 'The signature has no modality "O".'),
        # A quantifier binds a variable one time.
        ("Rain & all x, y, x. Causes(x, y)", 7, "The quantifier binds one variable two times."),
        # The text has more characters after the form. The operator `<->` joins two forms only.
        ("Rain Wet", 5, MORE),
        ("Rain) & Wet", 4, MORE),
        ("Rain <-> Wet <-> Rain", 13, MORE),
        # A character that is no part of a form comes before each other fault.
        ("Snow(x) # y", 8, 'The character "#" is no part of a form.'),
    ],
)
def test_parser_names_the_place_of_a_fault(text: str, place: int, message: str) -> None:
    """A text that is no form has the fault of its first wrong character or token."""
    assert fault_of(text) == (place, message)


@pytest.mark.parametrize(
    ("text", "symbols"),
    [
        ("all e. Event(e) -> ex c. Causes(c, e)", ["Event", "Causes"]),
        ("all x. Before(socrates, x)", ["Before", "socrates"]),
        (
            "all x, y. socrates = x & (Event(socrates) | Before(x, y))",
            ["socrates", "Event", "Before"],
        ),
        ("~box Rain <-> dia (false -> ex x. Wet)", ["Rain", "Wet"]),
        ("false", []),
        ("true", []),
        ("plato != socrates & socrates = plato", ["plato", "socrates"]),
    ],
)
def test_form_has_its_symbols_in_the_order_of_the_text(text: str, symbols: list[str]) -> None:
    """The symbols are the predicates and the constants, each one time. A variable is none."""
    assert logic.symbols_of(logic.parse(SIGNATURE, text)) == symbols


# ---------------------------------------------------------------- forms with numbers


def numbered(text: str) -> logic.Form:
    """Return the form of a text with the numbers of its symbols in the signature of the tests."""
    return logic.indexed(SIGNATURE, logic.parse(SIGNATURE, text))


def letter(number: int) -> logic.Form:
    """Return the predicate with a number and with no argument."""
    return ("atom", number, ())


def no(form: logic.Form) -> logic.Form:
    """Return the denial of a form."""
    return ("not", form)


EACH_HAS_A_CAUSE = numbered("all e. Event(e) -> ex c. Causes(c, e)")
ONE_CAUSED_EACH = numbered("ex c. all e. Event(e) -> Causes(c, e)")
CAUSE_IS_FIRST = numbered(
    "all c. (all e. Event(e) -> Causes(c, e)) -> all y. y != c -> Before(c, y)"
)
ONE_IS_FIRST = numbered("ex x. all y. y != x -> Before(x, y)")
SECOND = [ONE_CAUSED_EACH, CAUSE_IS_FIRST]
"""The premises of the second step of the worked example."""

CLASH = [numbered("all x. Event(x)"), numbered("ex x. ~Event(x)")]
"""Each thing is an event, and one thing is no event."""

SLOW = [
    ("or", letter(0), letter(1)),
    (
        "imp",
        letter(0),
        (
            "and",
            ("and", ("or", letter(2), letter(3)), ("or", letter(2), no(letter(3)))),
            ("and", ("or", no(letter(2)), letter(3)), ("or", no(letter(2)), no(letter(3)))),
        ),
    ),
]
"""Premises for which the search for a model needs more values than the search for a
countermodel of the step with the conclusion `letter(0)`."""

PROVED: logic.Json = {
    "elaborated": True,
    "axioms": ["propext", "Classical.choice", "Quot.sound"],
    "stopped": False,
}
FAILED: logic.Json = {"elaborated": False, "axioms": ["sorryAx"], "stopped": False}
TIMED_OUT: logic.Json = {"elaborated": False, "axioms": [], "stopped": True}


def run_of(premises: list[logic.Form], conclusion: logic.Form, run: logic.Json) -> logic.Json:
    """Return the runs of a server that has one run: that of the proof file of a step."""
    return {logic.proof_id(logic.proof_file(premises, conclusion)): run}


def test_symbols_of_a_form_have_their_numbers_in_the_signature() -> None:
    """A predicate and a constant have the numbers of their declarations, from 0."""
    assert EACH_HAS_A_CAUSE == (
        "all",
        ("imp", ("atom", 0, (("var", 0),)), ("ex", ("atom", 1, (("var", 0), ("var", 1))))),
    )
    assert numbered("Before(plato, socrates) & plato != socrates") == (
        "and",
        ("atom", 2, (("const", 1), ("const", 0))),
        ("not", ("eq", ("const", 1), ("const", 0))),
    )
    assert numbered("box ~dia Wet <-> true") == (
        "iff",
        ("box", 0, ("not", ("dia", 0, letter(4)))),
        ("not", logic.FALSE),
    )
    assert numbered("dia[B] box[K] Rain") == ("dia", 1, ("box", 0, letter(3)))
    assert logic.is_modal(numbered("all x. Event(x) -> ~dia Rain"))
    assert not logic.is_modal(EACH_HAS_A_CAUSE)


@pytest.mark.parametrize(
    ("premises", "conclusion"),
    [
        ([("imp", letter(0), letter(1)), letter(0)], letter(1)),
        ([("imp", letter(0), letter(1)), no(letter(1))], no(letter(0))),
        ([("iff", letter(0), letter(1)), letter(1)], letter(0)),
        ([], ("or", letter(0), no(letter(0)))),
        ([], no(logic.FALSE)),
        ([letter(0), no(letter(0))], letter(7)),
        ([logic.FALSE], ONE_IS_FIRST),
        # A form with a quantifier at its top is a letter.
        ([("imp", EACH_HAS_A_CAUSE, letter(1)), EACH_HAS_A_CAUSE], letter(1)),
        ([ONE_CAUSED_EACH], ONE_CAUSED_EACH),
        ([numbered("socrates = plato")], numbered("socrates = plato | Rain")),
        ([letter(number) for number in range(16)], letter(3)),
    ],
)
def test_truth_table_shows_a_step(premises: list[logic.Form], conclusion: logic.Form) -> None:
    """No row of the truth table has true premises and a false conclusion."""
    assert logic.prop_valid(premises, conclusion)


@pytest.mark.parametrize(
    ("premises", "conclusion"),
    [
        ([("imp", letter(0), letter(1)), letter(1)], letter(0)),
        ([], letter(0)),
        ([letter(0)], ("and", letter(0), letter(1))),
        ([("or", letter(0), letter(1))], letter(0)),
        # The truth table does not read a form with a quantifier, or an equation.
        ([EACH_HAS_A_CAUSE], ONE_CAUSED_EACH),
        ([numbered("all x. Event(x)")], numbered("Event(socrates)")),
        ([numbered("socrates = plato")], numbered("plato = socrates")),
        # A table has 16 letters at most.
        ([letter(number) for number in range(17)], letter(3)),
    ],
)
def test_truth_table_does_not_show_a_step(
    premises: list[logic.Form], conclusion: logic.Form
) -> None:
    """A row has true premises and a false conclusion, or the table has too many letters."""
    assert not logic.prop_valid(premises, conclusion)


MODELS: list[tuple[list[logic.Form], logic.Model]] = [
    # The premise of the first step of the worked example, and those of the second step.
    ([EACH_HAS_A_CAUSE], {"n": 0, "pred": [[1, [[0, 0]]], [0, [[0]]]], "const": []}),
    (SECOND, {"n": 0, "pred": [[1, [[0, 0]]], [0, [[0]]]], "const": []}),
    # The first step is not valid: its smallest countermodel has two things.
    (
        [EACH_HAS_A_CAUSE, no(ONE_CAUSED_EACH)],
        {"n": 1, "pred": [[1, [[1, 1], [0, 0]]], [0, [[1], [0]]]], "const": []},
    ),
    # Three things that are not the same.
    ([numbered("ex x, y, z. z != y & z != x & y != x")], {"n": 2, "pred": [], "const": []}),
    # The things of two constants.
    (
        [
            numbered("socrates != plato"),
            numbered("Event(plato)"),
            numbered("~Event(socrates)"),
        ],
        {"n": 1, "pred": [[0, [[0]]]], "const": [1, 0]},
    ),
    (
        [
            numbered("Event(socrates) <-> ~Causes(socrates, plato)"),
            numbered("Causes(plato, socrates) | all x. Event(x)"),
        ],
        {"n": 0, "pred": [[0, [[0]]]], "const": [0, 0]},
    ),
    # Each thing has a thing, and no thing has itself.
    (
        [numbered("all x. ex y. Causes(x, y)"), numbered("all x. ~Causes(x, x)")],
        {"n": 1, "pred": [[1, [[1, 0], [0, 1]]]], "const": []},
    ),
    (
        [("imp", letter(0), letter(1)), letter(1), no(letter(0))],
        {"n": 0, "pred": [[1, [[]]]], "const": []},
    ),
    ([], {"n": 0, "pred": [], "const": []}),
]
"""Some forms, each with the model that the search of the library gives for them."""


@pytest.mark.parametrize(("forms", "model"), MODELS)
def test_search_gives_the_model_of_the_library(forms: list[logic.Form], model: logic.Json) -> None:
    """The search gives the model that the search of the library gives for the same forms."""
    assert logic.satisfy(forms) == ("found", model)
    assert all(logic.eval_fin(model, (), form) for form in forms)


def test_search_says_that_no_model_exists_or_that_it_used_its_budget() -> None:
    """A search with no model read each domain to its end, or it used its budget."""
    assert logic.satisfy([letter(0), no(letter(0))]) == ("absent", None)
    assert logic.satisfy([logic.FALSE]) == ("absent", None)
    assert logic.satisfy(CLASH) == ("absent", None)
    assert logic.satisfy([numbered("ex x, y. x != y")], max_domain=1) == ("absent", None)
    assert logic.satisfy([letter(0)], max_domain=0) == ("absent", None)
    assert logic.countermodel([ONE_CAUSED_EACH], EACH_HAS_A_CAUSE) == ("absent", None)
    assert logic.countermodel(SECOND, ONE_IS_FIRST) == ("absent", None)
    assert logic.countermodel([EACH_HAS_A_CAUSE], ONE_CAUSED_EACH, max_domain=1) == ("absent", None)
    assert logic.satisfy([letter(0)], budget=0) == ("stopped", None)
    assert logic.satisfy([letter(0)], budget=1)[0] == "found"
    assert logic.countermodel(SECOND, ONE_IS_FIRST, budget=50) == ("stopped", None)
    assert logic.satisfy(SLOW, budget=6) == ("stopped", None)
    assert logic.satisfy(SLOW, budget=18) == ("stopped", None)
    assert logic.satisfy(SLOW, budget=19) == (
        "found",
        {"n": 0, "pred": [[3, [[]]], [2, [[]]], [1, [[]]]], "const": []},
    )


def test_proof_file_states_a_step_with_literals() -> None:
    """The text of a proof file is the text that the library writes for the same forms."""
    assert logic.proof_file(SECOND, ONE_IS_FIRST) == (
        "import Baroco.Logic.Tactic\n\nopen Baroco.Logic\n\ntheorem step : Entails\n"
        "    [(Form.ex (Form.all (Form.imp (Form.atom 0 [Term.var 0]) (Form.atom 1 [Term.var 1, "
        "Term.var 0])))),\n     (Form.all (Form.imp (Form.all (Form.imp (Form.atom 0 [Term.var 0]) "
        "(Form.atom 1 [Term.var 1, Term.var 0]))) (Form.all (Form.imp (Form.not (Form.eq "
        "(Term.var 0) (Term.var 1))) (Form.atom 2 [Term.var 1, Term.var 0])))))]\n"
        "    (Form.ex (Form.all (Form.imp (Form.not (Form.eq (Term.var 0) (Term.var 1))) "
        "(Form.atom 2 [Term.var 1, Term.var 0])))) := by\n  baroco_fo\n\n#print axioms step\n"
    )
    modal = ("iff", ("box", 0, letter(3)), ("dia", 2, ("eq", ("const", 1), ("var", 0))))
    assert logic.proof_file([], modal) == (
        "import Baroco.Logic.Tactic\n\nopen Baroco.Logic\n\ntheorem step : Entails\n    []\n"
        "    (Form.iff (Form.box 0 (Form.atom 3 [])) (Form.dia 2 (Form.eq (Term.const 1) "
        "(Term.var 0)))) := by\n  baroco_fo\n\n#print axioms step\n"
    )
    assert logic.proof_id("a") == (
        "ca978112ca1bbdcafac231b39a23dc4da786eff8147c4e72b9807785afee48bb"
    )


def test_run_proves_its_file_with_permitted_axioms_only() -> None:
    """A run that Lean did not accept, and a run with another axiom, prove nothing."""
    assert logic.proves(PROVED)
    assert logic.proves(PROVED | {"axioms": []})
    assert not logic.proves(FAILED)
    assert not logic.proves(TIMED_OUT)
    assert not logic.proves(PROVED | {"axioms": ["propext", "sorryAx"]})


def test_verdict_of_the_steps_of_the_worked_example() -> None:
    """The first step is not valid, and the second step is valid with a proof."""
    first = logic.result_of({}, [EACH_HAS_A_CAUSE], ONE_CAUSED_EACH)
    assert first.verdict[0] == "invalid"
    assert first.verdict[1]["n"] == 1
    assert first.consistency[0] == "consistent"
    assert logic.awaits([EACH_HAS_A_CAUSE], ONE_CAUSED_EACH, first) is None
    assert logic.result_of({}, [ONE_CAUSED_EACH], ONE_CAUSED_EACH).verdict == ("valid", "table")
    second = logic.result_of({}, SECOND, ONE_IS_FIRST)
    assert second.verdict == ("unknown", ("pending", True))
    assert second.consistency[0] == "consistent"
    assert logic.awaits(SECOND, ONE_IS_FIRST, second) == (SECOND, ONE_IS_FIRST)
    proved = logic.result_of(run_of(SECOND, ONE_IS_FIRST, PROVED), SECOND, ONE_IS_FIRST)
    assert proved.verdict == ("valid", "script")
    assert logic.awaits(SECOND, ONE_IS_FIRST, proved) is None
    failed = logic.result_of(run_of(SECOND, ONE_IS_FIRST, FAILED), SECOND, ONE_IS_FIRST)
    assert failed.verdict == ("unknown", ("unproved", True, False))
    late = logic.result_of(run_of(SECOND, ONE_IS_FIRST, TIMED_OUT), SECOND, ONE_IS_FIRST)
    assert late.verdict == ("unknown", ("unproved", True, True))
    other = logic.result_of(run_of([ONE_CAUSED_EACH], ONE_IS_FIRST, PROVED), SECOND, ONE_IS_FIRST)
    assert other.verdict == ("unknown", ("pending", True))


def test_verdict_of_a_step_with_inconsistent_premises() -> None:
    """Premises with no model make a step valid for a trivial reason."""
    contradiction = [letter(0), no(letter(0))]
    assert logic.result_of({}, contradiction, letter(1)) == logic.Result(
        ("inconsistent", "table"), ("trivial",)
    )
    waiting = logic.result_of({}, CLASH, letter(3))
    assert waiting == logic.Result(("unknown", ("pending", True)), ("unknown", ("pending", True)))
    assert logic.awaits(CLASH, letter(3), waiting) == (CLASH, logic.FALSE)
    shown = logic.result_of(run_of(CLASH, logic.FALSE, PROVED), CLASH, letter(3))
    assert shown == logic.Result(("inconsistent", "script"), ("trivial",))
    assert logic.awaits(CLASH, letter(3), shown) is None
    unproved = logic.result_of(run_of(CLASH, logic.FALSE, FAILED), CLASH, letter(3))
    assert unproved == logic.Result(
        ("unknown", ("unproved", True, False)), ("unknown", ("pending", True))
    )
    assert logic.awaits(CLASH, letter(3), unproved) == (CLASH, letter(3))
    both = run_of(CLASH, logic.FALSE, TIMED_OUT) | run_of(CLASH, letter(3), PROVED)
    assert logic.result_of(both, CLASH, letter(3)) == logic.Result(
        ("unknown", ("unproved", True, True)), ("valid", "script")
    )
    # A step that the truth table shows waits for the answer about its premises too.
    table = logic.result_of({}, CLASH, CLASH[0])
    assert table == logic.Result(("unknown", ("pending", True)), ("valid", "table"))
    assert logic.awaits(CLASH, CLASH[0], table) == (CLASH, logic.FALSE)


def test_verdict_of_a_step_with_a_modal_operator_or_with_a_small_budget() -> None:
    """A form with a modal operator has no verdict, and a search that used its budget says so."""
    modal = logic.result_of({}, [("box", 0, letter(0))], letter(0))
    assert modal == logic.Result(("unknown", ("modal",)), ("unknown", ("modal",)))
    assert logic.awaits([("box", 0, letter(0))], letter(0), modal) is None
    small = logic.result_of({}, [letter(0)], letter(1), budget=0)
    assert small == logic.Result(("unknown", ("pending", False)), ("unknown", ("pending", False)))
    # A countermodel is a model of the premises.
    found = logic.result_of({}, SLOW, letter(0), budget=6)
    model: logic.Model = {"n": 0, "pred": [[3, [[]]], [2, [[]]], [1, [[]]]], "const": []}
    assert found == logic.Result(("consistent", model), ("invalid", model))


def test_need_for_a_premise_of_a_valid_step() -> None:
    """The truth table, the search and a run say if the other premises entail the conclusion."""
    assert logic.need_of({}, [letter(0)], letter(0)) == ("idle", "table")
    assert logic.need_of({}, [], ("or", letter(0), no(letter(0)))) == ("idle", "table")
    # A model makes the other premises true and the conclusion false.
    assert logic.need_of({}, [("imp", letter(0), letter(1))], letter(1))[0] == "needed"
    assert logic.need_of({}, [ONE_CAUSED_EACH], ONE_IS_FIRST)[0] == "needed"
    assert logic.need_of({}, [CAUSE_IS_FIRST], ONE_IS_FIRST)[0] == "needed"
    # With no countermodel and no truth table, a run of the proof file gives the answer.
    each, one = numbered("all x. Event(x)"), numbered("ex x. Event(x)")
    assert logic.need_of({}, [each], one) == ("unknown", ("pending", True))
    assert logic.need_of(run_of([each], one, PROVED), [each], one) == ("idle", "script")
    assert logic.need_of(run_of([each], one, FAILED), [each], one) == (
        "unknown",
        ("unproved", True, False),
    )
    assert logic.need_of(run_of([each], one, TIMED_OUT), [each], one) == (
        "unknown",
        ("unproved", True, True),
    )
    assert logic.need_of({}, [letter(0)], letter(1), budget=0) == ("unknown", ("pending", False))


def test_model_in_words_has_its_things_and_its_facts() -> None:
    """The text of a model names its things, the thing of each constant, and each fact."""
    two_events: logic.Model = {
        "n": 1,
        "pred": [[0, [[0], [1]]], [1, [[0, 1], [1, 0]]]],
        "const": [1],
    }
    assert logic.say_model(SIGNATURE, two_events) == [
        "The situation has 2 things: a and b.",
        "Socrates is b.",
        "Plato is a.",
        "a is an event.",
        "b is an event.",
        "a caused b.",
        "b caused a.",
        "Each other atomic statement is false.",
    ]
    # A model with one thing, with a fact of a predicate with no argument.
    rain: logic.Model = {"n": 0, "pred": [[3, [[]]]], "const": []}
    assert logic.say_model(SIGNATURE, rain) == [
        "The situation has one thing: a.",
        "Socrates is a.",
        "Plato is a.",
        "it rains.",
        "Each other atomic statement is false.",
    ]
    # The facts of a predicate are in the order of their things, each one time. A row with a
    # number that is no thing, or with a wrong number of things, is no fact.
    rows: logic.Model = {
        "n": 1,
        "pred": [[1, [[1, 1], [1, 0], [0, 1], [1, 0], [0, 5], [0]]], [7, [[0]]]],
        "const": [4],
    }
    assert logic.say_model({"preds": {"R": {"arity": 2, "say": "{0} has {1}"}}}, rows) == [
        "The situation has 2 things: a and b.",
        "Each other atomic statement is false.",
    ]
    only = {"preds": {"Q": {"arity": 1, "say": "x"}, "R": {"arity": 2, "say": "{1} has {0}"}}}
    assert logic.say_model(only, rows) == [
        "The situation has 2 things: a and b.",
        "b has a.",
        "a has b.",
        "b has b.",
        "Each other atomic statement is false.",
    ]
    assert logic.thing_name(7) == "h"
    assert logic.thing_name(8) == "a9"
    assert logic.listed([]) == "nothing"
    assert logic.listed(["a", "b", "c"]) == "a, b and c"


@pytest.mark.parametrize(
    ("text", "said"),
    [
        (
            "all e. Event(e) -> ex c. Causes(c, e)",
            "for each thing x: if x is an event, then (for some thing y: y caused x)",
        ),
        (
            "ex c. all e. Event(e) -> Causes(c, e)",
            "for some thing x: for each thing y: if y is an event, then x caused y",
        ),
        (
            "ex x. all y. y != x -> Before(x, y)",
            "for some thing x: for each thing y: if y is not x, then x existed before y",
        ),
        ("Event(socrates)", "Socrates is an event"),
        ("Rain", "it rains"),
        ("Rain & Event(socrates)", "it rains and Socrates is an event"),
        ("Rain & Rain | Rain", "(it rains and it rains) or it rains"),
        ("Rain <-> (Rain -> Rain)", "it rains if and only if (if it rains, then it rains)"),
        ("(ex x. Event(x)) -> Rain", "if (for some thing x: x is an event), then it rains"),
        ("~Rain", "it is not so that it rains"),
        ("~(Rain | Rain)", "it is not so that (it rains or it rains)"),
        ("all x. x = socrates", "for each thing x: x is Socrates"),
        ("ex x. x != socrates", "for some thing x: x is not Socrates"),
        ("~~Rain", "it is not so that it is not so that it rains"),
        ("false", "a contradiction is true"),
        ("true", "no contradiction is true"),
        ("box Rain", "it is known that it rains"),
        ("dia (Rain & Rain)", "it can be that (it rains and it rains)"),
        ("box[B] dia[B] Rain", "it is held that it is open that it rains"),
        (
            "all a, b, c, d, e, f, g. Causes(a, g)",
            (
                "for each thing x: for each thing y: for each thing z: for each thing u: for "
                "each thing v: for each thing w: for each thing x7: x caused x7"
            ),
        ),
    ],
)
def test_form_in_words_has_the_templates_of_the_signature(text: str, said: str) -> None:
    """The text of a form in controlled English is the text that the library gives."""
    assert logic.say(SIGNATURE, numbered(text)) == said


def test_form_in_words_names_a_part_that_the_signature_does_not_have() -> None:
    """A predicate, a constant or a variable with no declaration has a text with its number."""
    assert logic.say(SIGNATURE, ("atom", 9, (("const", 3),))) == (
        "the predicate 9 is true of the constant 3"
    )
    assert logic.say(SIGNATURE, ("atom", 9, ())) == "the predicate 9 is true"
    assert logic.say(SIGNATURE, ("atom", 0, (("var", 0),))) == "the free variable 0 is an event"
    assert logic.variable_name(5) == "w"
    assert logic.variable_name(6) == "x7"
    assert logic.say(SIGNATURE, ("box", 4, letter(3))) == (
        "it is necessary for the modality 4 that it rains"
    )
    assert logic.say(SIGNATURE, ("dia", 4, letter(3))) == (
        "it is possible for the modality 4 that it rains"
    )


# ---------------------------------------------------------------- modal steps


def test_parser_needs_a_modality_of_the_signature() -> None:
    """A signature with no modality has no modal form."""
    bare: logic.Json = SIGNATURE | {"modals": {}}
    with pytest.raises(logic.FormFault) as raised:
        logic.parse(bare, "Rain & dia Wet")
    assert raised.value.args == (7, "The signature has no modality.")
    with pytest.raises(logic.FormFault) as named:
        logic.parse({"preds": SIGNATURE["preds"]}, "box[K] Rain")
    assert named.value.args == (4, 'The signature has no modality "K".')


def joins(pred: int, first: int, second: int) -> logic.Form:
    """Return the atom that says that a relation joins the things of two variables."""
    return ("atom", pred, (("var", first), ("var", second)))


def test_modal_form_is_a_form_about_a_world() -> None:
    """The standard translation: a letter is a predicate of a world, and a modality a relation."""
    here = ("const", 2)
    assert logic.at_world(5, letter(3), ("var", 0)) == ("atom", 3, (("var", 0),))
    assert logic.at_world(5, ("imp", letter(3), ("not", logic.FALSE)), here) == (
        "imp",
        ("atom", 3, (here,)),
        ("not", logic.FALSE),
    )
    assert logic.at_world(5, ("box", 0, letter(3)), ("var", 0)) == (
        "all",
        ("imp", joins(5, 1, 0), ("atom", 3, (("var", 0),))),
    )
    assert logic.at_world(5, ("dia", 1, letter(3)), here) == (
        "ex",
        ("and", ("atom", 6, (here, ("var", 0))), ("atom", 3, (("var", 0),))),
    )
    # The body of a modal operator in a modal operator is about the world of the new variable.
    assert logic.at_world(5, ("box", 0, ("dia", 0, letter(3))), here) == (
        "all",
        (
            "imp",
            ("atom", 5, (here, ("var", 0))),
            ("ex", ("and", joins(5, 1, 0), ("atom", 3, (("var", 0),)))),
        ),
    )


def test_frame_condition_is_the_properties_of_a_relation() -> None:
    """Each frame condition has its properties, as forms about the predicate of the relation."""
    assert list(logic.FRAMES) == ["K", "T", "S4", "S5", "KD45"]
    assert logic.property_form("reflexive", 5) == ("all", joins(5, 0, 0))
    assert logic.property_form("symmetric", 5) == (
        "all",
        ("all", ("imp", joins(5, 1, 0), joins(5, 0, 1))),
    )
    assert logic.property_form("serial", 5) == ("all", ("ex", joins(5, 1, 0)))
    assert logic.property_form("transitive", 5) == (
        "all",
        ("all", ("all", ("imp", ("and", joins(5, 2, 1), joins(5, 1, 0)), joins(5, 2, 0)))),
    )
    assert logic.property_form("euclidean", 5) == (
        "all",
        ("all", ("all", ("imp", ("and", joins(5, 2, 1), joins(5, 2, 0)), joins(5, 1, 0)))),
    )


def test_modal_step_has_a_modal_operator_and_letters_only() -> None:
    """A step with a term, an equality or a quantifier is no modal step that the checks read."""
    known = numbered("box Rain")
    assert logic.is_modal_step([known], letter(3))
    assert logic.is_modal_step([letter(3)], numbered("dia[B] ~Wet"))
    assert not logic.is_modal_step([letter(3)], letter(4))
    assert not logic.is_modal_step([known], numbered("ex x. Event(x)"))
    assert not logic.is_modal_step([numbered("box Event(socrates)")], letter(3))
    assert not logic.is_modal_step([numbered("box (socrates = plato)")], letter(3))
    assert logic.modalities_of(numbered("box[B] (dia Rain & ~box[B] Wet)")) == [1, 0, 1]
    assert logic.modalities_of(numbered("all x. Event(x) | x = x")) == []


def test_posed_modal_step_is_a_first_order_step() -> None:
    """A modal step has the frame conditions of its modalities as premises."""
    premises, conclusion = logic.pose(SIGNATURE, [numbered("box Rain")], letter(3))
    here = ("const", 2)
    assert conclusion == ("atom", 3, (here,))
    assert premises == [
        logic.property_form("reflexive", 5),
        logic.property_form("symmetric", 5),
        logic.property_form("transitive", 5),
        ("all", ("imp", ("atom", 5, (here, ("var", 0))), ("atom", 3, (("var", 0),)))),
    ]
    # The truth table reads the connectives of a modal step.
    assert logic.prop_valid(
        *logic.pose(SIGNATURE, [numbered("box Rain -> Wet"), numbered("box Rain")], letter(4))
    )
    assert not logic.prop_valid(premises, conclusion)
    assert not any(logic.is_modal(form) for form in [*premises, conclusion])
    # The second modality has the predicate 6, and the first one has no condition here.
    assert logic.frames_for(SIGNATURE, [numbered("dia[B] Rain")]) == ["K", "KD45"]
    held, _ = logic.pose(SIGNATURE, [numbered("box[B] Rain")], numbered("dia[B] Rain"))
    assert held[:3] == [
        logic.property_form("serial", 6),
        logic.property_form("transitive", 6),
        logic.property_form("euclidean", 6),
    ]
    # Each other step is as it is.
    assert logic.pose(SIGNATURE, [letter(3)], letter(4)) == ([letter(3)], letter(4))
    quantified = numbered("box (ex x. Event(x))")
    assert logic.pose(SIGNATURE, [quantified], letter(3)) == ([quantified], letter(3))


def test_posed_modal_step_has_a_verdict() -> None:
    """The verdict procedure reads a posed modal step: a countermodel, or a proof file."""
    known = logic.pose(SIGNATURE, [numbered("box Rain")], letter(3))
    waiting = logic.result_of({}, *known)
    assert waiting.verdict == ("unknown", ("pending", True))
    assert logic.awaits(*known, waiting) == known
    run = {"elaborated": True, "axioms": ["propext"], "stopped": False}
    proved = logic.result_of({logic.proof_id(logic.proof_file(*known)): run}, *known)
    assert proved.verdict == ("valid", "script")
    # What is held can be false: one world that is possible from itself only has no such
    # model, so the countermodel has two worlds.
    held = logic.result_of({}, *logic.pose(SIGNATURE, [numbered("box[B] Rain")], letter(3)))
    assert held.verdict[0] == "invalid"
    assert held.verdict[1]["n"] == 1


def test_kripke_model_in_words_names_the_worlds_and_their_facts() -> None:
    """The model of a modal step is a Kripke model: worlds, letters and possible worlds."""
    model: logic.Model = {
        "n": 1,
        "pred": [(3, [[1], [0], [1]]), (5, [[1, 0], [0, 0]]), (6, [[0, 1]]), (0, [[0]])],
        "const": [0, 0, 1],
    }
    assert logic.say_kripke(SIGNATURE, model) == [
        "The situation has 2 possible worlds: w1 and w2.",
        "The step is about the world w2.",
        "In the world w1, it rains.",
        "In the world w2, it rains.",
        "For the modality K, the world w1 is possible from the world w1.",
        "For the modality K, the world w1 is possible from the world w2.",
        "For the modality B, the world w2 is possible from the world w1.",
        "Each other letter is false in each world, and no other world is possible from a world.",
    ]
    lone: logic.Model = {"n": 0, "pred": [(3, [[], [4]]), (5, [[0, 3], [0]])], "const": []}
    assert logic.say_kripke(SIGNATURE, lone) == [
        "The situation has one possible world: w1.",
        "The step is about the world w1.",
        "Each other letter is false in each world, and no other world is possible from a world.",
    ]
