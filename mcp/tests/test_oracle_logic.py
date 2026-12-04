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
}
"""The signature of the tests: the predicates of the worked example of the specification, two
predicates with no argument, and two constants."""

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
        # The parser reads the modal operators, with a name of the modality or with none.
        ("box Rain -> dia Wet", ("imp", ("box", RAIN), ("dia", WET))),
        ("box[K] ~dia[B] Rain", ("box", ("not", ("dia", RAIN)))),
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
