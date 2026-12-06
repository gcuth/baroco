"""An independent model of the logic of the forms.

The model follows the rules of the formula language, the signature and the
verdict procedure, and the documents of the library, and not the Lean
source.

`parse` gives the form of a text for a signature, or raises the fault of the
text with the number of its character. The form is a tree of tuples with the
symbols of the signature. `indexed` gives the same form with the numbers of
the symbols: the checks of the logic read this form.

`result_of` is the verdict procedure for the premises and the conclusion of
a step: the truth table (`prop_valid`), the search for a finite model
(`satisfy`), and the record of a run of Lean on the proof file of the step
(`proof_file`). The search gives the same model as the library for the same
forms: it reads the domains, the ground atoms and their values in the order
that the document of `Baroco/Logic/Search.lean` states.
"""

import hashlib
import itertools
import re
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import Any, NoReturn

Json = dict[str, Any]

KEYWORDS = ("all", "ex", "box", "dia", "true", "false")
"""The words of the language: they are no names."""

MARKS = ("<->", "->", "!=", "|", "&", "~", "(", ")", ",", ".", "=", "[", "]")
"""The marks of the language. A mark of more characters is before its first character."""

NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
PLACE = re.compile(r"\{(0|[1-9][0-9]*)\}")
"""A place of a template: `{`, a number in decimal digits with no zero before it, and `}`."""

Token = tuple[str, str, int]
"""A token: its kind (`name`, `word` or `mark`), its text and the number of its first
character."""

Form = tuple[Any, ...]
"""A form: the name of its top and its parts. An atom has the symbol of its predicate and its
terms, and a term is `("var", index)` or `("const", symbol)`. A modal operator has its
modality before its body: `("box", modality, body)`."""

MODAL = ("box", "dia")
"""The tops of the forms with a modal operator."""


def parts_of(form: Form) -> tuple[Form, ...]:
    """Return the forms that a connective, a quantifier or a modal operator joins."""
    parts: tuple[Form, ...] = form[2:] if form[0] in MODAL else form[1:]
    return parts


def with_parts(form: Form, parts: Sequence[Form]) -> Form:
    """Return a form with the top of `form` and with other parts."""
    return (form[0], form[1], *parts) if form[0] in MODAL else (form[0], *parts)


@dataclass(frozen=True, slots=True)
class FormFault(Exception):  # noqa: N818 - a fault is an answer of the parser
    """A fault of the text of a form: the number of its character, and what is wrong."""

    place: int
    message: str


def is_name(text: str) -> bool:
    """Say whether a text is a name of the language: a symbol of a signature is one."""
    return NAME.fullmatch(text) is not None and text not in KEYWORDS


def places_of(template: str) -> list[int]:
    """Return the numbers of the places of a template, in the order of the text."""
    return [int(number) for number in PLACE.findall(template)]


def lex(text: str) -> list[Token]:
    """Return the tokens of a text, or raise the fault of a character that is no part of a form."""
    tokens: list[Token] = []
    place = 0
    while place < len(text):
        name = NAME.match(text, place)
        mark = next((mark for mark in MARKS if text.startswith(mark, place)), None)
        if name:
            kind = "word" if name[0] in KEYWORDS else "name"
            tokens.append((kind, name[0], place))
            place = name.end()
        elif mark:
            tokens.append(("mark", mark, place))
            place += len(mark)
        elif text[place] in " \t\n\r":
            place += 1
        else:
            raise FormFault(place, f'The character "{text[place]}" is no part of a form.')
    return tokens


@dataclass(slots=True)
class Parser:
    """The state of the parser of one text: the tokens that are left."""

    signature: Json
    tokens: list[Token]
    stop: int
    """The number of characters of the text: the place of a fault at its end."""

    def peek(self, kind: str, text: str | None = None, at: int = 0) -> bool:
        """Say whether the token with the number `at` has a kind, and a text if `text` says so."""
        if at >= len(self.tokens):
            return False
        found = self.tokens[at]
        return found[0] == kind and (text is None or found[1] == text)

    def take(self) -> Token:
        """Remove the first token and return it."""
        return self.tokens.pop(0)

    def unexpected(self, needs: str, at: int = 0) -> NoReturn:
        """Raise the fault of the token with the number `at`: it is not what the grammar needs."""
        if at >= len(self.tokens):
            raise FormFault(self.stop, f"The form ends where {needs} must come.")
        _, text, place = self.tokens[at]
        raise FormFault(place, f'The form has "{text}" where {needs} must come.')

    def term(self, scope: Sequence[str], name: str, place: int) -> Form:
        """Return the term of a name: a variable of a quantifier around it, or a constant."""
        if name in scope:
            return ("var", list(scope).index(name))
        if name in (self.signature.get("consts") or {}):
            return ("const", name)
        message = (
            f'The name "{name}" is no variable of a quantifier around it and no constant of '
            "the signature."
        )
        raise FormFault(place, message)

    def predicate(self, name: str, place: int, count: int) -> str:
        """Return the symbol of a predicate with a number of arguments, if the signature has it."""
        preds: Json = self.signature.get("preds") or {}
        if name not in preds:
            raise FormFault(place, f'The signature has no predicate "{name}".')
        arity = preds[name]["arity"]
        if arity != count:
            message = (
                f'The predicate "{name}" has {arity} argument{"" if arity == 1 else "s"} in the '
                f"signature, and {count} here."
            )
            raise FormFault(place, message)
        return name

    def form(self, scope: Sequence[str]) -> Form:
        """Read `form := imp ( "<->" imp )?`."""
        left = self.implication(scope)
        if self.peek("mark", "<->"):
            self.take()
            return ("iff", left, self.implication(scope))
        return left

    def implication(self, scope: Sequence[str]) -> Form:
        """Read `imp := or ( "->" imp )?`."""
        left = self.disjunction(scope)
        if self.peek("mark", "->"):
            self.take()
            return ("imp", left, self.implication(scope))
        return left

    def disjunction(self, scope: Sequence[str]) -> Form:
        """Read `or := and ( "|" and )*`."""
        left = self.conjunction(scope)
        while self.peek("mark", "|"):
            self.take()
            left = ("or", left, self.conjunction(scope))
        return left

    def conjunction(self, scope: Sequence[str]) -> Form:
        """Read `and := un ( "&" un )*`."""
        left = self.unary(scope)
        while self.peek("mark", "&"):
            self.take()
            left = ("and", left, self.unary(scope))
        return left

    def unary(self, scope: Sequence[str]) -> Form:
        """Read a denial, a quantifier, a modal operator or an atom."""
        if self.peek("mark", "~"):
            self.take()
            return ("not", self.unary(scope))
        if self.peek("word", "all") or self.peek("word", "ex"):
            _, word, place = self.take()
            names = self.variables()
            if len(set(names)) != len(names):
                message = "The quantifier binds one variable two times."
                raise FormFault(place, message)
            body = self.form([*reversed(names), *scope])
            for _ in names:
                body = (word, body)
            return body
        if self.peek("word", "box") or self.peek("word", "dia"):
            _, word, place = self.take()
            return (word, self.modality(place), self.unary(scope))
        return self.atom(scope)

    def modality(self, place: int) -> str:
        """Read the modality of the modal operator at `place`: its name in square brackets.

        An operator with no name has the first modality of the signature.
        """
        modals: list[str] = list(self.signature.get("modals") or {})
        if not self.peek("mark", "["):
            if not modals:
                raise FormFault(place, "The signature has no modality.")
            return modals[0]
        if not self.peek("name", at=1):
            self.unexpected("the name of a modality", 1)
        if not self.peek("mark", "]", 2):
            self.unexpected("a closing square bracket", 2)
        _, name, at = self.tokens[1]
        if name not in modals:
            message = f'The signature has no modality "{name}".'
            raise FormFault(at, message)
        del self.tokens[:3]
        return name

    def variables(self) -> list[str]:
        """Read the names of the variables of a quantifier, to its full stop."""
        names: list[str] = []
        while True:
            if not self.peek("name"):
                self.unexpected("the name of a variable")
            names.append(self.take()[1])
            if self.peek("mark", "."):
                self.take()
                return names
            if not self.peek("mark", ","):
                self.unexpected("a comma or a full stop")
            self.take()

    def arguments(self, scope: Sequence[str]) -> list[Form]:
        """Read the terms of the arguments of a predicate, to the closing bracket."""
        terms: list[Form] = []
        while True:
            if not self.peek("name"):
                self.unexpected("the name of a term")
            if not (self.peek("mark", ",", 1) or self.peek("mark", ")", 1)):
                self.unexpected("a comma or a closing bracket", 1)
            _, name, place = self.take()
            terms.append(self.term(scope, name, place))
            if self.take()[1] == ")":
                return terms

    def atom(self, scope: Sequence[str]) -> Form:
        """Read an atom: a form in brackets, a truth value, a predicate or an equation."""
        if self.peek("mark", "("):
            self.take()
            inner = self.form(scope)
            if not self.peek("mark", ")"):
                self.unexpected("a closing bracket")
            self.take()
            return inner
        if self.peek("word", "true"):
            self.take()
            return ("not", ("fls",))
        if self.peek("word", "false"):
            self.take()
            return ("fls",)
        if not self.peek("name"):
            self.unexpected("a form")
        _, name, place = self.take()
        if self.peek("mark", "("):
            self.take()
            terms = self.arguments(scope)
            return ("atom", self.predicate(name, place, len(terms)), terms)
        if self.peek("mark", "=") or self.peek("mark", "!="):
            mark = self.take()[1]
            if not self.peek("name"):
                self.unexpected("the name of a term")
            _, other, there = self.take()
            equation = ("eq", self.term(scope, name, place), self.term(scope, other, there))
            return equation if mark == "=" else ("not", equation)
        return ("atom", self.predicate(name, place, 0), [])


def parse(signature: Json, text: str) -> Form:
    """Return the form of a text for a signature, or raise the fault of the text."""
    parser = Parser(signature, lex(text), len(text))
    form = parser.form([])
    if parser.tokens:
        message = "The form ends before this place, and the text has more characters."
        raise FormFault(parser.tokens[0][2], message)
    return form


def symbols_of(form: Form) -> list[str]:
    """Return the symbols of a form, in the order of the form, each one time.

    A predicate is before the constants of its arguments.
    """
    found: list[str] = []

    def read(part: Form) -> None:
        if part[0] == "atom":
            found.append(part[1])
            found.extend(term[1] for term in part[2] if term[0] == "const")
        elif part[0] == "eq":
            found.extend(term[1] for term in part[1:] if term[0] == "const")
        else:
            for inner in parts_of(part):
                read(inner)

    read(form)
    return list(dict.fromkeys(found))


# ---------------------------------------------------------------- forms with numbers


def indexed(signature: Json, form: Form) -> Form:
    """Return a form with the numbers of its symbols in a signature, in place of the symbols.

    The predicates, the constants and the modalities have their numbers in
    the order of the signature, from 0. The arguments of an atom are a tuple,
    so that a form is a key of a dictionary.
    """
    preds = list(signature.get("preds") or {})
    consts = list(signature.get("consts") or {})
    modals = list(signature.get("modals") or {})

    def term(part: Form) -> Form:
        return part if part[0] == "var" else ("const", consts.index(part[1]))

    def read(part: Form) -> Form:
        if part[0] == "atom":
            return ("atom", preds.index(part[1]), tuple(term(item) for item in part[2]))
        if part[0] == "eq":
            return ("eq", term(part[1]), term(part[2]))
        if part[0] in MODAL:
            return (part[0], modals.index(part[1]), read(part[2]))
        return (part[0], *(read(inner) for inner in part[1:]))

    return read(form)


def renamed(form: Form, preds: Mapping[int, int], consts: Mapping[int, int]) -> Form:
    """Return a form with numbers in which some symbols have other numbers.

    `preds` and `consts` give the new number of a predicate and of a
    constant. A symbol with no new number keeps its number. With one number
    for two symbols, the form reads the two as one symbol.
    """

    def term(part: Form) -> Form:
        return part if part[0] == "var" else ("const", consts.get(part[1], part[1]))

    def read(part: Form) -> Form:
        if part[0] == "atom":
            return ("atom", preds.get(part[1], part[1]), tuple(term(item) for item in part[2]))
        if part[0] == "eq":
            return ("eq", term(part[1]), term(part[2]))
        return with_parts(part, [read(inner) for inner in parts_of(part)])

    return read(form)


FALSE: Form = ("fls",)
"""The form that is never true."""


def is_modal(form: Form) -> bool:
    """Say whether a form with numbers has a modal operator."""
    if form[0] in MODAL:
        return True
    if form[0] in ("atom", "eq", "fls"):
        return False
    return any(is_modal(part) for part in form[1:])


# ---------------------------------------------------------------- the truth table

MAX_LETTERS = 16
"""The largest number of letters of a truth table."""

LETTERS = ("atom", "eq", "all", "ex", "box", "dia")
"""The tops of the forms that are letters for propositional reasoning."""


def letters_of(form: Form) -> list[Form]:
    """Return the letters of a form: its largest parts that are no connective."""
    if form[0] in LETTERS:
        return [form]
    return [letter for part in form[1:] for letter in letters_of(part)]


def connective(kind: str, values: Sequence[bool]) -> bool:
    """Return the truth value of a connective with the truth values of its parts."""
    if kind == "fls":
        return False
    if kind == "not":
        return not values[0]
    if kind == "imp":
        return not values[0] or values[1]
    if kind == "and":
        return values[0] and values[1]
    if kind == "or":
        return values[0] or values[1]
    return values[0] == values[1]


def eval_prop(row: Mapping[Form, bool], form: Form) -> bool:
    """Return the truth value of a form in a row of a truth table."""
    if form[0] in LETTERS:
        return row[form]
    return connective(form[0], [eval_prop(row, part) for part in form[1:]])


def prop_valid(premises: Sequence[Form], conclusion: Form) -> bool:
    """Say whether the truth table shows a step: no row has true premises and a false conclusion.

    A step with more than `MAX_LETTERS` letters has the answer `False`.
    """
    letters = list(
        dict.fromkeys(letter for form in [*premises, conclusion] for letter in letters_of(form))
    )
    if len(letters) > MAX_LETTERS:
        return False
    for values in itertools.product((False, True), repeat=len(letters)):
        row = dict(zip(letters, values, strict=True))
        if all(eval_prop(row, form) for form in premises) and not eval_prop(row, conclusion):
            return False
    return True


# ---------------------------------------------------------------- finite models

Ground = tuple[Any, ...]
"""A form with no quantifier and no term: `("atom", p, things)`, `("known", value)`, or a
connective with its parts."""

Model = dict[str, Any]
"""A finite model: `n` (the largest thing), `pred` (the table of each predicate) and `const`
(the thing of each constant)."""


def neg(a: Ground) -> Ground:
    """Return the denial of a ground form, with a known value where the form has one."""
    if a[0] == "known":
        return ("known", not a[1])
    return a[1] if a[0] == "not" else ("not", a)


def conj(a: Ground, b: Ground) -> Ground:
    """Return the conjunction of two ground forms, with a known value where the parts give one."""
    if a[0] == "known":
        return b if a[1] else a
    if b[0] == "known":
        return a if b[1] else b
    return ("and", a, b)


def disj(a: Ground, b: Ground) -> Ground:
    """Return the disjunction of two ground forms, with a known value where the parts give one."""
    if a[0] == "known":
        return a if a[1] else b
    if b[0] == "known":
        return b if b[1] else a
    return ("or", a, b)


def same(a: Ground, b: Ground) -> Ground:
    """Return the ground form that says that two ground forms have one truth value."""
    if a[0] == "known":
        return b if a[1] else neg(b)
    if b[0] == "known":
        return a if b[1] else neg(a)
    return ("iff", a, b)


def thing_of(consts: Sequence[int], env: Sequence[int], term: Form) -> int:
    """Return the thing of a term: a variable or a constant with no thing has the thing 0."""
    things = env if term[0] == "var" else consts
    number: int = term[1]
    return things[number] if number < len(things) else 0


def joined_ground(kind: str, parts: Sequence[Ground]) -> Ground:
    """Return the ground form of a connective or of a modal operator with ground parts."""
    if kind == "not":
        return neg(parts[0])
    if kind == "imp":
        return disj(neg(parts[0]), parts[1])
    if kind == "and":
        return conj(parts[0], parts[1])
    if kind == "or":
        return disj(parts[0], parts[1])
    if kind == "iff":
        return same(parts[0], parts[1])
    return parts[0]


def ground(size: int, consts: Sequence[int], env: tuple[int, ...], form: Form) -> Ground:
    """Return a form without its quantifiers, for a domain of `size` things.

    A form about each thing is a conjunction, and a form about some thing is a
    disjunction, in the order of the things. `env` has the things of the
    variables, innermost first. A modal operator is read as its body.
    """
    kind = form[0]
    if kind == "atom":
        return ("atom", form[1], tuple(thing_of(consts, env, term) for term in form[2]))
    if kind == "eq":
        return ("known", thing_of(consts, env, form[1]) == thing_of(consts, env, form[2]))
    if kind == "fls":
        return ("known", False)
    if kind in ("all", "ex"):
        done: Ground = ("known", kind == "all")
        for thing in range(size):
            part = ground(size, consts, (thing, *env), form[1])
            done = conj(done, part) if kind == "all" else disj(done, part)
        return done
    return joined_ground(kind, [ground(size, consts, env, part) for part in parts_of(form)])


Atom = tuple[int, tuple[int, ...]]
"""A ground atom: the number of a predicate, and the things of its arguments."""

Values = dict[Atom, bool]
"""The values that a search gave to ground atoms, in the order in which it gave them."""


def value_of(values: Values, form: Ground) -> bool | None:
    """Return the truth value of a ground form with some values, if these values give it one."""
    kind = form[0]
    if kind == "atom":
        atom: Atom = (form[1], form[2])
        return values.get(atom)
    if kind == "known":
        known: bool = form[1]
        return known
    left = value_of(values, form[1])
    if kind == "not":
        return None if left is None else not left
    right = value_of(values, form[2])
    if kind == "iff":
        return None if left is None or right is None else left == right
    decides: bool = kind == "or"
    if decides in (left, right):
        return decides
    return None if left is None or right is None else not decides


def pending(values: Values, form: Ground) -> Atom | None:
    """Return the first ground atom with no value in a part of a ground form with no value."""
    kind = form[0]
    if kind == "atom":
        atom: Atom = (form[1], form[2])
        return None if atom in values else atom
    if kind == "known":
        return None
    if kind == "not":
        return pending(values, form[1])
    return pending(values, form[1] if value_of(values, form[1]) is None else form[2])


def solve(goals: Sequence[Ground], budget: int, values: Values) -> tuple[Values | None, int]:
    """Return values of the ground atoms that make each goal true, and the budget that is left.

    The search gives the value true and then the value false to the first
    ground atom with no value, and goes back when a goal is false. Each value
    that it gives takes one from the budget.
    """
    if any(value_of(values, goal) is False for goal in goals):
        return None, budget
    atoms = (pending(values, goal) for goal in goals)
    atom = next((item for item in atoms if item is not None), None)
    if atom is None:
        return values, budget
    if budget == 0:
        return None, 0
    found, left = solve(goals, budget - 1, values | {atom: True})
    if found is not None or left == 0:
        return found, left
    return solve(goals, left - 1, values | {atom: False})


def model_of(size: int, consts: Sequence[int], values: Values) -> Model:
    """Return the model in which the ground atoms with the value true are true.

    The tables of the predicates, and the rows of a table, are in the order of
    the values, last value first.
    """
    true_of = [key for key, value in reversed(values.items()) if value]
    preds = list(dict.fromkeys(pred for pred, _ in true_of))
    tables = [
        [pred, [list(things) for found, things in true_of if found == pred]] for pred in preds
    ]
    return {"n": size - 1, "pred": tables, "const": list(consts)}


def choices(size: int, count: int) -> list[list[int]]:
    """Return each way to give a thing of a domain to each of `count` constants."""
    if count == 0:
        return [[]]
    return [[thing, *rest] for rest in choices(size, count - 1) for thing in range(size)]


def eval_fin(model: Model, env: tuple[int, ...], form: Form) -> bool:
    """Return the truth value of a form with numbers in a finite model."""
    things = range(model["n"] + 1)
    kind = form[0]

    def thing(term: Form) -> int:
        found = thing_of(model["const"], env, term)
        return found if term[0] == "var" or found in things else 0

    if kind == "atom":
        tables: list[tuple[int, list[list[int]]]] = model["pred"]
        none: list[list[int]] = []
        table = next((rows for pred, rows in tables if pred == form[1]), none)
        return [thing(term) for term in form[2]] in table
    if kind == "eq":
        return thing(form[1]) == thing(form[2])
    if kind in ("all", "ex"):
        found = (eval_fin(model, (item, *env), form[1]) for item in things)
        return all(found) if kind == "all" else any(found)
    values = [eval_fin(model, env, part) for part in parts_of(form)]
    return values[0] if kind in MODAL else connective(kind, values)


MAX_DOMAIN = 4
"""The largest number of things of a domain that a search reads."""

BUDGET = 20000
"""The number of values that a search can give to ground atoms."""


def const_count(form: Form) -> int:
    """Return the number of the constants that a form needs: its largest constant, plus one."""
    kind = form[0]
    if kind == "const":
        number: int = form[1]
        return number + 1
    if kind in ("var", "fls"):
        return 0
    parts: Sequence[Form] = form[2] if kind == "atom" else parts_of(form)
    return max((const_count(part) for part in parts), default=0)


def satisfy(
    forms: Sequence[Form], max_domain: int = MAX_DOMAIN, budget: int = BUDGET
) -> tuple[str, Model | None]:
    """Search for a finite model in which each form is true.

    The search reads the domains from 1 thing to `max_domain` things, and in a
    domain each way to give things to the constants. The result is `found`
    with the model, `absent` if no model with these domains exists, or
    `stopped` if the search used its budget.
    """
    count = max((const_count(form) for form in forms), default=0)
    for size in range(1, max_domain + 1):
        for consts in choices(size, count):
            goals = [ground(size, consts, (), form) for form in forms]
            values, budget = solve(goals, budget, {})
            if values is not None:
                model = model_of(size, consts, values)
                if all(eval_fin(model, (), form) for form in forms):
                    return "found", model
            elif budget == 0:
                return "stopped", None
        if budget == 0:
            return "stopped", None
    return "absent", None


def countermodel(
    premises: Sequence[Form], conclusion: Form, max_domain: int = MAX_DOMAIN, budget: int = BUDGET
) -> tuple[str, Model | None]:
    """Search for a finite model with true premises and a false conclusion."""
    return satisfy([*premises, ("not", conclusion)], max_domain, budget)


# ---------------------------------------------------------------- models in words

THINGS = "abcdefgh"
"""The names of the first things of a model."""


def thing_name(thing: int) -> str:
    """Return the name of a thing in the text of a model: `a`, `b`, and so on."""
    return THINGS[thing] if thing < len(THINGS) else f"a{thing + 1}"


def listed(names: Sequence[str]) -> str:
    """Return the names of some things as a list in words: `a`, `a and b`, `a, b and c`."""
    if not names:
        return "nothing"
    return names[0] if len(names) == 1 else f"{', '.join(names[:-1])} and {names[-1]}"


def fill(template: str, texts: Sequence[str]) -> str:
    """Return a template with texts in the places of its arguments."""
    for index, text in enumerate(texts):
        template = template.replace("{" + str(index) + "}", text)
    return template


def say_model(signature: Json, model: Model) -> list[str]:
    """Return a finite model in words, as sentences.

    The sentences name the things of the model, the thing of each constant of
    the signature, and each atomic fact of the predicates of the signature.
    The facts of a predicate are in the order of their things, each one time.
    """
    count = model["n"] + 1
    names = [thing_name(thing) for thing in range(count)]
    head = (
        f"The situation has one thing: {listed(names)}."
        if count == 1
        else f"The situation has {count} things: {listed(names)}."
    )
    given: list[int] = model["const"]
    consts: Json = signature.get("consts") or {}
    preds: Json = signature.get("preds") or {}
    constants: list[str] = []
    for index, const in enumerate(consts.values()):
        thing = given[index] if index < len(given) and given[index] < count else 0
        constants.append(f"{const['say']} is {thing_name(thing)}.")
    facts: list[str] = []
    tables: list[tuple[int, list[list[int]]]] = model["pred"]
    for index, pred in enumerate(preds.values()):
        none: list[list[int]] = []
        table = next((rows for number, rows in tables if number == index), none)
        rows = sorted(
            {
                tuple(row)
                for row in table
                if len(row) == pred["arity"] and all(item < count for item in row)
            }
        )
        facts += [fill(pred["say"], [thing_name(item) for item in row]) + "." for row in rows]
    return [head, *constants, *facts, "Each other atomic statement is false."]


def world_name(world: int) -> str:
    """Return the name of a world in the text of a Kripke model: `w1`, `w2`, and so on."""
    return f"w{world + 1}"


def say_kripke(signature: Json, model: Model) -> list[str]:
    """Return the finite model of a modal step in words, as sentences: a Kripke model.

    A thing of the model is a possible world. The sentences name the worlds,
    the world of the step, the worlds in which each letter of the signature is
    true, and for each modality the worlds that are possible from a world.
    """
    count = model["n"] + 1
    names = [world_name(world) for world in range(count)]
    head = (
        f"The situation has one possible world: {listed(names)}."
        if count == 1
        else f"The situation has {count} possible worlds: {listed(names)}."
    )
    preds: Json = signature.get("preds") or {}
    tables: list[tuple[int, list[list[int]]]] = model["pred"]

    def rows_of(pred: int, arity: int) -> list[tuple[int, ...]]:
        none: list[list[int]] = []
        table = next((rows for number, rows in tables if number == pred), none)
        return sorted(
            {tuple(row) for row in table if len(row) == arity and all(item < count for item in row)}
        )

    given: list[int] = model["const"]
    here = len(signature.get("consts") or {})
    step = given[here] if here < len(given) and given[here] < count else 0
    facts: list[str] = []
    for index, pred in enumerate(preds.values()):
        if pred["arity"] == 0:
            facts += [f"In the world {names[row[0]]}, {pred['say']}." for row in rows_of(index, 1)]
    for index, name in enumerate(signature.get("modals") or {}):
        facts += [
            f"For the modality {name}, the world {names[target]} is possible from the world "
            f"{names[start]}."
            for start, target in rows_of(len(preds) + index, 2)
        ]
    return [
        head,
        f"The step is about the world {names[step]}.",
        *facts,
        "Each other letter is false in each world, and no other world is possible from a world.",
    ]


# ---------------------------------------------------------------- forms in words

VARIABLES = "xyzuvw"
"""The names of the variables of the first quantifiers, from the outermost one inwards."""


def variable_name(level: int) -> str:
    """Return the name of the variable of the quantifier at a depth, from 0."""
    return VARIABLES[level] if level < len(VARIABLES) else f"x{level + 1}"


def say_term(signature: Json, depth: int, term: Form) -> str:
    """Return the text of a term with `depth` quantifiers around it."""
    number: int = term[1]
    if term[0] == "var":
        if number < depth:
            return variable_name(depth - 1 - number)
        return f"the free variable {number - depth}"
    declared: Json = signature.get("consts") or {}
    consts: list[Json] = list(declared.values())
    return str(consts[number]["say"]) if number < len(consts) else f"the constant {number}"


def is_compound(form: Form) -> bool:
    """Say whether the text of a form needs brackets as a part of a connective."""
    return form[0] in ("imp", "and", "or", "iff", "all", "ex")


CONNECTIVES = {
    "imp": "if {0}, then {1}",
    "and": "{0} and {1}",
    "or": "{0} or {1}",
    "iff": "{0} if and only if {1}",
    "not": "it is not so that {0}",
}
"""The text of each connective, with places for its parts."""


def modal_template(signature: Json, kind: str, modality: int) -> str:
    """Return the template of a modal operator: that of its modality in the signature.

    A modality that the signature does not have gets a template with its
    number.
    """
    declared: Json = signature.get("modals") or {}
    modals: list[Json] = list(declared.values())
    if modality < len(modals):
        return str(modals[modality][kind])
    word = "necessary" if kind == "box" else "possible"
    return f"it is {word} for the modality {modality} that {{0}}"


def say_atom(signature: Json, pred: int, texts: Sequence[str]) -> str:
    """Return the text of a predicate with the texts of its arguments."""
    declared: Json = signature.get("preds") or {}
    preds: list[Json] = list(declared.values())
    if pred < len(preds):
        return fill(str(preds[pred]["say"]), texts)
    return f"the predicate {pred} is true" + (f" of {', '.join(texts)}" if texts else "")


def say_at(signature: Json, depth: int, form: Form) -> str:
    """Return the text of a form with `depth` quantifiers around it.

    A part of a connective that has a connective or a quantifier of its own is
    in brackets. The denial of an equation is `x is not y`.
    """
    kind = form[0]
    if kind == "atom":
        return say_atom(signature, form[1], [say_term(signature, depth, term) for term in form[2]])
    if kind == "fls":
        return "a contradiction is true"
    if kind == "not" and form[1] == FALSE:
        return "no contradiction is true"
    if kind == "eq" or (kind == "not" and form[1][0] == "eq"):
        left, right = form[1:] if kind == "eq" else form[1][1:]
        between = "is" if kind == "eq" else "is not"
        return f"{say_term(signature, depth, left)} {between} {say_term(signature, depth, right)}"
    if kind in ("all", "ex"):
        word = "each" if kind == "all" else "some"
        return f"for {word} thing {variable_name(depth)}: {say_at(signature, depth + 1, form[1])}"
    parts: list[Form] = list(parts_of(form))
    texts = [say_at(signature, depth, part) for part in parts]
    bracketed = [
        f"({text})" if is_compound(part) else text for part, text in zip(parts, texts, strict=True)
    ]
    template = modal_template(signature, kind, form[1]) if kind in MODAL else CONNECTIVES[kind]
    return fill(template, bracketed)


def say(signature: Json, form: Form) -> str:
    """Return a form with numbers in controlled English, with the templates of a signature."""
    return say_at(signature, 0, form)


# ---------------------------------------------------------------- proof files


def literal(form: Form) -> str:
    """Return a form with numbers as the text of a Lean term."""
    kind = form[0]
    if kind in ("var", "const"):
        return f"Term.{kind} {form[1]}"
    if kind == "atom":
        return f"(Form.atom {form[1]} [{', '.join(literal(term) for term in form[2])}])"
    if kind == "eq":
        return f"(Form.eq ({literal(form[1])}) ({literal(form[2])}))"
    if kind == "fls":
        return "Form.fls"
    modality = f"{form[1]} " if kind in MODAL else ""
    return f"(Form.{kind} {modality}{' '.join(literal(part) for part in parts_of(form))})"


def proof_file(premises: Sequence[Form], conclusion: Form) -> str:
    """Return the text of the Lean file that states a step and proves it with the tactic set."""
    stated = ",\n     ".join(literal(form) for form in premises)
    return (
        "import Baroco.Logic.Tactic\n\nopen Baroco.Logic\n\n"
        f"theorem step : Entails\n    [{stated}]\n    {literal(conclusion)} := by\n  baroco_fo\n\n"
        "#print axioms step\n"
    )


def proof_id(source: str) -> str:
    """Return the id of a proof file: the SHA-256 of its text."""
    return hashlib.sha256(source.encode()).hexdigest()


PERMITTED = ("propext", "Classical.choice", "Quot.sound")
"""The axioms that a proof of a step can use."""


def proves(run: Json) -> bool:
    """Say whether a run proves its file: Lean accepted the file, with permitted axioms only."""
    return bool(run["elaborated"]) and all(axiom in PERMITTED for axiom in run["axioms"])


# ---------------------------------------------------------------- the verdict of a step

Answer = tuple[Any, ...]
"""An answer of the verdict procedure: its name, and what it rests on.

The consistency of the premises is `("consistent", model)`, `("inconsistent", how)` or
`("unknown", why)`. The verdict is `("valid", how)`, `("trivial",)`, `("invalid", model)` or
`("unknown", why)`. `how` is `table` or `script`. `why` is `("modal",)`,
`("pending", exhausted)` or `("unproved", exhausted, stopped)`.
"""


@dataclass(frozen=True, slots=True)
class Result:
    """What the checks know of a step: the consistency of its premises, and its verdict."""

    consistency: Answer
    verdict: Answer


def script_of(
    runs: Mapping[str, Json], premises: Sequence[Form], conclusion: Form, *, exhausted: bool
) -> Answer:
    """Return what the run of the proof file of a step says: step 3c."""
    run = runs.get(proof_id(proof_file(premises, conclusion)))
    if run is None:
        return ("unknown", ("pending", exhausted))
    if proves(run):
        return ("valid", "script")
    return ("unknown", ("unproved", exhausted, bool(run["stopped"])))


def consistency_of(
    runs: Mapping[str, Json], premises: Sequence[Form], max_domain: int, budget: int
) -> Answer:
    """Return what the checks know of the consistency of some premises: step 2."""
    outcome, model = satisfy(premises, max_domain, budget)
    if model is not None:
        return ("consistent", model)
    if prop_valid(premises, FALSE):
        return ("inconsistent", "table")
    name, basis = script_of(runs, premises, FALSE, exhausted=outcome == "absent")
    return ("inconsistent", basis) if name == "valid" else ("unknown", basis)


def result_of(
    runs: Mapping[str, Json],
    premises: Sequence[Form],
    conclusion: Form,
    max_domain: int = MAX_DOMAIN,
    budget: int = BUDGET,
) -> Result:
    """Return what the checks know of the step with some premises and a conclusion.

    `runs` has the record of the run of each proof file that the server has,
    for the id of the file.
    """
    if any(is_modal(form) for form in [*premises, conclusion]):
        return Result(("unknown", ("modal",)), ("unknown", ("modal",)))
    consistency = consistency_of(runs, premises, max_domain, budget)
    if consistency[0] == "inconsistent":
        return Result(consistency, ("trivial",))
    if prop_valid(premises, conclusion):
        return Result(consistency, ("valid", "table"))
    outcome, model = countermodel(premises, conclusion, max_domain, budget)
    if model is not None:
        known = consistency if consistency[0] == "consistent" else ("consistent", model)
        return Result(known, ("invalid", model))
    exhausted = outcome == "absent"
    if consistency[0] == "unknown" and consistency[1][0] == "pending":
        return Result(consistency, ("unknown", ("pending", exhausted)))
    return Result(consistency, script_of(runs, premises, conclusion, exhausted=exhausted))


# ---------------------------------------------------------------- modal steps

FRAMES: dict[str, tuple[str, ...]] = {
    "K": (),
    "T": ("reflexive",),
    "S4": ("reflexive", "transitive"),
    "S5": ("reflexive", "symmetric", "transitive"),
    "KD45": ("serial", "transitive", "euclidean"),
}
"""The properties of the relation of accessibility for each frame condition."""


def property_form(name: str, pred: int) -> Form:
    """Return a property of a relation as a form about the predicate with the number `pred`."""

    def joins(first: int, second: int) -> Form:
        return ("atom", pred, (("var", first), ("var", second)))

    if name == "reflexive":
        return ("all", joins(0, 0))
    if name == "symmetric":
        return ("all", ("all", ("imp", joins(1, 0), joins(0, 1))))
    if name == "serial":
        return ("all", ("ex", joins(1, 0)))
    given = ("and", joins(2, 1), joins(1, 0) if name == "transitive" else joins(2, 0))
    result = joins(2, 0) if name == "transitive" else joins(1, 0)
    return ("all", ("all", ("all", ("imp", given, result))))


def is_modal_prop(form: Form) -> bool:
    """Say whether a form with numbers has letters, connectives and modal operators only."""
    if form[0] == "atom":
        return not form[2]
    if form[0] in ("eq", "all", "ex"):
        return False
    return all(is_modal_prop(part) for part in parts_of(form))


def modalities_of(form: Form) -> list[int]:
    """Return the numbers of the modalities of the modal operators of a form with numbers."""
    if form[0] in ("atom", "eq", "fls"):
        return []
    own: list[int] = [form[1]] if form[0] in MODAL else []
    return own + [number for part in parts_of(form) for number in modalities_of(part)]


def is_modal_step(premises: Sequence[Form], conclusion: Form) -> bool:
    """Say whether a step is a modal step that the checks read.

    A form of the step has a modal operator, and each form has letters,
    connectives and modal operators only.
    """
    forms = [conclusion, *premises]
    return any(is_modal(form) for form in forms) and all(is_modal_prop(form) for form in forms)


def at_world(base: int, form: Form, world: Form) -> Form:
    """Return a modal form as a form about the world of a term.

    A letter is a predicate of this world. The relation of the modality `m` is
    the predicate with the number `base + m`: `box` is about each world that
    the relation joins to this world, and `dia` about one such world. The body
    of a modal operator is about the world of the new variable.
    """
    kind = form[0]
    if kind == "atom":
        return ("atom", form[1], (world,))
    if kind == "fls":
        return FALSE
    if kind in MODAL:
        outer = ("var", world[1] + 1) if world[0] == "var" else world
        joined = ("atom", base + form[1], (outer, ("var", 0)))
        body = at_world(base, form[2], ("var", 0))
        return ("all", ("imp", joined, body)) if kind == "box" else ("ex", ("and", joined, body))
    return (kind, *(at_world(base, part, world) for part in form[1:]))


def frames_for(signature: Json, forms: Sequence[Form]) -> list[str]:
    """Return the frame condition of each modality of a signature for a step with some forms.

    A modality that the forms do not have has the condition `K`.
    """
    used = {number for form in forms for number in modalities_of(form)}
    declared: Json = signature.get("modals") or {}
    return [
        str(modality["frame"]) if index in used else "K"
        for index, modality in enumerate(declared.values())
    ]


def pose(signature: Json, premises: Sequence[Form], conclusion: Form) -> tuple[list[Form], Form]:
    """Return a step with forms of a signature as the checks read it.

    A modal step is a first-order step: each form is about the world of a
    constant after the constants of the signature, the relations of the
    modalities are predicates after the predicates of the signature, and the
    frame conditions of the modalities of the step are premises. A connective
    that is in no modal operator stays a connective of the form. Each other
    step is as it is.
    """
    if not is_modal_step(premises, conclusion):
        return list(premises), conclusion
    base = len(signature.get("preds") or {})
    here = len(signature.get("consts") or {})

    def closed(form: Form) -> Form:
        return at_world(base, form, ("const", here))

    axioms = [
        property_form(name, base + index)
        for index, frame in enumerate(frames_for(signature, [conclusion, *premises]))
        for name in FRAMES[frame]
    ]
    return [*axioms, *(closed(form) for form in premises)], closed(conclusion)


def need_of(
    runs: Mapping[str, Json],
    rest: Sequence[Form],
    conclusion: Form,
    max_domain: int = MAX_DOMAIN,
    budget: int = BUDGET,
) -> Answer:
    """Return what the checks know of the need for a premise of a valid step: step 4.

    `rest` has the other premises of the step. The answer is `("idle", how)`
    if they entail the conclusion, `("needed", model)` if a model makes them
    true and the conclusion false, or `("unknown", why)`.
    """
    if prop_valid(rest, conclusion):
        return ("idle", "table")
    outcome, model = countermodel(rest, conclusion, max_domain, budget)
    if model is not None:
        return ("needed", model)
    name, basis = script_of(runs, rest, conclusion, exhausted=outcome == "absent")
    return ("idle", basis) if name == "valid" else ("unknown", basis)


def awaits(
    premises: Sequence[Form], conclusion: Form, result: Result
) -> tuple[list[Form], Form] | None:
    """Return the proof file that a result waits for, as its premises and its conclusion."""
    for answer, goal in ((result.consistency, FALSE), (result.verdict, conclusion)):
        if answer[0] == "unknown" and answer[1][0] == "pending":
            return list(premises), goal
    return None
