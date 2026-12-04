"""An independent model of the language of the forms: the parser of a form.

The model follows the specification, section 11.3, and not the Lean source.
`parse` gives the form of a text for a signature, or raises the fault of the
text with the number of its character. The form is a tree of tuples, which
the model of the checks reads for the symbols of the form.
"""

import re
from collections.abc import Sequence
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
terms, and a term is `("var", index)` or `("const", symbol)`."""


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
            _, word, _ = self.take()
            if self.peek("mark", "["):
                if not self.peek("name", at=1):
                    self.unexpected("the name of a modality", 1)
                if not self.peek("mark", "]", 2):
                    self.unexpected("a closing square bracket", 2)
                del self.tokens[:3]
            return (word, self.unary(scope))
        return self.atom(scope)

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
            for inner in part[1:]:
                read(inner)

    read(form)
    return list(dict.fromkeys(found))
