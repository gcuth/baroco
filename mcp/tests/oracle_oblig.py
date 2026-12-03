"""The obligations of a paragraph, derived a second time in plain Python.

The model does not read a source. It reads a view of a paragraph that the
caller makes: the keys of the words, the sentences, and the typed rows of the
syntax annotation in force. So the model has the rules of the specification,
section 8, and no rule about tokens or about sentences.

A sentence with a word raises a `UNIT`, and a `QUEST` too if it ends in a
question mark. In a paragraph with rows, the head of each clause raises a
`UNIT` at its word, and a sentence whose first word is such a head raises no
`UNIT` of its own. A trigger of the lexicon raises an obligation of its kind
where its forms match the words. A narrow trigger raises one only where the
row of its first word has one of its parts of speech; each other place of it
is a silent place.
"""

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any

from tests import oracle_syntax as syntax

Json = dict[str, Any]

Trigger = tuple[str, Json]
"""A trigger: its text, and its properties."""

KINDS = ("UNIT", "REF", "CONN", "ATTR", "STANCE", "QUEST", "PROM", "BACK", "MODAL", "QUANT")
"""The kinds of this build, in the order of the specification."""

TRIGGER_KINDS = ("REF", "CONN", "ATTR", "STANCE", "PROM", "BACK", "MODAL", "QUANT")
"""The kinds that a trigger of the lexicon raises."""

ANSWER_TYPES = {
    "UNIT": "units",
    "REF": "reference",
    "CONN": "relation",
    "ATTR": "attribution",
    "STANCE": "support",
    "QUEST": "question",
    "PROM": "promise",
    "BACK": "pointer",
    "MODAL": "modality",
    "QUANT": "quantity",
}

SENTENCE_QUESTIONS = {
    "UNIT": "What does this sentence say, with what force, and who says it?",
    "QUEST": "Is this a real question, and where does the text answer it?",
}
CLAUSE_QUESTION = 'What does the clause with the head "{}" say, with what force, and who says it?'
TRIGGER_QUESTIONS = {
    "REF": 'What does "{}" refer to?',
    "CONN": 'Which relation does "{}" signal, and between which units?',
    "ATTR": (
        'Whose view does "{}" introduce, how far does the view extend, and does the author '
        "endorse it?"
    ),
    "STANCE": 'What in the text supports the claim that "{}" marks?',
    "PROM": 'What does "{}" promise, and where does the text deliver it?',
    "BACK": 'What does "{}" point at?',
    "MODAL": 'Which kind of modality does "{}" have?',
    "QUANT": 'How many does "{}" say, and of which things?',
}

SUBJECT_QUESTION = 'How many "{}" does the clause speak of?'
"""The question of a bare plural subject, with its word."""

ANY_WORD = "*"
"""The form of a trigger that is any one word with a letter or a digit."""


@dataclass(frozen=True, slots=True)
class Sentence:
    """A sentence of a paragraph."""

    start: int
    """The number of its first word."""
    stop: int
    """The number of the word after its last word."""
    words: int
    """The number of its words with a letter or a digit."""
    asks: bool
    """Whether it ends in a question mark."""


@dataclass(frozen=True, slots=True)
class Para:
    """What the obligations of a paragraph depend on."""

    id: str
    keys: Sequence[str]
    """The key of each word: the form as a lexicon writes it."""
    lexical: Sequence[bool]
    """For each word, whether it has a letter or a digit."""
    sentences: Sequence[Sentence]
    """The sentences in force: those of the annotation, or the provisional ones."""
    quote: Callable[[int, int], str]
    """The text of the words from one number up to another, cut from the source."""
    rows: Sequence[syntax.Word] | None = None
    """The typed rows of the syntax annotation in force, if the paragraph has one."""


def record(para: Para, kind: str, span: tuple[int, int], source: str, trigger: str = "") -> Json:
    """Return the record of an obligation of a kind at some words of a paragraph."""
    if source == "trigger":
        question = TRIGGER_QUESTIONS[kind].format(para.quote(*span))
    elif source == "subject":
        question = SUBJECT_QUESTION.format(para.quote(*span))
    elif source == "clause":
        question = CLAUSE_QUESTION.format(para.quote(*span))
    else:
        question = SENTENCE_QUESTIONS[kind]
    found: Json = {
        "id": f"O:{para.id}:{kind}:{span[0]}",
        "kind": kind,
        "para": para.id,
        "span": list(span),
        "question": question,
        "answer_type": ANSWER_TYPES[kind],
        "source": source,
    }
    return found | ({"trigger": trigger} if source == "trigger" else {})


def of_sentences(para: Para) -> list[Json]:
    """Return the obligations that the sentences and the clauses of a paragraph raise."""
    rows = para.rows or []
    heads = [row.word for row in rows if syntax.is_clause_head(rows, row)]
    found: list[Json] = []
    for sentence in para.sentences:
        span = (sentence.start, sentence.stop)
        if sentence.words == 0:
            continue
        if sentence.start not in heads:
            found.append(record(para, "UNIT", span, "sentence"))
        if sentence.asks:
            found.append(record(para, "QUEST", span, "sentence"))
    return found + [record(para, "UNIT", (head, head + 1), "clause") for head in heads]


def bare_plural_subjects(rows: Sequence[syntax.Word]) -> list[int]:
    """Return the words that are bare plural subjects of clauses in the present tense.

    Such a word is a common noun with the feature `Number=Plur` and the
    relation of a subject, with no determiner, no numeral and no possessor
    below it. Its head, or a copula or an auxiliary of its head, has the
    feature `Tense=Pres`.
    """
    found: list[int] = []
    for row in rows:
        if row.head is None or row.upos != "NOUN" or syntax.base(row.relation) != "nsubj":
            continue
        below = syntax.children(rows, row.word)
        is_bare = row.feats.get("Number") == "Plur" and not any(
            syntax.base(other.relation) in {"det", "nummod"} or other.relation == "nmod:poss"
            for other in below
        )
        verbs = [rows[row.head]] + [
            other
            for other in syntax.children(rows, row.head)
            if syntax.base(other.relation) in {"cop", "aux"}
        ]
        if is_bare and any(verb.feats.get("Tense") == "Pres" for verb in verbs):
            found.append(row.word)
    return found


def of_subjects(para: Para, taken: Sequence[int]) -> list[Json]:
    """Return the obligations that the bare plural subjects of a paragraph raise.

    `taken` has the first words of the obligations of the kind `QUANT` that
    the triggers raise. A subject with such a word at its place or directly
    below it raises nothing: it has the question of the trigger.
    """
    rows = para.rows or []
    return [
        record(para, "QUANT", (word, word + 1), "subject")
        for word in bare_plural_subjects(rows)
        if word not in taken
        and not any(other.word in taken for other in syntax.children(rows, word))
    ]


def starts_at(para: Para, place: int, forms: Sequence[str]) -> bool:
    """Say whether the forms of a trigger match the words of a paragraph from a place."""
    if place + len(forms) > len(para.keys):
        return False
    return all(
        para.lexical[place + step] if form == ANY_WORD else para.keys[place + step] == form
        for step, form in enumerate(forms)
    )


def places(para: Para, triggers: Sequence[Trigger]) -> list[tuple[int, int, Trigger]]:
    """Return the places where the triggers of one kind match the words of a paragraph.

    At a word, the trigger with the most forms wins; of two such triggers,
    the first one. No trigger starts inside the words of a match.
    """
    found: list[tuple[int, int, Trigger]] = []
    place = 0
    while place < len(para.keys):
        matching = [item for item in triggers if starts_at(para, place, item[0].split(" "))]
        if not matching:
            place += 1
            continue
        best = max(matching, key=lambda item: len(item[0].split(" ")))
        length = len(best[0].split(" "))
        found.append((place, place + length, best))
        place += length
    return found


def raises(para: Para, place: int, properties: Json) -> bool:
    """Say whether a trigger with some properties raises an obligation at a word.

    A narrow trigger raises one only if the row of the word has one of its
    parts of speech.
    """
    if "narrow" not in properties:
        return True
    return para.rows is not None and para.rows[place].upos in properties["narrow"]


def raised(
    para: Para, triggers: Mapping[str, Sequence[Trigger]]
) -> tuple[list[Json], list[tuple[str, str]]]:
    """Return the obligations of a paragraph, and its silent places.

    The obligations are in the order of their first words, and at one word in
    the order of the kinds. A silent place is the kind and the text of a
    narrow trigger that raised nothing; the places are in the order of the
    words too.
    """
    found = of_sentences(para)
    silent: list[tuple[int, str, str]] = []
    for kind in TRIGGER_KINDS:
        for start, stop, (text, properties) in places(para, triggers.get(kind, [])):
            if raises(para, start, properties):
                found.append(record(para, kind, (start, stop), "trigger", text))
            else:
                silent.append((start, kind, text))
    found += of_subjects(para, [item["span"][0] for item in found if item["kind"] == "QUANT"])
    found.sort(key=lambda item: (item["span"][0], KINDS.index(item["kind"])))
    silent.sort(key=lambda item: (item[0], TRIGGER_KINDS.index(item[1])))
    return found, [(kind, text) for _, kind, text in silent]


def silent_counts(silent: Sequence[tuple[str, str]]) -> list[Json]:
    """Return the number of silent places of each trigger, in the order of its first place."""
    return [
        {"kind": kind, "trigger": text, "count": silent.count((kind, text))}
        for kind, text in dict.fromkeys(silent)
    ]


def kinds_text(found: Sequence[Json]) -> str:
    """Return the numbers of some obligations by kind, for each kind that has one."""
    numbers = [(kind, sum(1 for item in found if item["kind"] == kind)) for kind in KINDS]
    return ", ".join(f"{kind} {number}" for kind, number in numbers if number)


def count_line(found: Sequence[Json]) -> str:
    """Return the line that counts some obligations, in all and for each kind that has one."""
    return f"Obligations: {len(found)} ({kinds_text(found)})." if found else "Obligations: 0."


def line(item: Json) -> str:
    """Return the line of text for an obligation: its id, its words and its question."""
    start, stop = item["span"]
    return f"{item['id']} [{start}, {stop}) {item['question']}"


def silent_line(counts: Sequence[Json]) -> str:
    """Return the line that counts the silent places, in all and for each narrow trigger."""
    named = ", ".join(f"{item['kind']} {item['trigger']} {item['count']}" for item in counts)
    total = sum(item["count"] for item in counts)
    return f"Places where a narrow form raised no obligation: {total}" + (
        f" ({named})." if counts else "."
    )


def kind_counts(found: Sequence[Json]) -> dict[str, int]:
    """Return the number of the obligations of each kind."""
    return {kind: sum(1 for item in found if item["kind"] == kind) for kind in KINDS}
