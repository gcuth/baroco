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

A sentence with two scope-bearing items or more raises a `SCOPE`, unless each
of its items is weak. An item is a place where forms of the kinds `SCOPE`,
`MODAL` and `QUANT` match the words, with the most words. It is weak if each
form that raises an obligation there is weak.

A negation with a correction form after it raises a `NEGC`. The two are forms
of the kind `NEGC`, and no other form of the kind is between them. The
correction form is in the sentence of the negation, or it is the first word
of the next sentence.

The first use of a technical term in a document raises a `TERM`. The term of
a word is the key of its lemma, if the paragraph has rows and the lexicon
gives this key the register `technical`. If not, it is the key of the word.
A term with senses in the lexicon raises a `TERM` at each use.
"""

from collections.abc import Callable, Collection, Mapping, Sequence
from dataclasses import dataclass
from itertools import pairwise
from typing import Any

from tests import oracle_syntax as syntax

Json = dict[str, Any]

Trigger = tuple[str, Json]
"""A trigger: its text, and its properties."""

KINDS = (
    "UNIT",
    "REF",
    "CONN",
    "ATTR",
    "STANCE",
    "QUEST",
    "PROM",
    "BACK",
    "SCOPE",
    "MODAL",
    "QUANT",
    "NEGC",
    "TERM",
    "DEF",
    "CMP",
    "EX",
    "QUOTE",
    "CITE",
    "RANGE",
)
"""The kinds of this build, in the order of the specification. The kind `RANGE` is the last
one: the specification does not have it."""

LEXICON_KINDS = (
    "REF",
    "CONN",
    "ATTR",
    "STANCE",
    "PROM",
    "BACK",
    "SCOPE",
    "MODAL",
    "QUANT",
    "NEGC",
    "CMP",
    "EX",
    "RANGE",
)
"""The kinds with forms in the lexicon."""

TRIGGER_KINDS = ("REF", "CONN", "ATTR", "STANCE", "PROM", "BACK", "MODAL", "QUANT", "EX")
"""The kinds that a trigger of the lexicon raises at each place where it matches."""

SCOPE_KINDS = ("SCOPE", "MODAL", "QUANT")
"""The kinds whose forms are scope-bearing (the specification, appendix B)."""

ANSWER_TYPES = {
    "UNIT": "units",
    "REF": "reference",
    "CONN": "relation",
    "ATTR": "attribution",
    "STANCE": "support",
    "QUEST": "question",
    "PROM": "promise",
    "BACK": "pointer",
    "SCOPE": "order",
    "MODAL": "modality",
    "QUANT": "quantity",
    "NEGC": "denial",
    "TERM": "sense",
    "DEF": "definiteness",
    "CMP": "standard",
    "EX": "instance",
    "QUOTE": "source",
    "CITE": "claim",
    "RANGE": "scale",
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
    "EX": 'Which general claim does "{}" give an example of?',
}

SUBJECT_QUESTION = 'How many "{}" does the clause speak of?'
"""The question of a bare plural subject, with its word."""

SCOPE_QUESTION = "Which takes scope over which: {}?"
"""The question of a sentence with scope-bearing items, with the list of its items."""

NEGC_QUESTION = "Was the claim that the text denies with {} put forward, and where?"
"""The question of a denial, with the names of its negation and of its correction form."""

DEF_QUESTION = 'What makes "{}" definite?'
"""The question of a definite noun phrase with no earlier mention, with its words."""

CMP_QUESTION = 'What does "{}" compare with?'
"""The question of a comparative with no end form after it, with its words."""

QUOTE_QUESTION = "Who is quoted here?"
"""The question of a quotation."""

CITE_QUESTION = "Which claim of the text has the support of {}?"
"""The question of a sentence with citations, with the names of its citations."""

RANGE_QUESTION = 'Which scale joins the two ends of the range in "{}"?'
"""The question of a range, with the words from its start form to its end form."""

TERM_QUESTION = 'In which sense does the text use the term "{}"?'
"""The question of the first use of a technical term, with its word."""

SENSES_QUESTION = 'In which sense does the text use the term "{}": {}?'
"""The question of a use of a term with senses, with its word and the ids of the senses."""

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
    lemmas: Sequence[str] | None = None
    """The key of the lemma of each word, if the paragraph has rows."""
    quoted: Sequence[tuple[int, int]] = ()
    """The words of each quotation of the paragraph."""
    cited: Sequence[tuple[int, str]] = ()
    """The citations of the paragraph, in text order: for each one, the number of its
    sentence and its first key."""


def fields(para: Para, kind: str, span: tuple[int, int], source: str, question: str) -> Json:
    """Return the fields that the record of each obligation has."""
    return {
        "id": f"O:{para.id}:{kind}:{span[0]}",
        "kind": kind,
        "para": para.id,
        "span": list(span),
        "question": question,
        "answer_type": ANSWER_TYPES[kind],
        "source": source,
    }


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
    found = fields(para, kind, span, source, question)
    return found | ({"trigger": trigger} if source == "trigger" else {})


def scope_record(para: Para, span: tuple[int, int], items: Sequence[tuple[int, int]]) -> Json:
    """Return the record of the obligation of the kind `SCOPE` of a sentence.

    `items` are the words of its scope-bearing items. The question names each
    item: its words, and the number of its first word.
    """
    named = [f'"{para.quote(start, stop)}" ({start})' for start, stop in items]
    question = SCOPE_QUESTION.format(", ".join(named))
    return fields(para, "SCOPE", span, "sentence", question) | {
        "items": [list(item) for item in items]
    }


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


def of_scopes(
    para: Para, triggers: Mapping[str, Sequence[Trigger]]
) -> tuple[list[Json], list[tuple[int, str, str]]]:
    """Return the obligations of the kind `SCOPE` of a paragraph, and their silent places.

    At a word, the forms of the three scope-bearing kinds that match with the
    most words are one match, and no match starts inside another. A match is
    an item if one of its forms raises an obligation at the word. A match
    that is no item is a silent place of its first form of the kind `SCOPE`.
    """
    forms = [(kind, item) for kind in SCOPE_KINDS for item in triggers.get(kind, [])]
    items: list[tuple[int, int, bool]] = []
    silent: list[tuple[int, str, str]] = []
    place = 0
    while place < len(para.keys):
        matching = [
            (kind, item) for kind, item in forms if starts_at(para, place, item[0].split(" "))
        ]
        if not matching:
            place += 1
            continue
        length = max(len(item[0].split(" ")) for _, item in matching)
        longest = [(kind, item) for kind, item in matching if len(item[0].split(" ")) == length]
        raising = [item for _, item in longest if raises(para, place, item[1])]
        quiet = [item[0] for kind, item in longest if kind == "SCOPE"]
        if raising:
            is_weak = all(item[1].get("weak") is True for item in raising)
            items.append((place, place + length, is_weak))
        elif quiet:
            silent.append((place, "SCOPE", quiet[0]))
        place += length
    found: list[Json] = []
    for sentence in para.sentences:
        own = [item for item in items if sentence.start <= item[0] < sentence.stop]
        if len(own) > 1 and not all(is_weak for _, _, is_weak in own):
            spans = [(start, stop) for start, stop, _ in own]
            found.append(scope_record(para, (sentence.start, sentence.stop), spans))
    return found, silent


def of_denials(
    para: Para, triggers: Mapping[str, Sequence[Trigger]]
) -> tuple[list[Json], list[tuple[int, str, str]]]:
    """Return the obligations of the kind `NEGC` of a paragraph, and their silent places.

    The forms of the kind are negations and correction forms. A negation
    raises an obligation if the next form of the kind in the text is a
    correction form, in its sentence or at the first word of the next
    sentence. The obligation has the words from the negation to the
    correction form, and its trigger is the negation.
    """
    forms: list[tuple[int, int, str, bool]] = []
    silent: list[tuple[int, str, str]] = []
    for start, stop, (text, properties) in places(para, triggers.get("NEGC", [])):
        if raises(para, start, properties):
            forms.append((start, stop, text, properties.get("correction") is True))
        else:
            silent.append((start, "NEGC", text))

    def number_of(word: int) -> int:
        """Return the number of the sentence of a word, or -1 for a word of no sentence."""
        numbers = [
            number
            for number, sentence in enumerate(para.sentences)
            if sentence.start <= word < sentence.stop
        ]
        return numbers[0] if numbers else -1

    found: list[Json] = []
    for (start, stop, text, corrects), (other, end, _, follows) in pairwise(forms):
        first, second = number_of(start), number_of(other)
        opens = second == first + 1 and para.sentences[second].start == other
        if corrects or not follows or first < 0 or second < 0 or not (first == second or opens):
            continue
        named = f'"{para.quote(start, stop)}", before "{para.quote(other, end)}",'
        question = NEGC_QUESTION.format(named)
        found.append(fields(para, "NEGC", (start, end), "trigger", question) | {"trigger": text})
    return found, silent


def of_ranges(
    para: Para, triggers: Mapping[str, Sequence[Trigger]]
) -> tuple[list[Json], list[tuple[int, str, str]]]:
    """Return the obligations of the kind `RANGE` of a paragraph, and their silent places.

    The forms of the kind are start forms and end forms. A start form raises
    an obligation if the next form of the kind in the text is an end form in
    its sentence. The obligation has the words from the start form to the end
    form, and its trigger is the start form.
    """
    forms: list[tuple[int, int, str, bool]] = []
    silent: list[tuple[int, str, str]] = []
    for start, stop, (text, properties) in places(para, triggers.get("RANGE", [])):
        if raises(para, start, properties):
            forms.append((start, stop, text, properties.get("end") is True))
        else:
            silent.append((start, "RANGE", text))
    found: list[Json] = []
    for (start, _, text, ends), (other, end, _, closes) in pairwise(forms):
        together = any(
            sentence.start <= start and other < sentence.stop for sentence in para.sentences
        )
        if closes and not ends and together:
            question = RANGE_QUESTION.format(para.quote(start, end))
            found.append(
                fields(para, "RANGE", (start, end), "trigger", question) | {"trigger": text}
            )
    return found, silent


def of_comparatives(
    para: Para, triggers: Mapping[str, Sequence[Trigger]]
) -> tuple[list[Json], list[tuple[int, str, str]]]:
    """Return the obligations of the kind `CMP` of a paragraph, and their silent places.

    The forms of the kind are comparatives and end forms. A word with the
    feature `Degree=Cmp` in the syntax annotation is a comparative too, if no
    form of the kind matches its word. A comparative raises an obligation
    unless the next of these places in the text is an end form in its
    sentence.
    """
    forms: list[tuple[int, int, str | None, bool]] = []
    silent: list[tuple[int, str, str]] = []
    for start, stop, (text, properties) in places(para, triggers.get("CMP", [])):
        if raises(para, start, properties):
            forms.append((start, stop, text, properties.get("end") is True))
        else:
            silent.append((start, "CMP", text))
    matched = {word for start, stop, _, _ in forms for word in range(start, stop)}
    forms += [
        (row.word, row.word + 1, None, False)
        for row in para.rows or []
        if row.feats.get("Degree") == "Cmp" and row.word not in matched
    ]
    forms.sort(key=lambda form: form[0])
    found: list[Json] = []
    for index, (first, last, trigger, ends) in enumerate(forms):
        following = forms[index + 1] if index + 1 < len(forms) else None
        has_standard = (
            following is not None
            and following[3]
            and any(
                sentence.start <= first and following[0] < sentence.stop
                for sentence in para.sentences
            )
        )
        if ends or has_standard:
            continue
        question = CMP_QUESTION.format(para.quote(first, last))
        if trigger is None:
            found.append(fields(para, "CMP", (first, last), "comparative", question))
        else:
            found.append(
                fields(para, "CMP", (first, last), "trigger", question) | {"trigger": trigger}
            )
    return found, silent


def of_quotations(para: Para) -> list[Json]:
    """Return the obligations of the kind `QUOTE` of a paragraph: each quotation with a word."""
    return [
        fields(para, "QUOTE", (start, stop), "quotation", QUOTE_QUESTION)
        for start, stop in para.quoted
        if start < stop
    ]


def citation_names(keys: Sequence[str]) -> str:
    """Return some citations as text for a question: the first key of each one."""
    names = [f"@{key}" for key in keys]
    if len(names) == 1:
        return f"the citation {names[0]}"
    return f"the citations {', '.join(names[:-1])} and {names[-1]}"


def of_citations(para: Para) -> list[Json]:
    """Return the obligations of the kind `CITE` of a paragraph.

    A sentence with one citation or more raises one obligation at its words,
    and the question names the citations.
    """
    found: list[Json] = []
    for number, sentence in enumerate(para.sentences):
        keys = [key for place, key in para.cited if place == number]
        if keys:
            question = CITE_QUESTION.format(citation_names(keys))
            span = (sentence.start, sentence.stop)
            found.append(fields(para, "CITE", span, "citation", question))
    return found


def of_definites(para: Para, heard: Collection[str]) -> list[Json]:
    """Return the obligations of the kind `DEF` of a paragraph with a syntax annotation.

    A common noun that is not plural, with the determiner `the` before it
    among its dependents, raises an obligation if no earlier word mentions
    it. `heard` has the keys of the words of the paragraphs before this one.
    A word mentions the noun if its key is the key of the form of the noun,
    or the key of its lemma. The obligation has the words from the determiner
    to the noun.
    """
    rows = para.rows or []
    lemmas = para.lemmas or []
    found: list[Json] = []
    for row in rows:
        if row.upos != "NOUN" or row.feats.get("Number") == "Plur":
            continue
        determiners = [
            other.word
            for other in syntax.children(rows, row.word)
            if syntax.base(other.relation) == "det"
            and other.word < row.word
            and lemmas[other.word] == "the"
        ]
        if not determiners:
            continue
        before = {*heard, *para.keys[: determiners[0]]}
        if para.keys[row.word] in before or lemmas[row.word] in before:
            continue
        span = (determiners[0], row.word + 1)
        question = DEF_QUESTION.format(para.quote(*span))
        found.append(fields(para, "DEF", span, "phrase", question))
    return found


def of_terms(
    para: Para,
    technical: Collection[str],
    known: Sequence[str],
    senses: Mapping[str, Sequence[str]] | None = None,
) -> tuple[list[Json], list[str]]:
    """Return the obligations of the kind `TERM` of a paragraph, and the terms used so far.

    `technical` has the words with the register `technical`, and `known` has
    the terms that the paragraphs before this one use. The first use of each
    other term raises an obligation. `senses` has the ids of the senses of
    each word that the lexicon gives senses to: each use of such a term
    raises an obligation, and its question names the senses. The result has
    the terms that the document uses to the end of this paragraph.
    """
    found: list[Json] = []
    seen = list(known)
    for number, form in enumerate(para.keys):
        lemma = para.lemmas[number] if para.lemmas is not None else None
        term = lemma if lemma in technical else form if form in technical else None
        own = list((senses or {}).get(term or "", []))
        if term is None or (term in seen and not own):
            continue
        if term not in seen:
            seen.append(term)
        span = (number, number + 1)
        quote = para.quote(*span)
        named = " or ".join([", ".join(own[:-1]), own[-1]] if len(own) > 1 else own)
        question = SENSES_QUESTION.format(quote, named) if own else TERM_QUESTION.format(quote)
        more = {"term": term} | ({"senses": own} if own else {})
        found.append(fields(para, "TERM", span, "term", question) | more)
    return found, seen


def raised_at(
    para: Para, triggers: Mapping[str, Sequence[Trigger]], terms: Sequence[Json] = ()
) -> tuple[list[Json], list[tuple[int, str, str]]]:
    """Return the obligations of a paragraph, and its silent places with their first words.

    `terms` are the obligations of the kinds `TERM` and `DEF` of the
    paragraph: the first use of a term and the first mention of a noun are
    facts about the document, so the caller gives them (`of_terms`,
    `of_definites`).

    The obligations are in the order of their first words, and at one word in
    the order of the kinds. A silent place is the first word, the kind and the
    text of a narrow trigger that raised nothing; the places are in the order
    of the words too.
    """
    found = [*of_sentences(para), *terms, *of_quotations(para), *of_citations(para)]
    silent: list[tuple[int, str, str]] = []
    for kind in TRIGGER_KINDS:
        for start, stop, (text, properties) in places(para, triggers.get(kind, [])):
            if raises(para, start, properties):
                found.append(record(para, kind, (start, stop), "trigger", text))
            else:
                silent.append((start, kind, text))
    found += of_subjects(para, [item["span"][0] for item in found if item["kind"] == "QUANT"])
    pairs = (
        of_scopes(para, triggers),
        of_denials(para, triggers),
        of_ranges(para, triggers),
        of_comparatives(para, triggers),
    )
    for more, quiet in pairs:
        found += more
        silent += quiet
    found.sort(key=lambda item: (item["span"][0], KINDS.index(item["kind"])))
    silent.sort(key=lambda item: (item[0], KINDS.index(item[1])))
    return found, silent


def raised(
    para: Para, triggers: Mapping[str, Sequence[Trigger]], terms: Sequence[Json] = ()
) -> tuple[list[Json], list[tuple[str, str]]]:
    """Return the obligations of a paragraph, and its silent places.

    A silent place is the kind and the text of a narrow trigger that raised
    nothing (`raised_at`).
    """
    found, silent = raised_at(para, triggers, terms)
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
