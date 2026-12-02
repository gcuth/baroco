"""A model of the syntax layer, for the oracle.

This module reads CoNLL-U text and validates the annotation of a paragraph
against the words of the paragraph. It states in plain Python what
`Baroco/Wire/Conllu.lean` and `Baroco/Syntax/Wf.lean` must give. It knows no
record of a response: `oracle.py` makes the records from its results.
"""

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from typing import Any

UPOS = (
    "ADJ",
    "ADP",
    "ADV",
    "AUX",
    "CCONJ",
    "DET",
    "INTJ",
    "NOUN",
    "NUM",
    "PART",
    "PRON",
    "PROPN",
    "PUNCT",
    "SCONJ",
    "SYM",
    "VERB",
    "X",
)
"""The parts of speech of Universal Dependencies."""

UNIVERSAL = (
    "acl",
    "advcl",
    "advmod",
    "amod",
    "appos",
    "aux",
    "case",
    "cc",
    "ccomp",
    "clf",
    "compound",
    "conj",
    "cop",
    "csubj",
    "dep",
    "det",
    "discourse",
    "dislocated",
    "expl",
    "fixed",
    "flat",
    "goeswith",
    "iobj",
    "list",
    "mark",
    "nmod",
    "nsubj",
    "nummod",
    "obj",
    "obl",
    "orphan",
    "parataxis",
    "punct",
    "reparandum",
    "root",
    "vocative",
    "xcomp",
)
"""The universal relations of Universal Dependencies."""

SUBTYPES = (
    "acl:relcl",
    "advcl:relcl",
    "aux:pass",
    "cc:preconj",
    "compound:prt",
    "csubj:outer",
    "csubj:pass",
    "det:predet",
    "flat:foreign",
    "nmod:desc",
    "nmod:poss",
    "nmod:unmarked",
    "nsubj:outer",
    "nsubj:pass",
    "obl:agent",
    "obl:unmarked",
)
"""The relation subtypes of Universal Dependencies for English."""

COLUMNS = 10
"""The number of columns of a row."""

PAIR = 2
"""The number of parts of a range and of the id of an empty node."""

SPACE = " \t\r\n"
"""The characters of a blank line."""

TABLE_LIMIT = 1_000_000
"""The largest table of costs of the edit report."""

ESCAPE_LIMIT = 2
"""The words in each 100 words of a paragraph that can have the tag X or the relation dep."""

LONG_LIMIT = 60
"""The largest number of words of a sentence with a reliable annotation."""

COVER_RULE = "The rows cover each word of the paragraph, in order, once."
COVER_REPAIR = "Call words for the word table of the paragraph, and give one row to each word."
HEAD_REPAIR = "Correct the column HEAD of the row."
ROOT_REPAIR = "Correct the head or the relation."
ALT_REPAIR = "Correct the alternative in the column MISC, or remove it."
LABEL_REPAIR = "Correct the label of the row."
RELATION_RULE = (
    "Use a universal relation such as nsubj, obj or obl, or a subtype of English such as "
    "nsubj:pass."
)

Evidence = dict[str, Any]


@dataclass(frozen=True, slots=True)
class Alt:
    """A second analysis of a word."""

    head: int
    relation: str
    live: bool


@dataclass(frozen=True, slots=True)
class Row:
    """A row of a CoNLL-U text: one word of a sentence."""

    number: int
    """The id of the word in its sentence. The first word has the id 1."""
    form: str
    lemma: str
    upos: str
    feats: dict[str, str]
    head: int
    """The id of the head in the sentence, or 0 for the root."""
    deprel: str
    alts: tuple[Alt, ...]


@dataclass(frozen=True, slots=True)
class Range:
    """A range line: a token that is the words with the ids `first` to `last`."""

    first: int
    last: int


@dataclass(frozen=True, slots=True)
class LineFault:
    """A fault of the form of a line."""

    message: str


@dataclass(frozen=True, slots=True)
class Edit:
    """One difference between the words of a paragraph and the forms of the rows."""

    kind: str
    """`missing`: the word has no row. `extra`: a row before the word is the row of no word.
    `changed`: the row of the word has another form."""
    word: int
    form: str
    """The word of the paragraph. An edit of the kind `extra` has none."""
    got: str
    """The form of the row. An edit of the kind `missing` has none."""


@dataclass(frozen=True, slots=True)
class Fault:
    """A finding of the validation, before it has its record."""

    check: str
    severity: str
    span: tuple[int, int]
    message: str
    evidence: Evidence
    repair: str


@dataclass(frozen=True, slots=True)
class Word:
    """A row with its place in the paragraph and with its labels read."""

    word: int
    """The number of the word in the paragraph. The first word has the number 0."""
    form: str
    lemma: str
    upos: str
    feats: dict[str, str]
    head: int | None
    """The number of the head in the paragraph. The root of a sentence has no head."""
    relation: str
    """The relation that the label is read as."""
    subtype: str | None
    """The subtype of the label, if it is not in the list of subtypes."""
    alts: tuple[tuple[int | None, str], ...] = ()
    """The live alternatives of the word: for each, the number of the head in the paragraph,
    or `None` for the root, and the relation that the label is read as."""


# ---------------------------------------------------------------- CoNLL-U text


def natural(text: str) -> int | None:
    """Return the number that a text of ASCII digits writes, or `None`."""
    return int(text) if text.isascii() and text.isdigit() else None


def read_id(text: str) -> int | Range | LineFault:
    """Return what the column ID says: the id of a word, a range, or a fault."""
    number = natural(text)
    if number is not None:
        return number
    ends = [natural(part) for part in text.split("-")]
    if len(ends) == PAIR and ends[0] is not None and ends[1] is not None:
        return Range(ends[0], ends[1])
    parts = [natural(part) for part in text.split(".")]
    if len(ends) != PAIR and len(parts) == PAIR and None not in parts:
        return LineFault(
            f'The id "{text}" is the id of an empty node. An annotation has no empty nodes.'
        )
    return LineFault(
        f'The id "{text}" must be a number such as 3, or a range such as 3-4 for a token of '
        "two words."
    )


def read_feats(text: str) -> dict[str, str] | None:
    """Return the features of the column FEATS, or `None` if the column has not their form."""
    if text == "_":
        return {}
    feats: dict[str, str] = {}
    for item in text.split("|"):
        name, sign, value = item.partition("=")
        if not (name and sign and value) or name in feats:
            return None
        feats[name] = value
    return feats


def read_alts(misc: str) -> tuple[Alt, ...] | str:
    """Return the alternatives of the column MISC, or the first item that has not their form.

    An item that does not start with `Alt=` is not read.
    """
    alts: list[Alt] = []
    for item in misc.split("|"):
        if not item.startswith("Alt="):
            continue
        head, *rest = item.removeprefix("Alt=").split(":")
        number = natural(head)
        label = ":".join(rest[:-1])
        if number is None or not label or rest[-1] not in {"live", "remote"}:
            return item
        alts.append(Alt(number, label, rest[-1] == "live"))
    return tuple(alts)


def read_word(number: int, columns: Sequence[str]) -> Row | LineFault:
    """Return the row of the word with the id `number`, or the first fault of its columns."""
    _, form, lemma, upos, _, feats, head, deprel, _, misc = columns
    head_id, features, alts = natural(head), read_feats(feats), read_alts(misc)
    if not lemma:
        return LineFault("The column LEMMA is empty.")
    if head_id is None:
        return LineFault(
            f'The head "{head}" must be the id of a row of the sentence, or 0 for the root.'
        )
    if features is None:
        return LineFault(
            f'The column FEATS "{feats}" must be "_" or features with "|" between them, such '
            "as Tense=Past|VerbForm=Fin, each feature once."
        )
    if isinstance(alts, str):
        return LineFault(
            f'The alternative "{alts}" must have the form Alt=<head>:<relation>:<live|remote>.'
        )
    return Row(number, form, lemma, upos, features, head_id, deprel, alts)


def read_row(text: str) -> Row | Range | LineFault:
    """Return what a line with columns is: the row of a word, a range line, or a fault."""
    columns = text.split("\t")
    if len(columns) != COLUMNS:
        plural = "" if len(columns) == 1 else "s"
        return LineFault(
            f"The row has {len(columns)} column{plural}. A row has {COLUMNS} columns with a "
            "tab between each two of them, and no spaces in their place."
        )
    number = read_id(columns[0])
    if isinstance(number, LineFault):
        return number
    if not columns[1]:
        return LineFault("The column FORM is empty.")
    return read_word(number, columns) if isinstance(number, int) else number


def open_ranges(rows: int, ranges: Sequence[tuple[int, Range]]) -> list[tuple[int, str]]:
    """Return the faults at the end of a sentence of `rows` rows.

    `ranges` holds each range line of the sentence with the number of its
    line. A range whose last id has no row is a fault.
    """
    plural = "" if rows == 1 else "s"
    return [
        (
            line,
            (
                f"The range {found.first}-{found.last} ends at the id {found.last}, and the "
                f"sentence has {rows} row{plural}."
            ),
        )
        for line, found in ranges
        if found.last > rows
    ]


def place_fault(found: Row | Range, following: int) -> str | None:
    """Return the fault of the place of a row or of a range line in its sentence, if any.

    `following` is the next id of the sentence.
    """
    if isinstance(found, Row):
        if found.number != following:
            return (
                f"The row has the id {found.number}, and the next id of the sentence is "
                f"{following}."
            )
        return None
    name = f"The range {found.first}-{found.last}"
    if found.first != following:
        return f"{name} must start at the next id of the sentence, which is {following}."
    if found.last <= found.first:
        return f"{name} must end after its first id."
    return None


def read_conllu(text: str) -> tuple[list[list[Row]], list[tuple[int, str]]]:
    """Return the sentences of a CoNLL-U text, and its lines with a fault of the form.

    A fault is the number of its line and a message. The faults are in the
    order of the lines.
    """
    sentences: list[list[Row]] = []
    faults: list[tuple[int, str]] = []
    rows: list[Row] = []
    ranges: list[tuple[int, Range]] = []
    for line, raw in enumerate([*text.split("\n"), ""], 1):
        content = raw.removesuffix("\r")
        if not content.strip(SPACE):
            faults.extend(open_ranges(len(rows), ranges))
            sentences.extend([rows] if rows else [])
            rows, ranges = [], []
        elif not content.startswith("#"):
            found = read_row(content)
            fault = (
                found.message if isinstance(found, LineFault) else place_fault(found, len(rows) + 1)
            )
            if fault is not None:
                faults.append((line, fault))
            elif isinstance(found, Row):
                rows.append(found)
            elif isinstance(found, Range):
                ranges.append((line, found))
    return sentences, sorted(faults, key=lambda fault: fault[0])


def conllu_file(text: str) -> str:
    """Return the text of an annotation for a file.

    Each line ends with a line feed, and the text has no blank line at its end.
    """
    lines = [line.removesuffix("\r") for line in text.split("\n")]
    while lines and not lines[-1].strip(SPACE):
        lines.pop()
    return "".join(line + "\n" for line in lines)


# ---------------------------------------------------------------- the edit report


def common_start(first: Sequence[str], second: Sequence[str]) -> int:
    """Return the number of items that are equal at the start of two lists."""
    count = 0
    while count < min(len(first), len(second)) and first[count] == second[count]:
        count += 1
    return count


def cost_table(words: Sequence[str], forms: Sequence[str]) -> list[list[int]]:
    """Return the table of costs of an edit report.

    The item `[i][j]` is the smallest number of edits that makes the forms
    from `j` on from the words from `i` on.
    """
    table = [[0] * (len(forms) + 1) for _ in range(len(words) + 1)]
    for i in range(len(words), -1, -1):
        for j in range(len(forms), -1, -1):
            if i == len(words):
                table[i][j] = len(forms) - j
            elif j == len(forms):
                table[i][j] = len(words) - i
            else:
                changed = table[i + 1][j + 1] + (0 if words[i] == forms[j] else 1)
                table[i][j] = min(changed, table[i + 1][j] + 1, table[i][j + 1] + 1)
    return table


def edits(source: Sequence[str], got: Sequence[str], limit: int = TABLE_LIMIT) -> list[Edit]:
    """Return the edits that make the forms `got` from the words `source`.

    The list is one of the shortest lists of edits, in the order of the words.
    The items that are equal at the start and at the end of the two lists need
    no edit. Of two equally short lists, the report takes the list that leaves
    a word out or adds a form before it changes a word. If the table for the
    rest is larger than `limit`, the report has only the first difference.
    """
    start = common_start(source, got)
    ending = common_start(source[start:][::-1], got[start:][::-1])
    words = source[start : len(source) - ending]
    forms = got[start : len(got) - ending]
    if len(words) * len(forms) > limit:
        return [Edit("changed", start, words[0], forms[0])]
    table = cost_table(words, forms)
    found: list[Edit] = []
    i = j = 0
    while i < len(words) or j < len(forms):
        if i == len(words):
            found.append(Edit("extra", start + i, "", forms[j]))
            j += 1
        elif j == len(forms):
            found.append(Edit("missing", start + i, words[i], ""))
            i += 1
        elif words[i] == forms[j] and table[i][j] == table[i + 1][j + 1]:
            i, j = i + 1, j + 1
        elif table[i][j] == table[i + 1][j] + 1:
            found.append(Edit("missing", start + i, words[i], ""))
            i += 1
        elif table[i][j] == table[i][j + 1] + 1:
            found.append(Edit("extra", start + i, "", forms[j]))
            j += 1
        else:
            found.append(Edit("changed", start + i, words[i], forms[j]))
            i, j = i + 1, j + 1
    return found


# ---------------------------------------------------------------- the validation


def cover_fault(edit: Edit, count: int) -> Fault:
    """Return the finding for one edit. `count` is the number of words of the paragraph."""
    span = (edit.word, edit.word + 1)
    if edit.kind == "changed":
        message = (
            f'The row of this word has the form "{edit.got}", and the word is "{edit.form}". '
            "A row has the form of its word, character for character."
        )
        return Fault("SYN-ECHO", "error", span, message, {"got": edit.got}, COVER_REPAIR)
    if edit.kind == "missing":
        message = f"This word has no row. {COVER_RULE}"
        return Fault("SYN-COVER", "error", span, message, {"fault": "missing"}, COVER_REPAIR)
    if edit.word < count:
        message = (
            f'A row with the form "{edit.got}" is before this word, and the paragraph has no '
            f"such word there. {COVER_RULE}"
        )
        evidence = {"fault": "extra", "got": edit.got}
        return Fault("SYN-COVER", "error", span, message, evidence, COVER_REPAIR)
    message = (
        f'A row with the form "{edit.got}" is after the last word of the paragraph. {COVER_RULE}'
    )
    evidence = {"fault": "after", "got": edit.got}
    return Fault("SYN-COVER", "error", (count - 1, count), message, evidence, COVER_REPAIR)


def root_faults(first: int, rows: Sequence[Row]) -> list[Fault]:
    """Return the findings of `SYN-ROOT` for a sentence whose first word has the number `first`."""
    roots = [row for row in rows if row.head == 0]
    if not roots:
        message = "This sentence has no root. One row of a sentence has the head 0."
        span = (first, first + len(rows))
        return [Fault("SYN-ROOT", "error", span, message, {"fault": "none"}, HEAD_REPAIR)]
    return [
        Fault(
            "SYN-ROOT",
            "error",
            (first + row.number - 1, first + row.number),
            f'This word and the word "{roots[0].form}" before it have the head 0. A sentence '
            "has one root.",
            {"fault": "second"},
            HEAD_REPAIR,
        )
        for row in roots[1:]
    ]


def root_label_fault(whose: str, head: int, label: str) -> tuple[str, Evidence] | None:
    """Return the message and the evidence for a head 0 and a relation `root` that do not agree.

    A label that is no relation gives nothing: the check of the labels reports it.
    """
    if read_label(label) is None or (head == 0) == (label == "root"):
        return None
    if head == 0:
        message = (
            f'{whose} has the head 0, and its relation is "{label}". The root of a sentence has '
            "the relation root."
        )
        return message, {"fault": "relation", "label": label}
    message = (
        f"{whose} has the relation root, and its head is the id {head}. Only the root of a "
        "sentence has the relation root, and its head is 0."
    )
    return message, {"fault": "head", "head": head}


def root_label_faults(first: int, rows: Sequence[Row]) -> list[Fault]:
    """Return the findings of `SYN-ROOT` for the labels of the rows of a sentence.

    The head 0 and the relation `root` go together.
    """
    found: list[Fault] = []
    for row in rows:
        span = (first + row.number - 1, first + row.number)
        fault = root_label_fault("This word", row.head, row.deprel)
        if fault is not None:
            found.append(Fault("SYN-ROOT", "error", span, fault[0], fault[1], ROOT_REPAIR))
    return found


def ascent(rows: Sequence[Row], number: int) -> list[int]:
    """Return the ids on the way from the head of a row up.

    The way ends at the root and at an id that is no row of the sentence. It
    has as many ids as the sentence has rows, at most.
    """
    way: list[int] = []
    for _ in rows:
        head = rows[number - 1].head
        if head == 0 or head > len(rows):
            break
        way.append(head)
        number = head
    return way


def head_fault(row: Row, count: int, whose: str, head: int) -> tuple[str, Evidence] | None:
    """Return the message and the evidence for a head that is no row or the row itself."""
    if head > count:
        message = (
            f"The head of {whose} is the id {head}, and its sentence has the ids 1 to {count}."
        )
        return message, {"fault": "outside", "head": head}
    if head == row.number:
        return f"The head of {whose} is the word itself.", {"fault": "self"}
    return None


def cycle_faults(first: int, rows: Sequence[Row]) -> list[Fault]:
    """Return the findings of `SYN-CYCLE` for a sentence whose first word has the number `first`."""
    found: list[Fault] = []
    for row in rows:
        span = (first + row.number - 1, first + row.number)
        way = ascent(rows, row.number)
        before = way[: way.index(row.number)] if row.number in way else way
        own = head_fault(row, len(rows), "this word", row.head)
        if own is None and row.number in way and all(member >= row.number for member in before):
            forms = [f'"{rows[member - 1].form}"' for member in [row.number, *before]]
            message = (
                f"This word is in a cycle of heads: {', '.join(forms)}. The heads of a sentence "
                "make a tree with one root."
            )
            own = message, {"fault": "cycle", "words": forms}
        if own is not None:
            found.append(Fault("SYN-CYCLE", "error", span, own[0], own[1], HEAD_REPAIR))
    return found


def alt_fault(rows: Sequence[Row], row: Row, alt: Alt) -> tuple[str, str, Evidence, str] | None:
    """Return the check, the message, the evidence and the repair for a fault of an alternative.

    An alternative gives one other head to one word. With this head in the
    place of the head of the word, the heads of the sentence still make a
    tree with one root. An alternative gives one fault at most.
    """
    with_alt = "With an alternative of this word in the place of its head, "
    one_head = "An alternative gives one other head to one word."
    head = head_fault(row, len(rows), "an alternative of this word", alt.head)
    if head is not None:
        return "SYN-CYCLE", head[0], head[1], HEAD_REPAIR
    if alt.head == 0 and row.head != 0:
        message = f"{with_alt}the sentence has two roots. {one_head}"
        return "SYN-ROOT", message, {"fault": "alt-second"}, ALT_REPAIR
    if alt.head != 0 and row.head == 0:
        message = f"{with_alt}the sentence has no root. {one_head}"
        return "SYN-ROOT", message, {"fault": "alt-none"}, ALT_REPAIR
    label = root_label_fault("An alternative of this word", alt.head, alt.relation)
    if label is not None:
        return "SYN-ROOT", label[0], label[1], ROOT_REPAIR
    if alt.head != 0 and row.number in ascent(rows, alt.head):
        message = (
            f"{with_alt}the word is in a cycle of heads: the word with the id {alt.head} is "
            "below this word."
        )
        return "SYN-CYCLE", message, {"fault": "alt-cycle", "head": alt.head}, ALT_REPAIR
    return None


def alt_faults(first: int, rows: Sequence[Row]) -> list[Fault]:
    """Return the findings for the alternatives of the rows of a sentence."""
    found: list[Fault] = []
    for row in rows:
        span = (first + row.number - 1, first + row.number)
        for alt in row.alts:
            fault = alt_fault(rows, row, alt)
            if fault is not None:
                found.append(Fault(fault[0], "error", span, fault[1], fault[2], fault[3]))
    return found


def read_label(label: str) -> tuple[str, str | None] | None:
    """Return the relation that a label is read as, and its subtype if that is not in the list.

    A label that is no relation gives `None`.
    """
    if label in UNIVERSAL or label in SUBTYPES:
        return label, None
    base, colon, subtype = label.partition(":")
    if colon and subtype and base in UNIVERSAL:
        return base, subtype
    return None


def label_fault(word: int, row: Row) -> Fault | None:
    """Return the finding of `SYN-LABEL` for the first label of a row that is in no list."""
    span = (word, word + 1)
    if row.upos not in UPOS:
        message = (
            f'The part of speech "{row.upos}" is not one of the 17 tags of Universal '
            f"Dependencies: {', '.join(UPOS)}."
        )
        evidence = {"column": "UPOS", "label": row.upos}
        return Fault("SYN-LABEL", "error", span, message, evidence, LABEL_REPAIR)
    if read_label(row.deprel) is None:
        message = (
            f'The relation "{row.deprel}" is not a relation of Universal Dependencies. '
            f"{RELATION_RULE}"
        )
        evidence = {"column": "DEPREL", "label": row.deprel}
        return Fault("SYN-LABEL", "error", span, message, evidence, LABEL_REPAIR)
    for alt in row.alts:
        if read_label(alt.relation) is None:
            message = (
                f'The relation "{alt.relation}" of an alternative is not a relation of '
                f"Universal Dependencies. {RELATION_RULE}"
            )
            evidence = {"column": "MISC", "label": alt.relation}
            return Fault("SYN-LABEL", "error", span, message, evidence, LABEL_REPAIR)
    return None


def subtype_notes(words: Sequence[Word]) -> list[Fault]:
    """Return the notes of `SYN-LABEL`: one for each subtype that is not in the list."""
    return [
        Fault(
            "SYN-LABEL",
            "note",
            (word.word, word.word + 1),
            f'The subtype "{word.subtype}" of the relation "{word.relation}" is not in the list '
            f'of subtypes. The checks read the relation as "{word.relation}".',
            {"column": "DEPREL", "subtype": word.subtype},
            "Use a subtype of the list, or the relation with no subtype.",
        )
        for word in words
        if word.subtype is not None
    ]


def missing_feature(word: Word) -> tuple[str, str, str] | None:
    """Return the feature that the row of a verb must have and does not have.

    The result is the kind of the word, the name of the feature and its
    values. A verb or an auxiliary has the feature `VerbForm`. A finite verb
    has the feature `Tense`, but not in the imperative mood.
    """
    if word.upos not in {"VERB", "AUX"}:
        return None
    if "VerbForm" not in word.feats:
        kind = "verb" if word.upos == "VERB" else "auxiliary"
        return kind, "VerbForm", "Fin, Inf, Part and Ger"
    finite = word.upos == "VERB" and word.feats["VerbForm"] == "Fin"
    if finite and "Tense" not in word.feats and word.feats.get("Mood") != "Imp":
        return "finite verb", "Tense", "Past and Pres"
    return None


def feat_faults(words: Sequence[Word]) -> list[Fault]:
    """Return the findings of `SYN-FEAT`."""
    found: list[Fault] = []
    for word in words:
        missing = missing_feature(word)
        if missing is not None:
            kind, feature, values = missing
            message = (
                f"The row of this {kind} has no feature {feature}. The values of this feature "
                f"are {values}."
            )
            repair = "Add the feature to the column FEATS of the row."
            span = (word.word, word.word + 1)
            found.append(Fault("SYN-FEAT", "warn", span, message, {"feature": feature}, repair))
    return found


def punct_faults(words: Sequence[Word]) -> list[Fault]:
    """Return the findings of `SYN-PUNCT`: a punctuation mark that is the head of a word."""
    found: list[Fault] = []
    for word in words:
        dependents = [
            other.form for other in words if other.head == word.word and other.upos != "PUNCT"
        ]
        if word.upos == "PUNCT" and dependents:
            message = (
                f'This punctuation mark is the head of the word "{dependents[0]}". Only a '
                "punctuation mark can have a punctuation mark as its head."
            )
            evidence = {"dependent": dependents[0]}
            repair = "Give the word a different head."
            span = (word.word, word.word + 1)
            found.append(Fault("SYN-PUNCT", "warn", span, message, evidence, repair))
    return found


def escape_faults(words: Sequence[Word]) -> list[Fault]:
    """Return the finding of `SYN-ESCAPE`, if the paragraph has too many escape labels."""
    escaped = [word for word in words if word.upos == "X" or word.relation == "dep"]
    if len(escaped) * 100 <= ESCAPE_LIMIT * len(words):
        return []
    message = (
        f"Words of this paragraph with the tag X or the relation dep: {len(escaped)} of "
        f"{len(words)}. That is more than {ESCAPE_LIMIT} in 100. Such a label gives no analysis "
        "of its word."
    )
    evidence = {"words": len(escaped), "of": len(words)}
    repair = "Give each of these words its part of speech and its relation."
    span = (escaped[0].word, escaped[0].word + 1)
    return [Fault("SYN-ESCAPE", "warn", span, message, evidence, repair)]


def is_below(words: Sequence[Word], above: int, word: int) -> bool:
    """Say whether the word `above` is on the way from the word `word` to its root."""
    for _ in words:
        head = words[word].head
        if head is None:
            return False
        if head == above:
            return True
        word = head
    return False


def crossing_faults(words: Sequence[Word]) -> list[Fault]:
    """Return the findings of `SYN-NONPROJ`.

    A word has a crossing arc if a word between it and its head is not below
    that head.
    """
    found: list[Fault] = []
    for word in words:
        if word.head is None:
            continue
        low, high = min(word.word, word.head), max(word.word, word.head)
        outside = [
            other for other in words[low + 1 : high] if not is_below(words, word.head, other.word)
        ]
        if outside:
            message = (
                f'The word "{outside[0].form}" is between this word and its head, but it is not '
                "below that head in the tree. Such a crossing arc is rare in English."
            )
            evidence = {"between": outside[0].form}
            repair = "Make sure that the head of this word is correct."
            span = (word.word, word.word + 1)
            found.append(Fault("SYN-NONPROJ", "note", span, message, evidence, repair))
    return found


def long_faults(
    forms: Sequence[str], spans: Sequence[tuple[int, int]], lexical: Callable[[str], bool]
) -> list[Fault]:
    """Return the findings of `SYN-LONG`: a sentence of more words than the limit.

    `spans` holds the words of each sentence, and `lexical` says whether a
    form is a word for the word count: a punctuation mark is not.
    """
    found: list[Fault] = []
    for start, stop in spans:
        count = sum(1 for form in forms[start:stop] if lexical(form))
        if count > LONG_LIMIT:
            message = (
                f"This sentence has {count} words. The annotation of a sentence of more than "
                f"{LONG_LIMIT} words is less reliable."
            )
            repair = "Divide the sentence in the text, or examine its annotation with more care."
            found.append(
                Fault("SYN-LONG", "note", (start, stop), message, {"words": count}, repair)
            )
    return found


def placed(first: int, row: Row) -> Word:
    """Return a row of a sentence whose first word has the number `first`, with its place.

    The labels of the row must be in the lists.
    """
    label = read_label(row.deprel)
    if label is None:
        message = f'"{row.deprel}" is not a relation.'
        raise ValueError(message)
    head = None if row.head == 0 else first + row.head - 1
    number = first + row.number - 1
    alts = tuple(
        (None if alt.head == 0 else first + alt.head - 1, read[0])
        for alt in row.alts
        if alt.live
        for read in [read_label(alt.relation)]
        if read is not None
    )
    return Word(number, row.form, row.lemma, row.upos, row.feats, head, label[0], label[1], alts)


def validate(
    forms: Sequence[str], sentences: Sequence[Sequence[Row]], lexical: Callable[[str], bool]
) -> tuple[list[Fault], bool]:
    """Return the findings of the validation of an annotation, and whether it is accepted.

    `forms` are the words of the paragraph. The checks of the forms of the
    rows run first: if the forms are not the words of the paragraph, no other
    check runs. An annotation with an error of the heads, of the alternatives
    or of the labels has only its errors. An accepted annotation has its
    warnings and its notes.
    """
    found = edits(forms, [row.form for sentence in sentences for row in sentence])
    if found:
        return [cover_fault(edit, len(forms)) for edit in found], False
    firsts = [
        sum(len(sentence) for sentence in sentences[:index]) for index in range(len(sentences))
    ]
    located = list(zip(firsts, sentences, strict=True))
    errors = [
        fault
        for first, rows in located
        for fault in root_faults(first, rows) + root_label_faults(first, rows)
    ]
    errors += [
        fault
        for first, rows in located
        for fault in cycle_faults(first, rows) + alt_faults(first, rows)
    ]
    labels = [label_fault(first + row.number - 1, row) for first, rows in located for row in rows]
    errors += [fault for fault in labels if fault is not None]
    if errors:
        return errors, False
    words = [placed(first, row) for first, rows in located for row in rows]
    spans = [(first, first + len(rows)) for first, rows in located]
    remarks = (
        subtype_notes(words)
        + feat_faults(words)
        + punct_faults(words)
        + escape_faults(words)
        + crossing_faults(words)
        + long_faults(forms, spans, lexical)
    )
    return remarks, True


# ---------------------------------------------------------------- the views

CLAUSAL = ("ccomp", "xcomp", "advcl", "acl", "csubj", "parataxis")
"""The relations that make a predicate the head of a clause, whatever its head is."""

PHRASE = ("det", "amod", "nummod", "clf", "compound", "flat", "nmod")
"""The relations of the dependents of a noun that are in its noun phrase."""


def base(relation: str) -> str:
    """Return the universal relation of a relation: the relation with no subtype."""
    return relation.partition(":")[0]


def typed(sentences: Sequence[Sequence[Row]]) -> list[Word]:
    """Return the rows of an annotation with no error, each with its place in the paragraph."""
    firsts = [
        sum(len(sentence) for sentence in sentences[:index]) for index in range(len(sentences))
    ]
    return [
        placed(first, row) for first, rows in zip(firsts, sentences, strict=True) for row in rows
    ]


def children(words: Sequence[Word], word: int) -> list[Word]:
    """Return the dependents of a word, in the order of the words."""
    return [other for other in words if other.head == word]


def subtree(words: Sequence[Word], word: int) -> list[Word]:
    """Return a word and each word below it, in the order of the words."""
    return [other for other in words if other.word == word or is_below(words, word, other.word)]


def span_of(found: Sequence[Word]) -> tuple[int, int]:
    """Return the span from the first to the last of some words."""
    numbers = [word.word for word in found]
    return min(numbers), max(numbers) + 1


def is_predicate(words: Sequence[Word], word: Word) -> bool:
    """Say whether a word is a verb, or a word with a copula."""
    copula = any(child.relation == "cop" for child in children(words, word.word))
    return word.upos in {"VERB", "AUX"} or copula


def is_clause_head(words: Sequence[Word], word: Word) -> bool:
    """Say whether a word is the head of a clause.

    The head of a clause is a predicate that is the root of its sentence, or
    that has a relation of a clause, or that is a conjunct of the head of a
    clause.
    """
    if not is_predicate(words, word):
        return False
    if word.head is None or base(word.relation) in CLAUSAL:
        return True
    return word.relation == "conj" and is_clause_head(words, words[word.head])


def own_subject(words: Sequence[Word], clause: Word) -> Word | None:
    """Return the subject of a clause among the dependents of its head.

    A subject of an outer clause comes after each other subject.
    """
    subjects = [
        child
        for child in children(words, clause.word)
        if base(child.relation) in {"nsubj", "csubj"}
    ]
    inner = [child for child in subjects if not child.relation.endswith(":outer")]
    chosen = inner or subjects
    return chosen[0] if chosen else None


def subject_of(words: Sequence[Word], clause: Word) -> Word | None:
    """Return the subject of a clause, which can be the subject of another clause.

    A conjunct has the subject of the clause before it. An open complement
    has the object of the clause that governs it, or the subject of that
    clause if it has no object.
    """
    own = own_subject(words, clause)
    if own is not None or clause.head is None:
        return own
    governor = words[clause.head]
    if clause.relation == "conj":
        return subject_of(words, governor)
    if clause.relation == "xcomp":
        objects = [
            child for child in children(words, governor.word) if child.relation in {"obj", "iobj"}
        ]
        return objects[0] if objects else subject_of(words, governor)
    return None


def noun_phrase(words: Sequence[Word], head: Word) -> list[Word]:
    """Return the words of the noun phrase of a head, in the order of the words.

    The phrase is the head, and the subtree of each dependent with one of the
    relations `PHRASE`.
    """
    inside = [child for child in children(words, head.word) if base(child.relation) in PHRASE]
    return [
        word
        for word in words
        if word.word == head.word
        or any(
            child.word == word.word or is_below(words, child.word, word.word) for child in inside
        )
    ]
