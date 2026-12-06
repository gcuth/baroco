"""An independent description of expected responses, for the golden fixtures.

The functions here state in plain Python what the executable must give for
simple texts: texts with no markup, where a regular expression finds the
tokens. A golden fixture that this module describes is not a copy of the
output of the executable. A test checks that the fixture files are the
responses that this module gives.

To write the fixture files again, run `uv run python -m tests.oracle` in the
directory `mcp`.
"""

import hashlib
import itertools
import json
import re
import unicodedata
from collections.abc import Callable, Collection, Mapping, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from pathlib import Path
from typing import Any, cast

from tests import oracle_diff as compare
from tests import oracle_intent as intent
from tests import oracle_logic as logic
from tests import oracle_oblig as oblig
from tests import oracle_reading as reading
from tests import oracle_state as rstate
from tests import oracle_syntax as syntax
from tests import oracle_valid as valid

Json = dict[str, Any]
Splits = dict[str, dict[int, tuple[str, ...]]]


@dataclass(frozen=True, slots=True)
class Draft:
    """A source of the cases."""

    source: str
    paras: list[str]
    """The texts of the paragraphs of the source, in order."""
    splits: Splits
    """For each paragraph, the words of each token that is more than one word."""


@dataclass(frozen=True, slots=True)
class Version:
    """A version of a document of the cases, as the workspace has it."""

    handle: str
    record: Json
    """The record of layer L0."""
    paras: list[str]
    """The texts of the blocks of text, in order."""


@dataclass(frozen=True, slots=True)
class Shape:
    """The Markdown structure of a source, stated by hand.

    The oracle does not read Markdown. For a source with Markdown, a case
    states what the segmenter must find.
    """

    kinds: dict[str, str]
    """The kind of each block of text that is not a paragraph, by its id."""
    levels: dict[str, int]
    """The level of each heading."""
    spans: dict[str, list[Json]]
    """The typed spans of each block of text, as the record of layer L0 has them: the
    markers of the block and the inline spans, with byte offsets from the start of the block."""
    others: list[tuple[str, str, str]]
    """The blocks with no text for annotation, in source order: the kind, the text, and the
    name of a construct that the segmenter does not read."""


MARKDOWN: dict[str, Shape] = {}
"""The structure of each source of the cases that has Markdown, by the text of the source."""
BLOCK_KINDS: dict[str, str] = {}
BLOCK_LEVELS: dict[str, int] = {}
"""The level of each heading of the cases, by the SHA-256 of its text."""
BLOCK_SPANS: dict[str, list[Json]] = {}
BLOCK_TEXTS: dict[str, str] = {}
"""The text of each block of text of the cases that has spans, by its SHA-256."""
"""The typed spans of each block of text of the cases that has spans, by the SHA-256 of its text."""
"""The kind of each block of text of the cases that is not a paragraph, by the SHA-256 of the
text of the block. A rule about paragraphs reads the kind of a block here."""
PLAIN = Shape({}, {}, {}, [])
"""The structure of a source with no Markdown: each block is a paragraph."""
EMPHASIS = {"emph": "emphasis", "strong": "strong emphasis"}
"""The types of span that are emphasis, each with its name in the reason of a hit."""
BLOCK_NAMES = {"item": "a list item", "para": "a paragraph"}
"""The kinds of block that a rule about emphasis reads, each with its name in a reason."""
NFC_NEVER = {"\u1f79"}
"""The characters of the cases that a text in NFC does not have: the Greek letter omicron
with the accent oxia. NFC has the letter with the accent tonos in its place."""
NFC_REPAIR = (
    "Convert the text to Unicode NFC. The checks read each character as it is, "
    "so a word that is not in NFC does not match its entry in the lexicon."
)
NFC_MAYBE = {"\u0301"}
"""The characters of the cases that can combine with the character before them: the
combining acute accent."""
STILL_THERE = "The next version of the text still has the finding."
"""The reason of the decision that opens a finding again."""
FIRST_LINE = 40
"""The largest number of characters of the first line of a construct in a finding."""
WAIVER_FORM = "<!-- baroco: allow <rule-id> because <reason> -->"
WAIVER_WORDS = 4
"""A waiver has more words than this: `baroco:`, `allow`, a rule, `because` and a reason."""
INSIDE = "inside"
"""The place of a comment that is inside a block of text."""
MALFORMED = "malformed"
"""What a comment says that starts with `baroco:` and has not the form of a waiver."""
SCHEMA = "baroco/0.1"
GOLDEN = Path(__file__).resolve().parents[2] / "fixtures" / "golden"
WORD_CHAR = r"(?:[^\W_]|[\u0300-\u036f])"
"""A letter, a digit, or a combining mark: such a mark is a part of its word."""
JOINER = r"(?:['\u2019\u2010\u2011-]|(?<=[0-9])[.,](?=[0-9]))"
"""A character that joins two runs of word characters into one token: an apostrophe or a
hyphen, and a full stop or a comma between two digits."""
TOKEN = re.compile(rf"{WORD_CHAR}+(?:{JOINER}{WORD_CHAR}+)*|-+|\.+|[^\w\s]|_")
"""A token (the specification, section 7.2): a run of letters and digits with its joiners, a
run of `-`, a run of `.`, or one other character that is no whitespace."""
LEXICAL = re.compile(r"[^\W_]")
"""A letter or a digit. A word with none is a punctuation mark."""
LOWER = str.maketrans({chr(code): chr(code + 32) for code in range(ord("A"), ord("Z") + 1)})
"""The ASCII capital letters, each with its small letter."""
JOINERS = str.maketrans({"\u2019": "'", "\u2010": "-", "\u2011": "-"})
"""The apostrophe and the hyphens that a word can have, each with the character of a key."""
HIDDEN = ("\u00a0", "\u2010", "\u2011", "\u0301", "\u1f79")
"""The no-break space, the hyphen and the non-breaking hyphen: a fixture file escapes them."""
FORM_RULE = (
    'a form in lower case with no space and no "/", and with "\'" for each apostrophe and '
    '"-" for each hyphen in a word'
)
MEMBER_RULE = f'{FORM_RULE}, or a lemma and a part of speech such as "leverage/VERB"'
PACK_NAMES = '"tropes", "clarity", "format", "estimative" or "scholarly"'
LAYER_FIELDS = ("reader", "sentences", "rows")
"""The fields that the record of the words of a paragraph gets for an annotation in force."""

FINDING_LIMIT = 30
LINE_FAULT_LIMIT = 10
"""The number of lines with a fault of the form that a rejection of `syntax_put` names."""
SEVERITIES = ("error", "warn", "note")
VERSION = "{{version}}"
"""In a fixture file, this text stands for the version of the executable."""
SHOWN = ("id", "pack", "title", "severity", "budget")
"""The fields of a rule of the catalogue that a response has."""
LAYERS = ("words", "syntax", "reading", "markdown", "sources")
LEXICON_DOCUMENTS = ("base", "triggers", "house", "local")
"""The lexicon documents of a request, in the order in which they merge."""
KIND_NAMES = (
    '"UNIT", "REF", "CONN", "ATTR", "STANCE", "QUEST", "PROM", "BACK", "SCOPE", "MODAL", "QUANT", '
    '"NEGC", "TERM", "DEF", "CMP", "EX", "QUOTE", "CITE" or "RANGE"'
)
PACKET_WORDS = 500
"""The number of words of the blind packet for a request that names no paragraph."""
PACKET_SHOWS = {"words": ("text", "words"), "syntax": ("text", "words", "syntax")}
"""What a blind packet of each level shows to its reader."""
SEEN = ("text", "words", "syntax", "intent", "readings", "findings", "versions", "files")
"""Each thing that a reader can have seen, in the order of the specification."""
READ_BLIND = (GOLDEN.parents[1] / "kit" / "protocols" / "read-blind.md").read_text(encoding="utf-8")
"""The protocol text of a blind reader."""
PACKS = ("tropes", "clarity", "format", "estimative", "scholarly")
"""The packs, in the order of the specification."""
PACK_OF = {"W": "tropes", "S": "tropes", "P": "tropes", "T": "tropes", "C": "tropes"} | {
    "F": "format",
    "E": "estimative",
    "Q": "scholarly",
}
"""The pack of a rule, by the letter of its id, for the rules that are not in `clarity`."""
CLARITY_FROM = {"S": 10, "P": 4}
"""The first number of the rules of the pack `clarity`, for each of its two letters."""
CITATION_KEY = re.compile(r"@[A-Za-z0-9_:.-]*")
"""A citation key: `@` and the characters of the key."""
LOCATOR = re.compile(r"[0-9\u00a7\u00b6]")
"""A mark of a locator: a digit, a section sign or a paragraph sign."""
END_MARKS = (".", "?", "!")
"""The marks that end a sentence in the texts of the cases."""
SHORT_SENTENCE = 8
EFFECT_WORDS = 4
CLOSING_SENTENCES = 3
"""The smallest number of sentences of a paragraph whose last sentence is a closing sentence."""
RESTATED_LIMIT = 3
"""The largest number of units that assert one proposition in the body of a text with no hit."""
ANALOGY_RUN = 3
"""The smallest number of analogies in a row that is a hit."""
SCALE_COLUMNS = ("estimative-first", "estimative-second")
"""The classes with the two columns of terms of the estimative scale."""
SHARED_RUN = 5
"""The number of words of a run that two paragraphs can share."""
REPEATED_RUN = 12
"""The smallest number of words of a repeated run that is duplicated text."""
RHYTHM_SENTENCES = 12
"""The smallest number of sentences for a judgement of the rhythm of a document."""
FLAT_RHYTHM = Fraction(35, 100)
"""The rhythm is flat when the coefficient of variation of the sentence lengths is under this."""
"""The largest number of words of a sentence that is short for effect."""
"""The largest number of words of a short sentence."""
REPEATS = 3
"""The smallest number of sentences or paragraphs in a row that make a repeated pattern."""
LONG_QUOTE = 12
"""The largest number of words of a quote that a line of text shows whole."""
WORK_GAP = 3
TRIAD = 3
"""The number of conjuncts of a triad."""
PASSIVE = {"nsubj:pass", "csubj:pass", "aux:pass"}
"""The relations of the dependents that make a clause passive."""
LATE_SUBJECT = 12
"""The smallest number of words before the subject of a sentence that makes the subject late."""
STACKED_ASIDES = 35
"""The smallest number of words of a sentence with stacked asides."""
ASIDES = {"parataxis", "appos"}
"""The relations of a parenthetical."""
NOUN_STACK = 3
"""The smallest number of nouns in a row that is a noun stack."""
RELATIVE_CLAUSES = {"acl:relcl", "advcl:relcl"}
"""The relations of a relative clause."""
EXTENSIONS = {"obj", "iobj", "ccomp", "xcomp", "obl", "advcl", "advmod", "nmod", "csubj", "dep"}
"""The relations of the dependents that extend a relative clause past its subject and its verb."""
SHORT_CLAIM = 6
"""The largest number of words of a short claim."""
MODIFIERS = {"amod", "compound"}
"""The relations of a modifier before a noun."""
NOMINAL_ENDINGS = (
    *("tion", "sion", "ment", "ance", "ence", "ancy", "ency"),
    *("ity", "ure", "al", "ing", "sis", "age"),
)
"""The endings of a noun that looks like a nominalisation."""
NOMINAL_STEM = 3
"""The smallest number of characters before the ending of such a noun."""
"""The largest number of words between a form of `do` and `work`."""
Hit = tuple[int, int, int, str]
"""A hit of a rule: the number of the paragraph, the span of words, and the reason."""
Detector = Callable[[list[Json], Json], list[Hit]]
FINDING_SEVERITY = {"ban": "error", "warn": "warn", "note": "note"}


def sha(text: str) -> str:
    """Return the SHA-256 of a text."""
    return hashlib.sha256(text.encode()).hexdigest()


def plural(count: int, noun: str) -> str:
    """Return a number and a noun, such as `1 word` or `3 words`."""
    return f"{count} {noun}" + ("" if count == 1 else "s")


def key(form: str) -> str:
    """Return the key of a form: the form as a lexicon writes it.

    The key has ASCII letters in lower case, the typewriter apostrophe for
    the right single quotation mark, and the hyphen-minus for each other
    hyphen. A letter outside ASCII keeps its case. A form of one character
    keeps its character: a mark that stands alone is not a part of a word.
    """
    lowered = form.translate(LOWER)
    return lowered if len(form) == 1 else lowered.translate(JOINERS)


def lexicon_of(**classes: list[str]) -> Json:
    """Return the field `lexicon` of a request: a base document with the classes given."""
    return {"base": {"schema": SCHEMA, "cls": classes}}


def marker(start: int, end: int) -> Json:
    """Return the span of a marker of a block."""
    return {"type": "marker", "start": start, "end": end}


def inline(kind: str, start: int, end: int) -> Json:
    """Return an inline span of a kind that is not a link."""
    return {"type": kind, "start": start, "end": end}


def link(start: int, end: int, text_end: int) -> Json:
    """Return the span of a link whose text ends at the byte `text_end`."""
    return {"type": "link", "start": start, "end": end, "text_end": text_end}


def hidden_bytes(span: Json) -> list[tuple[int, int]]:
    """Return the stretches of bytes of a span that are not text.

    For emphasis, strong emphasis and a link, these are the delimiters. For
    each other kind, it is the whole span.
    """
    start, end = span["start"], span["end"]
    delimiters = {"emph": 1, "strong": 2}
    if span["type"] in delimiters:
        width = delimiters[span["type"]]
        return [(start, start + width), (end - width, end)]
    if span["type"] == "link":
        return [(start, start + 1), (span["text_end"], end)]
    return [(start, end)]


def words_record(
    para: str, text: str, split: dict[int, tuple[str, ...]], spans: Sequence[Json] = ()
) -> Json:
    """Return the record of layer L1.

    `split` maps the number of a token to its words. `spans` are the typed
    spans of the block: a stretch of the text that is markup is no token.
    """
    marks = [stretch for span in spans for stretch in hidden_bytes(span)]
    tokens: list[Json] = []
    words: list[Json] = []
    for match in TOKEN.finditer(text):
        start = len(text[: match.start()].encode())
        number = len(tokens)
        end = start + len(match.group().encode())
        if any(first <= start and end <= after for first, after in marks):
            continue
        tokens.append({"i": number, "form": match.group(), "start": start, "end": end})
        first = len(words)
        words.extend(
            {"w": first + place, "tok": number, "form": form}
            for place, form in enumerate(split.get(number, (match.group(),)))
        )
    return {"schema": SCHEMA, "para": para, "sha": sha(text), "tokens": tokens, "words": words}


def with_markdown(source: str, paras: list[str], shape: Shape) -> None:
    """State the Markdown structure of a source of the cases. `paras` are its blocks of text."""
    MARKDOWN[source] = shape
    for number, text in enumerate(paras, 1):
        para = f"p{number:02d}"
        if para in shape.kinds:
            BLOCK_KINDS[sha(text)] = shape.kinds[para]
        if para in shape.spans:
            BLOCK_SPANS[sha(text)] = shape.spans[para]
            BLOCK_TEXTS[sha(text)] = text
        if para in shape.levels:
            BLOCK_LEVELS[sha(text)] = shape.levels[para]


def is_paragraph(record: Json) -> bool:
    """Say whether a block of text is a paragraph, and not a heading or a list item."""
    return record["sha"] not in BLOCK_KINDS


def quoted_spans(record: Json) -> list[tuple[int, int]]:
    """Return the quoted words of a block of text: for each quotation, the span of its words.

    The words between two double quotation marks are quoted, and so is each
    word of a block quotation. A mark with no partner quotes nothing.
    """
    if BLOCK_KINDS.get(record["sha"]) == "quote":
        return [(0, len(record["words"]))]
    spans: list[tuple[int, int]] = []
    opened: int | None = None
    for word in record["words"]:
        if opened is None:
            opened = word["w"] if word["form"] in {'"', "\u201c"} else None
        elif word["form"] in {'"', "\u201d"}:
            spans.append((opened + 1, word["w"]))
            opened = None
    return spans


def other_blocks(source: str) -> list[Json]:
    """Return the blocks of a source with no text for annotation, in source order.

    Each block is as the record of layer L0 has it.
    """
    raw, offset = source.encode(), 0
    blocks: list[Json] = []
    for kind, text, what in MARKDOWN.get(source, PLAIN).others:
        start = raw.index(text.encode(), offset)
        offset = start + len(text.encode())
        named = {"what": what} if kind == "unsupported" else {}
        blocks.append({"kind": kind, "start": start, "end": offset} | named)
    return blocks


def layers(
    source: str,
    paras: list[str],
    splits: Splits,
    ids: Sequence[str] = (),
    last: str | None = None,
) -> tuple[Json, list[Json]]:
    """Return the record of layer L0 and the records of layer L1 of a source.

    `paras` are the texts of the blocks of text of the source, in order. Each
    of them is a paragraph, if `MARKDOWN` does not give the source a structure.

    `ids` are the ids of the blocks of a later version of a document, and
    `last` is its last id. With no ids, the blocks have the ids of a first
    version: `p01`, `p02`, and so on. The splits and the structure of a source
    name a block by its place: `p02` is the second block of text.
    """
    shape = MARKDOWN.get(source, PLAIN)
    raw, offset = source.encode(), 0
    blocks: list[Json] = []
    records: list[Json] = []
    for number, text in enumerate(paras, 1):
        start = raw.index(text.encode(), offset)
        offset = start + len(text.encode())
        place = f"p{number:02d}"
        para = ids[number - 1] if ids else place
        spans = shape.spans.get(place, [])
        level = {"level": shape.levels[place]} if place in shape.levels else {}
        kind = shape.kinds.get(place, "para")
        blocks.append(
            {"kind": kind, "id": para, "start": start, "end": offset, "spans": spans} | level
        )
        records.append(words_record(para, text, splits.get(place, {}), spans))
    in_order = sorted(blocks + other_blocks(source), key=lambda block: block["start"])
    record = {
        "schema": SCHEMA,
        "sha": sha(source),
        "last_id": last or f"p{len(paras):02d}",
        "blocks": in_order,
    }
    return record, records


def first_line(text: str) -> str:
    """Return the first line of a text, cut after 40 characters."""
    line = text.split("\n", maxsplit=1)[0]
    return line if len(line) <= FIRST_LINE else line[:FIRST_LINE] + "..."


def nfc_fault(source: str) -> tuple[str, int, str] | None:
    """Return what the quick check for Unicode NFC finds in a source, if it finds a fault.

    The result is `no` or `maybe`, with the byte offset and the character of
    the first fault. The check is that of Unicode Standard Annex #15. The
    oracle states by hand which characters of the cases have a fault, and it
    compares its result with the normalization of Python.
    """
    last, possible, offset = 0, None, 0
    for char in source:
        order = unicodedata.combining(char)
        if (order and order < last) or char in NFC_NEVER:
            assert not unicodedata.is_normalized("NFC", source)
            return ("no", offset, char)
        if char in NFC_MAYBE and possible is None:
            possible = ("maybe", offset, char)
        last, offset = order, offset + len(char.encode())
    assert possible is not None or unicodedata.is_normalized("NFC", source)
    return possible


def nfc_findings(source: str) -> list[Json]:
    """Return the finding about a source that is not in Unicode NFC, or possibly not in it."""
    fault = nfc_fault(source)
    if fault is None:
        return []
    result, offset, char = fault
    name = f"U+{ord(char):04X}"
    evidence = {"result": result, "character": name}
    messages = {
        "no": (
            "The text is not in Unicode NFC. The first fault is the character "
            f"{name} at the byte {offset}."
        ),
        "maybe": (
            f"The text is possibly not in Unicode NFC. The character {name} at the byte "
            f"{offset} can combine with the character before it."
        ),
    }
    return [
        {
            "key": finding_key("SRC-NFC", {}, evidence),
            "check": "SRC-NFC",
            "severity": "note",
            "message": messages[result],
            "evidence": evidence,
            "repairs": [NFC_REPAIR],
            "readers": [],
            "flags": [],
            "blame": "open",
            "status": "open",
        }
    ]


def source_findings(source: str) -> list[Json]:
    """Return the findings about a source.

    The finding about Unicode NFC is first. Then each construct that the
    segmenter skips gives a finding. The evidence has no byte offset, so the
    key of a finding does not change when the text before the construct
    changes.
    """
    found: list[Json] = nfc_findings(source)
    seen: list[tuple[str, str]] = []
    shape = MARKDOWN.get(source, PLAIN)
    for block, (_, text, what) in zip(other_blocks(source), shape.others, strict=True):
        if block["kind"] != "unsupported":
            continue
        first = first_line(text)
        seen.append((what, first))
        evidence = {"what": what, "first": first, "occurrence": seen.count((what, first))}
        found.append(
            {
                "key": finding_key("SRC-UNSUPPORTED", {}, evidence),
                "check": "SRC-UNSUPPORTED",
                "severity": "warn",
                "message": (
                    f"The source has {what} at the bytes {block['start']} to {block['end']}: "
                    f'"{first}". The checks do not read it.'
                ),
                "evidence": evidence,
                "repairs": ["Write the content as text, if the checks must read it."],
                "readers": [],
                "flags": [],
                "blame": "open",
                "status": "open",
            }
        )
    return found


def directive(comment: str) -> tuple[str, str] | str | None:
    """Return what an HTML comment says to the checker.

    The result is the rule and the reason of a waiver; `MALFORMED` for a
    comment that starts with `baroco:` and is no waiver; `None` for a comment
    that is not for the checker.
    """
    inner = re.search(r"<!--(.*?)-->", comment, re.DOTALL)
    words = inner.group(1).split() if inner else []
    if words[:1] != ["baroco:"]:
        return None
    is_waiver = len(words) > WAIVER_WORDS and (words[1], words[3]) == ("allow", "because")
    return (words[2], " ".join(words[4:])) if is_waiver else MALFORMED


def source_comments(
    source: str, paras: list[str], ids: Sequence[str] = ()
) -> list[tuple[str, int, int, str | None]]:
    """Return the comments of a source in source order: the text, the bytes and the place.

    The place of a comment on lines of its own is the id of the next block of
    text, or `None` when no block of text follows. The place of a comment
    inside a block of text is `INSIDE`. `ids` are the ids of the blocks of a
    later version.
    """
    alone = [text for _, text, _ in MARKDOWN.get(source, PLAIN).others]
    blocks = layers(source, paras, {}, ids)[0]["blocks"]
    texts = iter(paras)
    found: list[tuple[str, int, int, str | None]] = []
    for number, block in enumerate(blocks):
        if "id" in block:
            raw, first = next(texts).encode(), block["start"]
            found += [
                (
                    raw[span["start"] : span["end"]].decode(),
                    first + span["start"],
                    first + span["end"],
                    INSIDE,
                )
                for span in block["spans"]
                if span["type"] == "comment"
            ]
            continue
        text = alone.pop(0)
        if block["kind"] == "comment":
            after = next((later["id"] for later in blocks[number + 1 :] if "id" in later), None)
            found.append((text, block["start"], block["end"], after))
    return found


def waiver_fault(said: tuple[str, str] | str, place: str | None) -> tuple[str, str] | None:
    """Return the name and the message of the fault of a comment for the checker, if it has one.

    The form comes first, then the place inside a block, then the rule, then
    the block of text after the comment.
    """
    if isinstance(said, str):
        form = f'starts with "baroco:" and is no waiver. A waiver has the form "{WAIVER_FORM}".'
        return ("form", form)
    if place == INSIDE:
        inline = (
            "is a waiver inside a block of text. It waives nothing. "
            "Put a waiver on lines of its own before its block."
        )
        return ("inline", inline)
    if said[0] not in {rule["id"] for rule in catalogue()}:
        return ("rule", f'names the rule "{said[0]}". No rule has this id.')
    if place is None:
        return ("no block", "is a waiver before no block of text. It waives nothing.")
    return None


def source_waivers(
    source: str, paras: list[str], ids: Sequence[str] = ()
) -> tuple[list[Json], list[Json]]:
    """Return the waivers in a source, and the findings for the comments that waive nothing.

    A waiver is an HTML comment on lines of its own: it is for the next block
    of text. A comment for the checker that is no waiver in effect gives a
    finding. The waivers and the findings are in source order. `ids` are the
    ids of the blocks of a later version.
    """
    waivers: list[Json] = []
    found: list[Json] = []
    seen: list[tuple[str, str]] = []
    for text, start, end, place in source_comments(source, paras, ids):
        said = directive(text)
        if said is None:
            continue
        fault = waiver_fault(said, place)
        if fault is None:
            waivers.append({"rule": said[0], "reason": said[1], "para": place})
            continue
        first = first_line(text)
        seen.append((first, fault[0]))
        evidence = {"comment": first, "fault": fault[0], "occurrence": seen.count(seen[-1])}
        found.append(
            {
                "key": finding_key("SRC-WAIVER", {}, evidence),
                "check": "SRC-WAIVER",
                "severity": "warn",
                "message": f'The comment "{first}" at the bytes {start} to {end} {fault[1]}',
                "evidence": evidence,
                "repairs": ["Correct the comment, or remove it."],
                "readers": [],
                "flags": [],
                "blame": "open",
                "status": "open",
            }
        )
    return waivers, found


def finding_key(check: str, place: Json, evidence: Json, readers: Sequence[str] = ()) -> str:
    """Return the key of a finding: the start of the SHA-256 of the fields that identify it.

    `place` holds the paragraph, the span of a finding in words and the quoted
    words. It is empty for a finding about the document as a whole. `readers`
    are the readers on whose layers the finding rests.
    """
    identity: Json = {"check": check, "readers": list(readers), "evidence": evidence, **place}
    return sha(json.dumps(identity, sort_keys=True, separators=(",", ":"), ensure_ascii=False))[:16]


def compact(value: Json) -> str:
    """Return a JSON value as the executable writes it in a message: sorted keys, no space."""
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def finding_id(number: int) -> str:
    """Return the id of the finding with a number."""
    return f"F-{number:04d}"


def recorded(found: list[Json], log: list[Json]) -> tuple[list[Json], list[Json]]:
    """Give each finding its id and state from the log.

    Return the findings with ids and states, and the records of the new
    findings. A finding whose key is in the log keeps its id and has the
    status and the blame of its last decision. A new finding gets the next id.
    """
    ids = {record["key"]: record["id"] for record in log if "id" in record}
    state = {record["finding"]: record for record in log if "finding" in record}
    number = max([int(text[2:]) for text in ids.values()], default=0)
    current: list[Json] = []
    new: list[Json] = []
    for item in found:
        if item["key"] in ids:
            decision = state.get(ids[item["key"]], {"status": "open", "blame": "open"})
            known = {
                "id": ids[item["key"]],
                "status": decision["status"],
                "blame": decision["blame"],
            }
            current.append(item | known)
        else:
            number += 1
            ids[item["key"]] = finding_id(number)
            current.append(item | {"id": finding_id(number)})
            new.append(current[-1])
    return current, new


def documents_of(lexicon: Json) -> list[Json]:
    """Return the documents of a lexicon that exist, in the order in which they merge."""
    return [lexicon[name] for name in LEXICON_DOCUMENTS if lexicon.get(name) is not None]


def triggers_of(lexicon: Json) -> Json:
    """Return the triggers of a lexicon: for each kind, for each trigger, its properties.

    A later document replaces a trigger of the same kind with the same forms.
    The kinds are in the order of the specification.
    """
    merged: dict[str, Json] = {}
    for document in documents_of(lexicon):
        for kind, entries in document.get("trigger", {}).items():
            merged[kind] = merged.get(kind, {}) | entries
    return {kind: merged[kind] for kind in oblig.LEXICON_KINDS if merged.get(kind)}


def trigger_lists(lexicon: Json) -> dict[str, list[oblig.Trigger]]:
    """Return the triggers of each kind, in the order in which the lexicon holds them.

    A document gives the triggers of a kind in the order of their texts. A
    trigger that a later document replaces has the place of the later
    document.
    """
    found: dict[str, dict[str, Json]] = {kind: {} for kind in oblig.LEXICON_KINDS}
    for document in documents_of(lexicon):
        for kind, entries in document.get("trigger", {}).items():
            for text in sorted(entries):
                found[kind].pop(text, None)
                found[kind][text] = entries[text]
    return {kind: list(entries.items()) for kind, entries in found.items()}


def drops_of(lexicon: Json) -> list[Json]:
    """Return the drops of a lexicon: each names a class and a member, once."""
    drops: list[Json] = []
    for document in documents_of(lexicon):
        for name, members in sorted(document.get("drop", {}).items()):
            drops += [
                {"cls": name, "member": member}
                for member in members
                if {"cls": name, "member": member} not in drops
            ]
    return drops


def word_count(records: Sequence[Json]) -> int:
    """Return the number of words of some paragraphs. A punctuation mark is not a word here."""
    return sum(1 for record in records for word in record["words"] if LEXICAL.search(word["form"]))


def member_text(member: Any) -> str:  # noqa: ANN401
    """Return a member of a class as text for a reader."""
    return member if isinstance(member, str) else " ".join(member)


def settings_of(lexicon: Json) -> Json:
    """Return the settings of the owner for the rules: a later document replaces fields."""
    settings: Json = {}
    for document in documents_of(lexicon):
        for rule, change in document.get("rules", {}).items():
            settings[rule] = settings.get(rule, {}) | change
    return settings


def configured(
    lexicon: Json,
    packs: tuple[str, ...] = PACKS,
    records: Sequence[Json] = (),
    sources: Sequence[Json] = (),
) -> list[Json]:
    """Return the rules of some packs with the settings of the owner applied.

    The field `uniform` says that the owner gave a severity: then each finding
    of the rule has this severity. A rule is off if a setting says so, or if
    the rule is off by default and no setting turns it on. A rule that needs
    the syntax layer does not run if no paragraph of `records` has an
    annotation in force, and a rule that needs a reading does not run if the
    version has none of the well-formed readings `sources`. A rule that needs
    the registered source texts does not run if the records have none
    (`with_texts`). The field `absent` of such a rule names the first layer
    that it needs and does not have.
    """
    settings = settings_of(lexicon)
    present = {
        "syntax": any("reader" in record for record in records),
        "reading": bool(sources),
        "sources": any("texts" in record for record in records),
    }
    rules: list[Json] = []
    for rule in [rule for rule in catalogue() if rule["pack"] in packs]:
        change = settings.get(rule["id"], {})
        shown = rule | {name: change[name] for name in ("severity", "budget") if name in change}
        if "budget" in shown:
            shown["budget"] = shown_budget(shown["budget"])
        off = change.get("off", rule.get("off", False))
        absent = [layer for layer in needed_by(rule) if not present[layer]]
        state: Json = {
            "status": "off" if off else "not-run" if absent else "run",
            "uniform": "severity" in change,
        }
        if absent:
            state["absent"] = absent[0]
        rules.append(shown | state)
    return rules


def needed_by(rule: Json) -> tuple[str, ...]:
    """Return the layers that a rule needs besides the words, in the order of the layers."""
    layers: str | Sequence[str] = rule.get("needs", ())
    return (layers,) if isinstance(layers, str) else tuple(layers)


def rules_of(
    lexicon: Json,
    packs: tuple[str, ...] = PACKS,
    waivers: Sequence[Json] = (),
    records: Sequence[Json] = (),
    sources: Sequence[Json] = (),
) -> list[Json]:
    """Return the rules of some packs as a response lists them, with the settings applied.

    A rule that ran names, in the field `without`, each layer that refines it
    and that it ran without. A rule ran without the syntax layer if this build
    does not read the layer for the rule, or if a paragraph of `records` with
    a word has no annotation in force. `sources` are the well-formed readings
    of the version. A rule ran without the layer of the readings if this build
    reads no reading for the rule, if the version has no well-formed reading,
    or if no such reading reads a paragraph with a word. A rule names the
    blocks for which the source waives it in the field `waived`.
    """
    has_layer = {
        "syntax": is_covered(records),
        "reading": bool(sources) and not unread_paras(records, sources),
    }
    rules: list[Json] = []
    for rule in configured(lexicon, packs, records, sources):
        shown = {name: rule[name] for name in (*SHOWN, "status") if name in rule}
        named = {*needed_by(rule), *rule.get("refines", [])}
        without = [
            layer
            for layer in has_layer
            if layer in named and not (reads(rule, layer) and has_layer[layer])
        ]
        if rule["status"] == "not-run":
            shown["needs"] = rule["absent"]
        if rule["status"] == "run" and without:
            shown["without"] = without
        blocks = [waiver["para"] for waiver in waivers if waiver["rule"] == rule["id"]]
        if blocks:
            shown["waived"] = list(dict.fromkeys(blocks))
        rules.append(shown)
    return rules


def registers_of(lexicon: Json) -> Json:
    """Return the register of each word: a later document replaces an earlier one."""
    registers: Json = {}
    for document in documents_of(lexicon):
        registers |= document.get("register", {})
    return registers


def senses_of(lexicon: Json) -> Json:
    """Return the senses of each word: a later document replaces an earlier one."""
    senses: Json = {}
    for document in documents_of(lexicon):
        senses |= document.get("sense", {})
    return senses


def budget_text(budget: Json) -> str:
    """Return a budget in words."""
    if "per" in budget:
        return f"{budget['limit']} for each {budget['per']} {budget.get('unit', 'words')}"
    return f"{budget['limit']} for each document"


def allowed_hits(budget: Json, words: int, clauses: int) -> int:
    """Return the number of hits that a budget permits in a text.

    The text has `words` words and `clauses` clauses. A budget with the unit
    `clauses` counts the clauses, and each other budget with the field `per`
    counts the words.
    """
    limit, per = int(budget["limit"]), int(budget.get("per", 0))
    size = clauses if budget.get("unit") == "clauses" else words
    return -(-limit * size // per) if per else limit


def shown_budget(budget: Json) -> Json:
    """Return a budget as a response gives it: the unit `words` has no field."""
    return {name: value for name, value in budget.items() if (name, value) != ("unit", "words")}


def clause_count(records: Sequence[Json]) -> int:
    """Return the number of clauses of the paragraphs with an annotation in force."""
    return sum(
        1
        for record in records
        for word in record.get("rows", [])
        if syntax.is_clause_head(record["rows"], word)
    )


def members_of(lexicon: Json, name: str) -> list[Any]:
    """Return the members of a class: those of each document, once, without the dropped ones."""
    dropped = [drop["member"] for drop in drops_of(lexicon) if drop["cls"] == name]
    members: list[Any] = []
    for document in documents_of(lexicon):
        members += [
            member
            for member in document["cls"].get(name, [])
            if member not in dropped and member not in members
        ]
    return members


def inactive_entries(lexicon: Json, records: Sequence[Json] = ()) -> int:
    """Return the number of members with a part of speech that did not apply in each paragraph.

    A member such as `leverage/VERB` applies in a paragraph with a syntax
    annotation in force. So the number is 0 if each paragraph of `records`
    with a word has one, and the number of such members if not.
    """
    names = sorted({name for document in documents_of(lexicon) for name in document["cls"]})
    return (
        0
        if is_covered(records)
        else sum(
            1
            for name in names
            for member in members_of(lexicon, name)
            if isinstance(member, str) and "/" in member
        )
    )


def without_comments(text: str, begin: int, end: int) -> str:
    """Return the bytes `begin` to `end` of the text of a block, without its HTML comments.

    An author writes a comment for the author: a comment is no text of the document.
    """
    raw = text.encode()
    hidden = [
        (span["start"], span["end"])
        for span in BLOCK_SPANS.get(sha(text), [])
        if span["type"] == "comment"
    ]
    return bytes(
        byte
        for offset, byte in enumerate(raw[begin:end], begin)
        if not any(first <= offset < after for first, after in hidden)
    ).decode()


def word_bytes(record: Json, number: int) -> tuple[int, int]:
    """Return the first byte of a word of a paragraph, and the byte after its last byte.

    A token is one word, or the two words of a contraction. The first word of
    a contraction has the first bytes of the token, and the second word has
    the last ones.
    """
    words = record["words"]
    token = record["tokens"][words[number]["tok"]]
    size = len(str(words[number]["form"]).encode())
    is_first = number == 0 or words[number - 1]["tok"] != words[number]["tok"]
    is_last = number + 1 == len(words) or words[number + 1]["tok"] != words[number]["tok"]
    return (
        token["start"] if is_first else token["end"] - size,
        token["end"] if is_last else token["start"] + size,
    )


def quote_of(record: Json, text: str, start: int, stop: int) -> str:
    """Return the text of the words `start` to `stop` of a paragraph, cut from the paragraph.

    The quote has the text from the first byte of the first word to the last
    byte of the last word, and no HTML comment.
    """
    return without_comments(text, word_bytes(record, start)[0], word_bytes(record, stop - 1)[1])


def short_quote(record: Json, text: str, start: int, stop: int) -> str:
    """Return the quote of some words for a line of text.

    A quote of more than 12 words shows its first 6 words and its last 3 words.
    """
    if stop - start <= LONG_QUOTE:
        return quote_of(record, text, start, stop)
    head, tail = quote_of(record, text, start, start + 6), quote_of(record, text, stop - 3, stop)
    return f"{head} ... {tail}"


def hits_of(
    name: str, exempt: set[str], records: list[Json], lexicon: Json
) -> list[tuple[int, int, int]]:
    """Return the hits of a class in text order: the number of the paragraph and the span.

    A word gives a hit if the key of its form is a member of the class. In a
    paragraph with a syntax annotation in force, a word also gives a hit if
    the key of its lemma is a member, or if its lemma and its part of speech
    are a member such as `leverage/VERB`. A word whose form or lemma is in
    `exempt` gives no hit. A run of words gives a hit if it is a multiword
    member.
    """
    members = members_of(lexicon, name)
    forms = {member for member in members if isinstance(member, str)}
    phrases: list[list[str]] = [member for member in members if isinstance(member, list)]
    hits: list[tuple[int, int, int]] = []
    for number, record in enumerate(records):
        keys = [key(word["form"]) for word in record["words"]]
        rows: Sequence[syntax.Word] = record.get("rows", [])
        lemmas = [key(row.lemma) for row in rows] or [""] * len(keys)
        tagged = [f"{key(row.lemma)}/{row.upos}" for row in rows] or [""] * len(keys)
        spans = [
            (start, start + 1)
            for start, form in enumerate(keys)
            if {form, lemmas[start], tagged[start]} & forms and not {form, lemmas[start]} & exempt
        ]
        spans += [
            (start, start + len(phrase))
            for start in range(len(keys))
            for phrase in phrases
            if keys[start : start + len(phrase)] == phrase
        ]
        hits += [(number, start, stop) for start, stop in sorted(spans)]
    return hits


def forms_of(lexicon: Json, name: str) -> set[str]:
    """Return the members of a class that are single forms."""
    return {member for member in members_of(lexicon, name) if isinstance(member, str)}


def of_classes(*names: str, exempt_technical: bool = False) -> Detector:
    """Return the detector of the members of some classes of the lexicon.

    With `exempt_technical`, a word with the register `technical` gives no hit.
    """

    def find(records: list[Json], lexicon: Json) -> list[Hit]:
        registers = registers_of(lexicon)
        technical = {word for word, register in registers.items() if register == "technical"}
        exempt: set[str] = technical if exempt_technical else set()
        return [
            (*hit, f"class {name}")
            for name in names
            for hit in hits_of(name, exempt, records, lexicon)
        ]

    return find


def characters(name: str) -> Detector:
    """Return the detector of the characters of a class.

    A word gives a hit if its form is a member of the class, or if it has a
    character that is a member of the class.
    """

    def find(records: list[Json], lexicon: Json) -> list[Hit]:
        members = forms_of(lexicon, name)
        marks = {member for member in members if len(member) == 1}
        return [
            (number, word["w"], word["w"] + 1, f"class {name}")
            for number, record in enumerate(records)
            for word in record["words"]
            if key(word["form"]) in members or marks & set(word["form"])
        ]

    return find


def doing_work(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of "doing work": a form of `do`, at most three words, `work`.

    A word between is not a punctuation mark, not a form of `do` and not a
    form of `not`. So a hit starts at the nearest form of `do`, and in `does
    not work`, where `work` is the verb, there is no hit.
    """
    forms_of_do = forms_of(lexicon, "do")
    ends = forms_of_do | forms_of(lexicon, "not")
    hits: list[Hit] = []
    for number, record in enumerate(records):
        keys = [key(word["form"]) for word in record["words"]]
        for start, form in enumerate(keys):
            if form not in forms_of_do:
                continue
            for place in range(start + 1, min(start + WORK_GAP + 2, len(keys))):
                if keys[place] == "work":
                    hits.append((number, start, place + 1, 'a form of "do" before "work"'))
                    break
                if not LEXICAL.search(keys[place]) or keys[place] in ends:
                    break
    return hits


RELATIVE_PRONOUNS = ("that", "which", "who", "whom")
"""The relative pronouns: a relative clause can start with one of them."""


def is_person(lexicon: Json, word: syntax.Word) -> bool:
    """Say whether a word is a person: a proper noun, or a word of the class `person`."""
    people = forms_of(lexicon, "person")
    return word.upos == "PROPN" or key(word.form) in people or key(word.lemma) in people


def actor_of(rows: Sequence[syntax.Word], clause: syntax.Word) -> syntax.Word | None:
    """Return the word that does the action of a clause: its subject.

    If the clause is a relative clause and its subject is a relative pronoun,
    the word is the noun that the clause is about.
    """
    subject = syntax.subject_of(rows, clause)
    relative = (
        subject is not None
        and clause.relation == "acl:relcl"
        and subject.upos == "PRON"
        and key(subject.lemma) in RELATIVE_PRONOUNS
    )
    return rows[clause.head] if relative and clause.head is not None else subject


def doing_work_refined(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of "doing work", with the syntax layer.

    In a paragraph with an annotation in force, a hit of the words is a hit
    only if `work` is below the form of `do` in the tree, and the clause of
    that form has a subject that is no person.
    """
    hits: list[Hit] = []
    for hit in doing_work(records, lexicon):
        rows: Sequence[syntax.Word] | None = records[hit[0]].get("rows")
        if rows is not None:
            actor = actor_of(rows, rows[hit[1]])
            below = syntax.is_below(rows, hit[1], hit[2] - 1)
            if not below or actor is None or is_person(lexicon, actor):
                continue
        hits.append(hit)
    return hits


def copula_verbs(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of copula verbs with a noun phrase as the object.

    A hit is a verb whose lemma is in the class `copula-verb`, with a noun as
    its object: the words from the verb to the end of the noun phrase of the
    object. A clause whose subject is a person is no hit.
    """
    verbs = forms_of(lexicon, "copula-verb")
    hits: list[Hit] = []
    for number, record in enumerate(records):
        rows: Sequence[syntax.Word] = record.get("rows", [])
        for row in rows:
            objects = [
                child
                for child in syntax.children(rows, row.word)
                if child.relation == "obj" and child.upos == "NOUN"
            ]
            actor = actor_of(rows, row)
            by_person = actor is not None and is_person(lexicon, actor)
            if row.upos == "VERB" and key(row.lemma) in verbs and objects and not by_person:
                start, stop = syntax.span_of([row, *syntax.noun_phrase(rows, objects[0])])
                why = f'"{key(row.lemma)}" with a noun phrase as its object'
                hits.append((number, start, stop, why))
    return hits


def copula_substitutes(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of the class `copula-substitute`, and then those of the copula verbs."""
    return of_classes("copula-substitute")(records, lexicon) + copula_verbs(records, lexicon)


def adverb_load(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the adverbs in `-ly` of the paragraphs with an annotation in force.

    A word of the class `plain-ly`, such as `only`, is no hit.
    """
    plain = forms_of(lexicon, "plain-ly")
    return [
        (number, row.word, row.word + 1, "an adverb in -ly")
        for number, record in enumerate(records)
        for row in record.get("rows", [])
        if row.upos == "ADV"
        and len(key(row.form)) > len("ly")
        and key(row.form).endswith("ly")
        and key(row.form) not in plain
    ]


def triads(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of triads: a word with two conjuncts of its part of speech.

    A hit is the words from the first conjunct to the end of the last one.
    """
    hits: list[Hit] = []
    for number, record in enumerate(records):
        rows: Sequence[syntax.Word] = record.get("rows", [])
        for row in rows:
            conjuncts = [
                child for child in syntax.children(rows, row.word) if child.relation == "conj"
            ]
            if len(conjuncts) == TRIAD - 1 and all(item.upos == row.upos for item in conjuncts):
                last = syntax.subtree(rows, conjuncts[-1].word)
                why = f"a coordination of three words with the part of speech {row.upos}"
                hits.append((number, *syntax.span_of([row, *last]), why))
    return hits


def in_class(lexicon: Json, name: str, word: syntax.Word) -> bool:
    """Say whether a word of an annotation is a member of a class.

    The word is a member by its form, by its lemma, or by its lemma and its
    part of speech, for a member such as `leverage/VERB`.
    """
    keys = {key(word.form), key(word.lemma), f"{key(word.lemma)}/{word.upos}"}
    return bool(keys & forms_of(lexicon, name))


def has_ending(form: str, ending: str) -> bool:
    """Say whether the key of a form has an ending, after one character or more."""
    return len(key(form)) > len(ending) and key(form).endswith(ending)


def trailing_participles(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of a participle clause after a comma at the end of a sentence.

    The clause is an adverbial clause whose head is a verb in `-ing`. Its verb
    is in the class `significance-verb`, or the noun phrase of its object has
    a word of the class `vague` or `significance`. A hit is the words of the
    clause, without punctuation marks at its two ends.
    """
    hits: list[Hit] = []
    for number, record in enumerate(records):
        rows: Sequence[syntax.Word] = record.get("rows", [])
        for row in rows:
            clause = [word for word in syntax.subtree(rows, row.word) if word.upos != "PUNCT"]
            sentence = next(
                span for span in record.get("sentences", []) if span[0] <= row.word < span[1]
            )
            last = [word.word for word in rows[sentence[0] : sentence[1]] if word.upos != "PUNCT"]
            objects = [
                child for child in syntax.children(rows, row.word) if child.relation == "obj"
            ]
            inflated = in_class(lexicon, "significance-verb", row) or any(
                in_class(lexicon, "vague", word) or in_class(lexicon, "significance", word)
                for word in (syntax.noun_phrase(rows, objects[0]) if objects else [])
            )
            if not (
                syntax.base(row.relation) == "advcl"
                and row.upos == "VERB"
                and has_ending(row.form, "ing")
                and inflated
            ):
                continue
            start, stop = syntax.span_of(clause)
            after_comma = start > sentence[0] and rows[start - 1].form == ","
            if stop == last[-1] + 1 and after_comma:
                why = "a participle clause after a comma at the end of the sentence"
                hits.append((number, start, stop, why))
    return hits


def gerund_fragments(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of a sentence with a form in `-ing` as its root and no finite verb.

    The sentence is after a sentence of its paragraph with a finite verb. A
    verb or an auxiliary with no feature `VerbForm` can be finite, so a
    sentence with such a word is no hit.
    """
    hits: list[Hit] = []
    for number, record in enumerate(records):
        rows: Sequence[syntax.Word] = record.get("rows", [])
        spans = record.get("sentences", [])
        for before, (start, stop) in itertools.pairwise(spans):
            fragment = rows[start:stop]
            root_in_ing = any(
                word.head is None and word.upos == "VERB" and has_ending(word.form, "ing")
                for word in fragment
            )
            can_be_finite = any(
                word.feats.get("VerbForm") == "Fin"
                or (word.upos in {"VERB", "AUX"} and "VerbForm" not in word.feats)
                for word in fragment
            )
            full = any(word.feats.get("VerbForm") == "Fin" for word in rows[before[0] : before[1]])
            if root_in_ing and not can_be_finite and full:
                why = "a sentence with a form in -ing as its root and no finite verb"
                hits.append((number, start, stop, why))
    return hits


def agentless(rows: Sequence[syntax.Word]) -> list[tuple[syntax.Word, tuple[int, int]]]:
    """Return the passive clauses of a paragraph with no agent.

    A clause is passive if its head has a dependent with the relation
    `nsubj:pass`, `csubj:pass` or `aux:pass`. Its agent is a dependent with
    the relation `obl:agent`. Each clause has the span of its passive
    auxiliaries and its verb.
    """
    found: list[tuple[syntax.Word, tuple[int, int]]] = []
    for row in rows:
        below = syntax.children(rows, row.word)
        relations = {child.relation for child in below}
        if (
            syntax.is_clause_head(rows, row)
            and relations & PASSIVE
            and "obl:agent" not in relations
        ):
            auxiliaries = [child for child in below if child.relation == "aux:pass"]
            found.append((row, syntax.span_of([row, *auxiliaries])))
    return found


def agentless_passives(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of a passive clause with no agent: the passive auxiliaries and the verb."""
    return [
        (number, *span, "a passive clause with no agent")
        for number, record in enumerate(records)
        for _, span in agentless(record.get("rows", []))
    ]


def vague_attributions(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of vague attributions in a sentence with no citation.

    A hit is a phrase of the class `weasel`, or a passive clause with no agent
    whose verb is in the class `attribution`. A passive that shares a word
    with such a phrase gives no second hit.
    """
    phrases = of_classes("weasel")(records, lexicon)
    hits: list[Hit] = []
    for number, record in enumerate(records):
        rows: Sequence[syntax.Word] = record.get("rows", [])
        spans = sentences_of(record) if rows else []
        cited: set[int | None] = set()
        if rows:
            cited = {sentence_of(record, cite, spans) for cite in citations_of(record)}
        uncited = {
            word
            for index, (start, stop) in enumerate(spans)
            if index not in cited
            for word in range(start, stop)
        }
        said = [hit for hit in phrases if hit[0] == number and hit[1] in uncited]
        hits += said
        for verb, span in agentless(rows):
            in_phrase = any(first < span[1] and span[0] < last for _, first, last, _ in said)
            if in_class(lexicon, "attribution", verb) and verb.word in uncited and not in_phrase:
                why = f'a passive of the attribution verb "{key(verb.form)}" with no agent'
                hits.append((number, *span, why))
    return hits


def weak_verb(
    rows: Sequence[syntax.Word], lexicon: Json, clause: syntax.Word
) -> tuple[syntax.Word, str] | None:
    """Return the verb of a clause that says little, with its kind, if the clause has one.

    The verb is the head of the clause if it is a verb of the class `light`,
    or a copula: the head of the clause if it is a form of `be`, or the
    dependent of the head with the relation `cop`.
    """
    if clause.upos in {"VERB", "AUX"} and in_class(lexicon, "light", clause):
        return clause, "light verb"
    copula = copula_of(rows, lexicon, clause)
    return None if copula is None else (copula, "copula")


def copula_of(
    rows: Sequence[syntax.Word], lexicon: Json, clause: syntax.Word
) -> syntax.Word | None:
    """Return the copula of a clause, if the clause has one.

    The copula is the head of the clause if it is a form of `be`, or the
    dependent of the head with the relation `cop`.
    """
    if clause.upos in {"VERB", "AUX"} and in_class(lexicon, "be", clause):
        return clause
    copulas = [child for child in syntax.children(rows, clause.word) if child.relation == "cop"]
    return copulas[0] if copulas else None


def hidden_actions(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of an action noun that is the subject of a verb that says little.

    The subject of the clause is a noun of the class `nominal`. A hit is the
    words from the noun phrase of the subject to the verb.
    """
    hits: list[Hit] = []
    for number, record in enumerate(records):
        rows: Sequence[syntax.Word] = record.get("rows", [])
        for row in rows:
            subject = syntax.own_subject(rows, row) if syntax.is_clause_head(rows, row) else None
            verb = weak_verb(rows, lexicon, row)
            if subject is None or verb is None:
                continue
            if subject.upos == "NOUN" and in_class(lexicon, "nominal", subject):
                span = syntax.span_of([verb[0], *syntax.noun_phrase(rows, subject)])
                why = (
                    f'the action noun "{key(subject.form)}" is the subject of '
                    f'the {verb[1]} "{key(verb[0].form)}"'
                )
                hits.append((number, *span, why))
    return hits


INANIMATE = ("object", "abstract", "place")
"""The kinds of a chain that is about no actor."""


def chain_at(record: Json, word: int) -> Json | None:
    """Return the chain of a word of a paragraph, in the view of a reader.

    It is the first chain of the reading with a mention that has the word. If
    there is none, it is the chain that the answer of the reader to the
    obligation `REF` at the word names. A view with no reading has no chain.
    """
    chains: list[Json] = record.get("chains", [])
    for chain in chains:
        for mention in chain["mentions"]:
            if (
                mention["para"] == record["para"]
                and mention["span"][0] <= word < mention["span"][1]
            ):
                return chain
    answer = answer_of(record, "REF", word)
    named = [chain for chain in chains if chain["id"] == answer.get("chain")]
    return named[0] if answer.get("type") == "chain" and named else None


def inanimate_actors(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of a thing that does what only a person does, in the view of a reader.

    The verb of an active clause is in the class `animate`, and the word that
    does the action is of a chain of the kind `object`, `abstract` or `place`.
    A hit is the words from this word to the verb.
    """
    hits: list[Hit] = []
    for number, record in enumerate(records):
        rows: Sequence[syntax.Word] = record.get("rows", [])
        for row in rows:
            if not (syntax.is_clause_head(rows, row) and row.upos in {"VERB", "AUX"}):
                continue
            passive = {child.relation for child in syntax.children(rows, row.word)} & PASSIVE
            actor = actor_of(rows, row)
            if passive or actor is None or not in_class(lexicon, "animate", row):
                continue
            chain = chain_at(record, actor.word)
            if chain is not None and chain["kind"] in INANIMATE:
                why = (
                    f'"{chain["label"]}", a chain of the kind {chain["kind"]}, is the subject '
                    f'of the verb "{key(row.form)}"'
                )
                hits.append((number, *syntax.span_of([actor, row]), why))
    return hits


LABEL_RELATIONS = ("amod", "compound", "nmod")
"""The relations of a dependent of a noun that says what a label is about."""


def labels_of(record: Json, lexicon: Json) -> list[tuple[int, tuple[int, int], str]]:
    """Return the labels of a paragraph with a syntax annotation in force.

    A label is a noun phrase whose head is a noun of the class `problem-noun`
    with a dependent that says what the label is about. A head that is a
    declared term is no label. Each label has the number of its head, the
    words of its noun phrase, and its name: the lemmas of the words of the
    phrase with no determiner.
    """
    registers = registers_of(lexicon)
    rows: Sequence[syntax.Word] = record.get("rows", [])
    found: list[tuple[int, tuple[int, int], str]] = []
    for head in rows:
        is_term = "technical" in {registers.get(key(head.form)), registers.get(key(head.lemma))}
        about = [
            child
            for child in syntax.children(rows, head.word)
            if syntax.base(child.relation) in LABEL_RELATIONS
        ]
        if head.upos not in {"NOUN", "PROPN"} or is_term or not about:
            continue
        if not in_class(lexicon, "problem-noun", head):
            continue
        phrase = syntax.noun_phrase(rows, head)
        name = " ".join(key(word.lemma) for word in phrase if syntax.base(word.relation) != "det")
        found.append((head.word, syntax.span_of(phrase), name))
    return found


def coined_labels(*, undefined: bool) -> Detector:
    """Return a detector of the labels that a text coins.

    In the view of a reader, a label is undefined if it recurs and no unit
    defines it: it is two times or more in the paragraphs with an annotation,
    and no unit of the reader with the force `define` or `stipulate` has the
    head of one of them. The detector for `undefined` gives these labels, with
    a reason of their own, and the other detector gives each other label.
    """

    def find(records: list[Json], lexicon: Json) -> list[Hit]:
        found = [
            (number, record["para"], *label)
            for number, record in enumerate(records)
            for label in labels_of(record, lexicon)
        ]
        units: list[Json] | None = records[0].get("units") if records else None
        defining = [unit for unit in units or [] if unit["force"] in {"define", "stipulate"}]
        hits: list[Hit] = []
        for number, _, _, span, name in found:
            same = [(para, head) for _, para, head, _, other in found if other == name]
            defined = any(
                unit["para"] == para and unit["span"][0] <= head < unit["span"][1]
                for unit in defining
                for para, head in same
            )
            banned = units is not None and len(same) > 1 and not defined
            if banned == undefined:
                why = (
                    f'the label "{name}" recurs, and no unit defines it'
                    if banned
                    else f'the label "{name}"'
                )
                hits.append((number, *span, why))
        return hits

    return find


def late_subjects(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of a sentence where 12 words or more come before the subject of its root.

    The subject starts at the first word of its subtree. A hit is the noun
    phrase of the subject.
    """
    hits: list[Hit] = []
    for number, record in enumerate(records):
        rows: Sequence[syntax.Word] = record.get("rows", [])
        spans: list[tuple[int, int]] = record["sentences"] if rows else []
        for start, stop in spans:
            roots = [row for row in rows[start:stop] if row.head is None]
            subject = syntax.own_subject(rows, roots[0])
            if subject is None:
                continue
            first, _ = syntax.span_of(syntax.subtree(rows, subject.word))
            before = word_count([{"words": record["words"][start:first]}])
            if before >= LATE_SUBJECT:
                span = syntax.span_of(syntax.noun_phrase(rows, subject))
                hits.append((number, *span, f"the subject starts after {before} words"))
    return hits


def stacked_asides(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of a sentence of 35 words or more with two asides.

    The sentence has a parenthetical, which is a word with the relation
    `parataxis` or `appos`, and a relative clause, which is a word with the
    relation `acl:relcl`. A hit is the sentence.
    """
    hits: list[Hit] = []
    for number, record in enumerate(records):
        rows: Sequence[syntax.Word] = record.get("rows", [])
        spans: list[tuple[int, int]] = record["sentences"] if rows else []
        for start, stop in spans:
            relations = [row.relation for row in rows[start:stop]]
            count = word_count([{"words": record["words"][start:stop]}])
            aside = any(syntax.base(relation) in ASIDES for relation in relations)
            if count >= STACKED_ASIDES and aside and "acl:relcl" in relations:
                why = f"a sentence of {count} words with a parenthetical and a relative clause"
                hits.append((number, start, stop, why))
    return hits


def noun_stacks(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of three nouns or more in a row in one sentence.

    A noun whose form or lemma has the register `technical` is a declared
    term: it is in no row of nouns, and it ends one.
    """
    registers = registers_of(lexicon)
    hits: list[Hit] = []
    for number, record in enumerate(records):
        rows: Sequence[syntax.Word] = record.get("rows", [])
        spans: list[tuple[int, int]] = record["sentences"] if rows else []
        for start, stop in spans:
            run: list[syntax.Word] = []
            for row in rows[start:stop]:
                is_term = "technical" in {
                    registers.get(key(row.form)),
                    registers.get(key(row.lemma)),
                }
                if row.upos == "NOUN" and not is_term:
                    run.append(row)
                    continue
                if len(run) >= NOUN_STACK:
                    hits.append((number, *syntax.span_of(run), f"{len(run)} nouns in a row"))
                run = []
            if len(run) >= NOUN_STACK:
                hits.append((number, *syntax.span_of(run), f"{len(run)} nouns in a row"))
    return hits


def is_dash(form: str) -> bool:
    """Say whether a form is a dash: hyphens, en dashes and em dashes, and no other character."""
    return bool(form) and set(form) <= set("-\u2013\u2014")


def dramatic_marks(name: str) -> Detector:
    """Return the detector of a dash or of a colon between two clauses.

    `name` is `dash` or `colon`. A clause is on a side of the mark if its
    head, and the subject among the dependents of its head, are on that side
    in the sentence. The mark is a hit if its head in the tree is the head of
    a clause on one side, and the sentence has a clause on the other side.
    """

    def find(records: list[Json], _lexicon: Json) -> list[Hit]:
        hits: list[Hit] = []
        for number, record in enumerate(records):
            rows: Sequence[syntax.Word] = record.get("rows", [])
            for mark in rows:
                is_mark = mark.form == ":" if name == "colon" else is_dash(mark.form)
                if not is_mark or mark.head is None:
                    continue
                start, stop = next(
                    span for span in record["sentences"] if span[0] <= mark.word < span[1]
                )
                before = [row for row in rows[start : mark.word] if has_own_subject(rows, row)]
                after = [row for row in rows[mark.word + 1 : stop] if has_own_subject(rows, row)]
                before = [
                    row for row in before if subject_number(rows, row) in range(start, mark.word)
                ]
                after = [
                    row for row in after if subject_number(rows, row) in range(mark.word + 1, stop)
                ]
                head = rows[mark.head]
                if (head in before and after) or (head in after and before):
                    why = f"a complete clause, then a {name}, then a clause with its own subject"
                    hits.append((number, mark.word, mark.word + 1, why))
        return hits

    return find


def subject_number(rows: Sequence[syntax.Word], clause: syntax.Word) -> int | None:
    """Return the number of the subject among the dependents of the head of a clause."""
    subject = syntax.own_subject(rows, clause)
    return None if subject is None else subject.word


def has_own_subject(rows: Sequence[syntax.Word], row: syntax.Word) -> bool:
    """Say whether a word is the head of a clause with a subject among its dependents."""
    return syntax.is_clause_head(rows, row) and subject_number(rows, row) is not None


def first_word_below(rows: Sequence[syntax.Word], row: syntax.Word) -> syntax.Word | None:
    """Return the first word of the subtree of a word that is no punctuation mark."""
    words = [word for word in syntax.subtree(rows, row.word) if word.upos != "PUNCT"]
    return words[0] if words else None


def it_cleft(
    rows: Sequence[syntax.Word], lexicon: Json, predicate: syntax.Word
) -> tuple[syntax.Word, syntax.Word, syntax.Word, syntax.Word] | None:
    """Return the parts of a cleft with `it` at a predicate, if it is one.

    The parts are the word `it`, the copula, the clause and the word `that`
    at the start of the clause. With `it` as an expletive, each clause after
    the predicate that starts with `that` counts. With `it` as a subject, the
    clause must be a relative clause.
    """
    below = syntax.children(rows, predicate.word)
    copula = copula_of(rows, lexicon, predicate)
    its = [
        child
        for child in below
        if key(child.form) == "it" and syntax.base(child.relation) in {"expl", "nsubj"}
    ]
    if copula is None or not its:
        return None
    for child in below:
        first = first_word_below(rows, child)
        relative = syntax.base(its[0].relation) == "expl" or child.relation in RELATIVE_CLAUSES
        if (
            child.word > predicate.word
            and syntax.is_clause_head(rows, child)
            and first is not None
            and key(first.form) == "that"
            and relative
        ):
            return its[0], copula, child, first
    return None


def clefts(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of clefts for emphasis.

    A cleft with `it` is a hit from `it` to `that`. A clause that starts with
    `what` as the subject of a copula is a hit too: the subject is a clause,
    or it has a relative clause, and the hit is the subject and the copula.
    """
    hits: list[Hit] = []
    for number, record in enumerate(records):
        rows: Sequence[syntax.Word] = record.get("rows", [])
        for predicate in rows:
            if not syntax.is_clause_head(rows, predicate):
                continue
            parts = it_cleft(rows, lexicon, predicate)
            if parts is not None:
                it, copula, _, that = parts
                span = syntax.span_of([it, copula, predicate, that])
                hits.append((number, *span, '"it", a copula and a clause with "that"'))
            subject = syntax.own_subject(rows, predicate)
            verb = copula_of(rows, lexicon, predicate)
            first = None if subject is None else first_word_below(rows, subject)
            if subject is None or verb is None or first is None:
                continue
            is_clause = syntax.base(subject.relation) == "csubj" or any(
                child.relation == "acl:relcl" for child in syntax.children(rows, subject.word)
            )
            if is_clause and key(first.form) == "what":
                span = syntax.span_of([verb, *syntax.subtree(rows, subject.word)])
                hits.append((number, *span, 'a clause with "what" as the subject of a copula'))
    return hits


def bare_relatives(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of a restrictive relative clause with a verb and no more.

    The head of the clause is a verb with the relation `acl:relcl`, and no
    dependent of the verb extends the clause; the relative pronoun at the
    start of the clause does not count. A clause after a comma or an opening
    bracket, the clause of a cleft with `it`, and a clause in a sentence whose
    root has an expletive are no hits. A hit is the clause.
    """
    hits: list[Hit] = []
    for number, record in enumerate(records):
        rows: Sequence[syntax.Word] = record.get("rows", [])
        for verb in rows:
            if verb.relation != "acl:relcl" or verb.upos != "VERB" or verb.head is None:
                continue
            clause = syntax.subtree(rows, verb.word)
            words = [word for word in clause if word.upos != "PUNCT"]
            start, stop = next(
                span for span in record["sentences"] if span[0] <= verb.word < span[1]
            )
            extended = any(
                syntax.base(child.relation) in EXTENSIONS
                for child in syntax.children(rows, verb.word)
                if not (
                    child.upos == "PRON"
                    and key(child.form) in RELATIVE_PRONOUNS
                    and child.word == words[0].word
                )
            )
            set_off = clause[0].upos == "PUNCT" or (
                clause[0].word > start and rows[clause[0].word - 1].form in {",", "("}
            )
            parts = it_cleft(rows, lexicon, rows[verb.head])
            in_cleft = parts is not None and parts[2].word == verb.word
            with_expletive = any(
                syntax.base(child.relation) == "expl"
                for root in rows[start:stop]
                if root.head is None
                for child in syntax.children(rows, root.word)
            )
            if not (extended or set_off or in_cleft or with_expletive):
                why = "a relative clause whose verb has no object, complement or adverbial"
                hits.append((number, *syntax.span_of(words), why))
    return hits


def short_claims(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of a short claim: a sentence of at most 6 words.

    The sentence is a sentence of an annotation, and it ends in an end mark.
    It has a word of the class `significance` or, in the view of a reader, an
    abstract subject: the subject of its root is of a chain of the kind
    `abstract`.
    """
    marked = of_classes("significance")(records, lexicon)
    hits: list[Hit] = []
    for number, record in enumerate(records):
        rows: Sequence[syntax.Word] = record.get("rows", [])
        spans: list[tuple[int, int]] = record["sentences"] if "rows" in record else []
        for start, stop in spans:
            count = word_count([{"words": record["words"][start:stop]}])
            if not (has_end(record, (start, stop)) and 0 < count <= SHORT_CLAIM):
                continue
            has_mark = any(
                para == number and start <= first and last <= stop
                for para, first, last, _ in marked
            )
            subjects = [
                syntax.subject_of(rows, row) for row in rows[start:stop] if row.head is None
            ]
            kinds = [
                (chain_at(record, subject.word) or {}).get("kind")
                for subject in subjects
                if subject is not None
            ]
            reason = (
                "a word of the class significance"
                if has_mark
                else "an abstract subject"
                if "abstract" in kinds
                else None
            )
            if reason is not None:
                hits.append(
                    (number, start, stop, f"a sentence of {plural(count, 'word')} with {reason}")
                )
    return hits


def adjacent(*pairs: tuple[str, str]) -> Detector:
    """Return the detector of a word of one class directly before a word of another class.

    Two words that match more than one pair give one hit, for the first pair.
    """

    def find(records: list[Json], lexicon: Json) -> list[Hit]:
        hits: list[Hit] = []
        for number, record in enumerate(records):
            keys = [key(word["form"]) for word in record["words"]]
            for start in range(len(keys) - 1):
                matched = [
                    f"class {first} before class {second}"
                    for first, second in pairs
                    if keys[start] in forms_of(lexicon, first)
                    and keys[start + 1] in forms_of(lexicon, second)
                ]
                hits += [(number, start, start + 2, why) for why in matched[:1]]
        return hits

    return find


def modified(*pairs: tuple[str, str]) -> Detector:
    """Return the detector of a word of one class in a modifier of a noun of another class.

    A paragraph with no annotation has the hits of the words (`adjacent`). In
    a paragraph with an annotation, a hit is a word of the second class with
    a dependent `amod` or `compound` whose subtree has a word of the first
    class. A hit is the words from the one to the other.
    """
    on_words = adjacent(*pairs)

    def find(records: list[Json], lexicon: Json) -> list[Hit]:
        hits = [hit for hit in on_words(records, lexicon) if "rows" not in records[hit[0]]]
        for number, record in enumerate(records):
            rows: Sequence[syntax.Word] = record.get("rows", [])
            for noun in rows:
                classes = [pair for pair in pairs if in_class(lexicon, pair[1], noun)]
                modifiers = [
                    word
                    for child in syntax.children(rows, noun.word)
                    if syntax.base(child.relation) in MODIFIERS
                    for word in syntax.subtree(rows, child.word)
                ]
                for word in modifiers:
                    matched = [pair for pair in classes if in_class(lexicon, pair[0], word)]
                    if matched:
                        link = "before" if word.word + 1 == noun.word else "in a modifier of"
                        why = f"class {matched[0][0]} {link} class {matched[0][1]}"
                        hits.append((number, *syntax.span_of([word, noun]), why))
        return hits

    return find


def stand_ins(record: Json) -> set[int]:
    """Return the numbers of the words of a block that follow a span that stands for a word.

    A code span, mathematics and a citation key with no brackets have no
    words, and each stands for a word of its sentence.
    """
    text = BLOCK_TEXTS.get(record["sha"], "").encode()
    found: set[int] = set()
    for span in BLOCK_SPANS.get(record["sha"], []):
        bare = span["type"] == "cite" and text[span["start"] : span["start"] + 1] != b"["
        if span["type"] in {"code", "math"} or bare:
            after = [
                word["w"]
                for word in record["words"]
                if record["tokens"][word["tok"]]["start"] >= span["end"]
            ]
            found.add(after[0] if after else len(record["words"]))
    return found


def sentences_of(record: Json) -> list[tuple[int, int]]:
    """Return the sentences of a paragraph: for each, its first word and the word after its last.

    A sentence ends at a full stop, a question mark or an exclamation mark,
    unless the next word is one more end mark, starts with a small letter, or
    is a comma, a semicolon or a colon. A span that stands for a word can
    start a sentence after an end mark, also before such a word. The texts of
    the cases have no abbreviation, no initial and no quotation mark after an
    end mark, so the oracle needs no more of the rules of the provisional
    split.

    A paragraph with a syntax annotation in force has the sentences of the
    annotation, in the field `sentences` of its record.
    """
    if "sentences" in record:
        return [(first, after) for first, after in record["sentences"]]
    forms = [word["form"] for word in record["words"]]
    starters = stand_ins(record)
    spans: list[tuple[int, int]] = []
    start = 0
    for place, form in enumerate(forms):
        following = forms[place + 1] if place + 1 < len(forms) else "End"
        goes_on = following in END_MARKS or following in ",;:" or following[0].islower()
        if form in END_MARKS and (place + 1 in starters or not goes_on):
            spans.append((start, place + 1))
            start = place + 1
    return [*spans, (start, len(forms))] if start < len(forms) else spans


def sentence_keys(record: Json, span: tuple[int, int]) -> list[str]:
    """Return the keys of the words of a sentence. A punctuation mark is not a word here."""
    forms = [word["form"] for word in record["words"][span[0] : span[1]]]
    return [key(form) for form in forms if LEXICAL.search(form)]


def is_short(record: Json, span: tuple[int, int]) -> bool:
    """Say whether a sentence has a word, and at most 8 words."""
    return 0 < len(sentence_keys(record, span)) <= SHORT_SENTENCE


def is_question(record: Json, span: tuple[int, int]) -> bool:
    """Say whether one of the end marks at the end of a sentence is a question mark."""
    forms = [word["form"] for word in record["words"][span[0] : span[1]]]
    marks = list(itertools.takewhile(lambda form: form in END_MARKS, reversed(forms)))
    return "?" in marks


def runs(keys: list[Any]) -> list[tuple[int, int]]:
    """Return the maximal runs of equal keys: for each, its first place and the place after it."""
    sizes = [len(list(group)) for _, group in itertools.groupby(keys)]
    ends = list(itertools.accumulate(sizes))
    return list(zip([0, *ends], ends, strict=False))


def opens_with(record: Json, span: tuple[int, int], forms: set[str]) -> bool:
    """Say whether the first word of a sentence is one of `forms`."""
    return sentence_keys(record, span)[:1] in [[form] for form in forms]


def countdown(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of sentences that open with a denial, then a short sentence.

    A hit is two sentences or more in a row that open with a word of the class
    `denial`, with the short sentence after them, which does not.
    """
    denial = forms_of(lexicon, "denial")
    hits: list[Hit] = []
    for number, record in enumerate(records):
        spans = sentences_of(record)
        denies = [opens_with(record, span, denial) for span in spans]
        for first, after in runs(denies):
            count = after - first
            if (
                denies[first]
                and count > 1
                and after < len(spans)
                and is_short(record, spans[after])
            ):
                why = f"{count} sentences that open with a denial, then a short sentence"
                hits.append((number, spans[first][0], spans[after][1], why))
    return hits


def answered(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of a question that the text answers at once.

    A question before a short sentence that is not a question is a hit: the
    question and the sentence. In the view of a reader, each other question
    with a word that the reader takes as rhetorical is a hit too, at its own
    words.
    """
    why = f"a question, then a sentence of at most {SHORT_SENTENCE} words"
    hits: list[Hit] = [
        (number, asked[0], answer[1], why)
        for number, record in enumerate(records)
        for asked, answer in itertools.pairwise(sentences_of(record))
        if is_question(record, asked)
        and not is_question(record, answer)
        and is_short(record, answer)
    ]
    on_words = {(number, first) for number, first, _, _ in hits}
    for number, record in enumerate(records):
        for span in sentences_of(record):
            taken = answer_of(record, "QUEST", span[0])
            if (
                taken.get("type") == "rhetorical"
                and is_question(record, span)
                and sentence_keys(record, span)
                and (number, span[0]) not in on_words
            ):
                hits.append((number, *span, "a rhetorical question"))
    return hits


def answer_of(record: Json, kind: str, word: int) -> Json:
    """Return the answer of the reader of a view to an obligation of a paragraph.

    The obligation has the kind `kind`, and its first word has the number
    `word`. The result is empty if the view has no reading, if the reading has
    no answer to the obligation, or if it gives a reason for no answer.
    """
    answer: Json = record.get("answers", {}).get(f"O:{record['para']}:{kind}:{word}", {})
    return {} if "na" in answer else answer


def marked_claims(name: str, *, supported: bool) -> Detector:
    """Return a detector of the members of a class of words that mark a claim as sure.

    In the view of a reader, a claim has no support if the answer of the
    reader to the obligation `STANCE` at the first word of the member names no
    unit. The detector for `supported` gives each other member of the class,
    and the detector for the rest gives the members at a claim with no
    support, with a reason of their own.
    """

    def find(records: list[Json], lexicon: Json) -> list[Hit]:
        hits: list[Hit] = []
        for number, start, stop, why in of_classes(name)(records, lexicon):
            bare = answer_of(records[number], "STANCE", start).get("support") == []
            if bare != supported:
                reason = f"{why}, and nothing in the text supports the claim" if bare else why
                hits.append((number, start, stop, reason))
        return hits

    return find


def pair_spans(record: Json, lexicon: Json, kind: str) -> list[tuple[int, int]]:
    """Return the words of each obligation of a kind of a paragraph.

    The kind is `NEGC` or `RANGE`: a kind whose forms are of two sorts, where a
    form of the first sort with a form of the second sort after it raises an
    obligation.
    """

    def no_quote(_start: int, _stop: int) -> str:
        return ""

    raise_pairs = {"NEGC": oblig.of_denials, "RANGE": oblig.of_ranges}[kind]
    found, _ = raise_pairs(replace(view_of(record, ""), quote=no_quote), trigger_lists(lexicon))
    return [(item["span"][0], item["span"][1]) for item in found]


def denials(*, by_nobody: bool) -> Detector:
    """Return a detector of the denials with a correction, in the view of a reader.

    A place of the pattern is an obligation of the kind `NEGC`. The detector
    for `by_nobody` gives the places where the answer of the reader names no
    unit that puts the denied claim forward, and the other detector gives the
    places where the answer names such a unit. A place with no answer, or with
    a reason for no answer, is no hit.
    """
    why = (
        "nobody puts the denied claim forward"
        if by_nobody
        else "a unit of the text puts the denied claim forward"
    )

    def find(records: list[Json], lexicon: Json) -> list[Hit]:
        hits: list[Hit] = []
        for number, record in enumerate(records):
            if "answers" not in record:
                continue
            for start, stop in pair_spans(record, lexicon, "NEGC"):
                answer = answer_of(record, "NEGC", start)
                if "claim" in answer and (answer["claim"] is None) == by_nobody:
                    hits.append((number, start, stop, why))
        return hits

    return find


def ranges_with_no_scale(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of a range whose two ends no scale joins, in the view of a reader.

    A place of the pattern is an obligation of the kind `RANGE`. It is a hit
    if the answer of the reader names no scale. A place with a scale, with no
    answer, or with a reason for no answer, is no hit.
    """
    hits: list[Hit] = []
    for number, record in enumerate(records):
        if "answers" not in record:
            continue
        for start, stop in pair_spans(record, lexicon, "RANGE"):
            answer = answer_of(record, "RANGE", start)
            if "scale" in answer and answer["scale"] is None:
                hits.append((number, start, stop, "no scale joins the two ends of the range"))
    return hits


Texts = Mapping[str, Sequence[str]]
"""The registered source texts of a case: for the citation key of a source, the paragraphs
of its text. The oracle does not read Markdown, so a case gives the paragraphs."""


def source_text(paras: Sequence[str]) -> str:
    """Return the text of a registered source, as a request has it."""
    return "\n\n".join(paras) + "\n"


def source_words(paras: Sequence[str]) -> list[str]:
    """Return the keys of the words of a source text that have a letter or a digit."""
    return [
        key(word["form"])
        for record in layers(source_text(paras), list(paras), {})[1]
        for word in record["words"]
        if LEXICAL.search(word["form"])
    ]


def with_texts(records: list[Json], texts: Texts | None) -> list[Json]:
    """Return the records of a version with the registered source texts.

    Each record gets the field `texts`: for the key of each source, the keys
    of the words of its text that have a letter or a digit, in text order.
    Without a source text, the records do not change.
    """
    if not texts:
        return records
    words = {name: source_words(paras) for name, paras in texts.items()}
    return [record | {"texts": words} for record in records]


def source_put(name: str, paras: Sequence[str]) -> Json:
    """Return the response of `source_put` for the key and the paragraphs of a source text."""
    count = len(source_words(paras))
    return {
        "schema": SCHEMA,
        "key": name,
        "words": count,
        "sha": sha(source_text(paras)),
        "text": f"Registered the text of the source {name}: {plural(count, 'word')}.",
    }


ELLIPSIS = re.compile(r"\.{2,}|\u2026")
"""A word that says that a quotation leaves out words of its source."""


def quoted_runs(record: Json, start: int, stop: int) -> list[list[str]]:
    """Return the runs of the words of a quotation, as keys.

    An ellipsis ends a run. Words in square brackets are words that the
    quotation adds: they end a run, and they are in no run. A punctuation mark
    is in no run, and it ends none.
    """
    runs: list[list[str]] = [[]]
    added = False
    for word in record["words"][start:stop]:
        form = word["form"]
        if form == "[":
            runs.append([])
            added = True
        elif form == "]":
            added = False
        elif added:
            continue
        elif ELLIPSIS.fullmatch(form):
            runs.append([])
        elif LEXICAL.search(form):
            runs[-1].append(key(form))
    return [run for run in runs if run]


def has_runs(runs: Sequence[Sequence[str]], words: Sequence[str]) -> bool:
    """Say whether some runs of words are in the words of a text, in their order."""
    place = 0
    for run in runs:
        starts = [
            start
            for start in range(place, len(words) - len(run) + 1)
            if list(words[start : start + len(run)]) == list(run)
        ]
        if not starts:
            return False
        place = starts[0] + len(run)
    return True


def misquoted(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of the quotations whose words are not in the text of their source.

    A citation is for a quotation when it is in a sentence that has a word of
    the quotation. The rule reads a quotation if it has a citation, and each
    source that its citations name has a registered text. The quotation is a
    hit if its runs of words are in the text of none of its sources.
    """
    hits: list[Hit] = []
    for number, record in enumerate(records):
        texts: Mapping[str, Sequence[str]] = record.get("texts", {})
        spans = sentences_of(record)
        placed = [(sentence_of(record, cite, spans), cite["key"]) for cite in citations_of(record)]
        for start, stop in quoted_spans(record):
            inside = [
                index
                for index, (first, after) in enumerate(spans)
                if max(first, start) < min(after, stop)
            ]
            cited = dict.fromkeys(name for place, name in placed if place in inside)
            known = [name for name in cited if name in texts]
            runs = quoted_runs(record, start, stop)
            complete = bool(known) and len(known) == len(cited)
            if complete and runs and not any(has_runs(runs, texts[name]) for name in known):
                why = f"the words are not in the registered text of the source @{known[0]}"
                hits.append((number, start, stop, why))
    return hits


def quotations_with_no_source(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of a quotation with no source, in the view of a reader.

    A place of the rule is an obligation of the kind `QUOTE`: a quotation with
    a word. It is a hit if the answer of the reader names no source. A place
    with a source, with no answer, or with a reason for no answer, is no hit.
    """
    hits: list[Hit] = []
    for number, record in enumerate(records):
        if "answers" not in record:
            continue
        for start, stop in quoted_spans(record):
            answer = answer_of(record, "QUOTE", start)
            if start < stop and "source" in answer and answer["source"] is None:
                hits.append((number, start, stop, "the text names no source for the quoted words"))
    return hits


def meets(first: reading.Place, second: reading.Place) -> bool:
    """Say whether two places of one paragraph have a word in common."""
    return first[0] == second[0] and first[1] < second[2] and second[1] < first[2]


def sentence_places(record: Json) -> list[reading.Place]:
    """Return the sentences of a paragraph, each as a place."""
    return [(record["para"], start, stop) for start, stop in sentences_of(record)]


@dataclass(frozen=True, slots=True)
class Links:
    """What the rules of the sentences of a paragraph read of the view of a reader."""

    order: Sequence[str]
    """The ids of the paragraphs, in the order of the text."""
    chains: Sequence[Json]
    units: Sequence[Json]
    answers: Mapping[str, Json]
    """Each answer of the reading with a body, by the id of its obligation."""
    gaps: Sequence[reading.Place]
    """The words about which the reading says nothing: those of each obligation of the document
    that the reading leaves with no answer, and those of each place where a narrow form raised
    no obligation."""

    def is_read(self, sentence: reading.Place) -> bool:
        """Say whether the reading says something about each word of a sentence that could link.

        The reading has an answer to each obligation at the words of the
        sentence, and the sentence has no silent place of a narrow form.
        """
        return not any(meets(sentence, gap) for gap in self.gaps)

    def chains_in(self, sentence: reading.Place) -> set[str]:
        """Return the chains of a sentence.

        They are the chains with a mention that has a word of the sentence,
        and the chains that the answers to the obligations `REF` at its words
        name.
        """
        mentioned = {
            chain["id"]
            for chain in self.chains
            if any(meets(sentence, reading.place_of(mention)) for mention in chain["mentions"])
        }
        referred = {
            answer["chain"]
            for name, answer in self.answers.items()
            if reading.key_parts(name)[1] == "REF"
            and answer["type"] == "chain"
            and meets(sentence, reading.first_word(name))
        }
        return mentioned | referred

    def ends_of(self, name: str) -> list[reading.Place]:
        """Return the ends of an answer.

        They are the first word of its obligation, the words of each unit
        that the answer names, and the words that it names.
        """
        kind, body = reading.key_parts(name)[1], self.answers[name]
        named = reading.body_units(kind, body)
        return [
            reading.first_word(name),
            *(reading.place_of(unit) for unit in self.units if unit["id"] in named),
            *reading.body_places(kind, body),
        ]

    def linked(self, first: reading.Place, second: reading.Place, besides: str = "") -> bool:
        """Say whether two sentences have a link.

        A link is a chain of the two, or an answer with an end in each of the
        two. The answer to the obligation `besides` is not read.
        """
        if self.chains_in(first) & self.chains_in(second):
            return True
        return any(
            any(meets(first, end) for end in ends) and any(meets(second, end) for end in ends)
            for ends in (self.ends_of(name) for name in self.answers if name != besides)
        )

    def is_before(self, sentence: reading.Place, place: reading.Place) -> bool:
        """Say whether a place comes before a sentence in the text.

        The place starts before the sentence, and it has no word of the
        sentence.
        """
        if place[0] not in self.order or meets(sentence, place):
            return False
        a, b = self.order.index(place[0]), self.order.index(sentence[0])
        return a < b or (a == b and place[1] < sentence[1])

    def introduces(self, sentence: reading.Place) -> bool:
        """Say whether a sentence introduces a chain or a proposition.

        A chain is new if it has a mention in the sentence and no mention
        before it. A proposition is new if a unit of the sentence expresses it
        and no unit before the sentence does.
        """
        for chain in self.chains:
            mentions = [reading.place_of(mention) for mention in chain["mentions"]]
            inside = any(meets(sentence, mention) for mention in mentions)
            if inside and not any(self.is_before(sentence, mention) for mention in mentions):
                return True
        earlier = {
            prop
            for unit in self.units
            if self.is_before(sentence, reading.place_of(unit))
            for prop in unit.get("props", [])
        }
        return any(prop not in earlier for prop in self.props_in(sentence))

    def props_in(self, sentence: reading.Place) -> list[str]:
        """Return the propositions that the units of a sentence express."""
        return [
            prop
            for unit in self.units
            if meets(sentence, reading.place_of(unit))
            for prop in unit.get("props", [])
        ]


def links_of(records: list[Json], lexicon: Json) -> Links | None:
    """Return what the rules of the sentences read of a view, if the view has a reading."""
    if not records or "answers" not in records[0]:
        return None
    answers: Json = {
        name: answer for record in records for name, answer in record["answers"].items()
    }
    view: Json = {"units": records[0]["units"], "answers": answers}
    asked, _ = obligations_of(records, [""] * len(records), lexicon)
    triggers = trigger_lists(lexicon)
    silent = [
        (record["para"], start, start + len(text.split(" ")))
        for record in records
        for start, _, text in oblig.raised_at(view_of(record, ""), triggers)[1]
    ]
    return Links(
        [record["para"] for record in records],
        records[0]["chains"],
        records[0]["units"],
        {name: answer for name, answer in answers.items() if "na" not in answer},
        [
            *(reading.place_of(item) for item in asked if reading.state_of(view, item) == "open"),
            *silent,
        ],
    )


def empty_closings(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of a closing sentence that adds nothing, in the view of a reader.

    The sentence is the last one of a paragraph of three sentences or more.
    Its units express propositions, and the sentence introduces no chain and
    no proposition. A sentence with an obligation that has no answer is no
    hit.
    """
    links = links_of(records, lexicon)
    if links is None:
        return []
    hits: list[Hit] = []
    for number, record in enumerate(records):
        sentences = sentence_places(record)
        if len(sentences) < CLOSING_SENTENCES:
            continue
        last = sentences[-1]
        if links.props_in(last) and links.is_read(last) and not links.introduces(last):
            hits.append(
                (
                    number,
                    last[1],
                    last[2],
                    "the last sentence of the paragraph introduces no chain and no proposition",
                )
            )
    return hits


def unconnected(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of two sentences in a row with no link, in the view of a reader.

    The hit is the second sentence. The rule reads a reading with chains, and
    two sentences whose obligations each have an answer.
    """
    links = links_of(records, lexicon)
    if links is None or not links.chains:
        return []
    why = "no chain and no answer of the reader joins the sentence to the sentence before it"
    return [
        (number, second[1], second[2], why)
        for number, record in enumerate(records)
        for first, second in itertools.pairwise(sentence_places(record))
        if links.is_read(first) and links.is_read(second) and not links.linked(first, second)
    ]


def empty_contrasts(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of a contrast between sentences with no other link, for a reader.

    The reader takes a connective as a contrast between sides in two
    sentences or more, and the sentence of the second side has no link to the
    sentence of another side: the answer to the connective is no link. The
    hit is the connective. The rule reads a reading with chains.
    """
    links = links_of(records, lexicon)
    if links is None or not links.chains:
        return []
    sentences = [sentence for record in records for sentence in sentence_places(record)]
    units = {unit["id"]: reading.place_of(unit) for unit in links.units}

    def sentence_of(side: Json | str) -> reading.Place | None:
        """Return the sentence in which a side of a relation starts."""
        place = units.get(side) if isinstance(side, str) else reading.place_of(side)
        if place is None:
            return None
        found = [item for item in sentences if meets(item, (place[0], place[1], place[1] + 1))]
        return found[0] if found else None

    asked, _ = obligations_of(records, [""] * len(records), lexicon)
    why = "no chain and no other answer of the reader joins the sentences of the two sides"
    hits: list[Hit] = []
    for number, record in enumerate(records):
        for item in asked:
            answer = links.answers.get(item["id"], {})
            if item["para"] != record["para"] or item["kind"] != "CONN":
                continue
            if answer.get("type") != "contrast":
                continue
            own = sentence_of(answer["to"])
            others = [sentence_of(side) for side in answer["from"]]
            apart = [other for other in others if other is not None and other != own]
            if own is None or not apart or not all(map(links.is_read, [own, *apart])):
                continue
            if not any(links.linked(own, other, item["id"]) for other in apart):
                hits.append((number, item["span"][0], item["span"][1], why))
    return hits


def units_in_order(records: Sequence[Json]) -> list[Json]:
    """Return the units of the reading of a view, in the order of the text.

    The order is that of the paragraphs of the document, and in a paragraph
    that of the first words: two units with one first word keep the order of
    the reading. A view with no reading has no unit.
    """
    if not records or "units" not in records[0]:
        return []
    units: list[Json] = records[0]["units"]
    return [
        unit
        for record in records
        for unit in sorted(
            (item for item in units if item["para"] == record["para"]),
            key=lambda item: int(item["span"][0]),
        )
    ]


def unit_of_word(record: Json, word: int) -> Json | None:
    """Return the unit of a word of a paragraph, in the view of a reader.

    It is the shortest unit of the reading that has the word. Of two such
    units with one length, it is the first one in the reading. A word in no
    unit has none.
    """
    having = [
        unit
        for unit in record["units"]
        if unit["para"] == record["para"] and unit["span"][0] <= word < unit["span"][1]
    ]
    return min(having, key=lambda unit: int(unit["span"][1] - unit["span"][0]), default=None)


def asserted(find: Detector) -> Detector:
    """Return the detector of the hits of `find` in what the author asserts, for a reader.

    A hit stays if the unit of its first word has the force `assert` and the
    author holds it. A hit at a word of no unit stays too, because the reading
    says nothing about the word. A view with no reading keeps each hit.
    """

    def found(records: list[Json], lexicon: Json) -> list[Hit]:
        hits = find(records, lexicon)
        if not records or "units" not in records[0]:
            return hits
        kept: list[Hit] = []
        for hit in hits:
            unit = unit_of_word(records[hit[0]], hit[1])
            if unit is None or (unit["force"], unit["holder"]) == ("assert", "author"):
                kept.append(hit)
        return kept

    return found


def unit_hit(records: Sequence[Json], unit: Json, why: str) -> Hit:
    """Return the hit of a rule at the words of a unit."""
    number = [record["para"] for record in records].index(unit["para"])
    return (number, unit["span"][0], unit["span"][1], why)


def restated(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of a point that the text says again and again, in the view of a reader.

    More than `RESTATED_LIMIT` units with the force `assert` express one
    proposition, and the units of the first block and of the last block of
    the kind `para` do not count. The hits are the units after the first
    `RESTATED_LIMIT` ones, for each such proposition in the order of its first
    unit.
    """
    paras = [
        record["para"] for record in records if BLOCK_KINDS.get(record["sha"], "para") == "para"
    ]
    ends = {*paras[:1], *paras[-1:]}
    asserting = [
        unit
        for unit in units_in_order(records)
        if unit["force"] == "assert" and unit["para"] not in ends
    ]
    props = dict.fromkeys(prop for unit in asserting for prop in unit.get("props", []))
    return [
        unit_hit(
            records,
            unit,
            f"more than {RESTATED_LIMIT} units assert the proposition {prop} outside the first "
            "paragraph and the last paragraph",
        )
        for prop in props
        for unit in [unit for unit in asserting if prop in unit.get("props", [])][RESTATED_LIMIT:]
    ]


def signposts(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of the units about the text, in the view of a reader.

    Each unit with the force `meta` is a hit.
    """
    return [
        unit_hit(records, unit, "a unit about the text")
        for unit in units_in_order(records)
        if unit["force"] == "meta"
    ]


def previews_with_recaps(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of a paragraph with a preview and a recap, in the view of a reader.

    The paragraph has a unit with the force `promise` and a unit with the
    force `recall`. The hit has the words from the first of these units to
    the last one.
    """
    why = "the paragraph says what the text does later, and it brings back what the text said"
    hits: list[Hit] = []
    for number, record in enumerate(records):
        own = [
            unit
            for unit in units_in_order(records)
            if unit["para"] == record["para"] and unit["force"] in {"promise", "recall"}
        ]
        if {unit["force"] for unit in own} == {"promise", "recall"}:
            stop = max(unit["span"][1] for unit in own)
            hits.append((number, own[0]["span"][0], stop, why))
    return hits


def dismissed(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of a point that the text grants and then leaves, in the view of a reader.

    A unit of the author has the force `concede`, the next unit is an
    assertion of the author, each of the two expresses a proposition, and no
    step of the map replies. A step replies if a proposition that the text
    grants is one of its premises, if it attacks a step in which such a
    proposition takes part, or if a proposition of the assertion takes part
    in it. A map with no step says nothing about a reply. The hit is the unit
    that grants the point.
    """
    units = units_in_order(records)
    if not units:
        return []
    own: Json = records[0]["map"]
    steps: dict[str, Json] = {step["id"]: step for step in own["steps"]}

    def parts(step: Json) -> set[str]:
        """Return the premises and the conclusion of a step."""
        return {*step["prems"], step["concl"]}

    def replies(step: Json, granted: set[str], asserted: set[str]) -> bool:
        """Say whether a step replies to the point that a unit grants."""
        attacked = [
            steps[attack["tgt"]]
            for attack in own["attacks"]
            if attack["src"] == step["id"] and attack["tgt"] in steps
        ]
        return bool(
            granted & set(step["prems"])
            or any(granted & parts(target) for target in attacked)
            or asserted & parts(step)
        )

    hits: list[Hit] = []
    for unit, after in itertools.pairwise(units):
        granted, asserted = set(unit.get("props", [])), set(after.get("props", []))
        is_pair = (unit["force"], after["force"]) == ("concede", "assert") and (
            unit["holder"],
            after["holder"],
        ) == ("author", "author")
        if not (is_pair and granted and asserted and steps):
            continue
        if not any(replies(step, granted, asserted) for step in steps.values()):
            hits.append(
                unit_hit(
                    records,
                    unit,
                    "the text grants the point and then asserts something, and no step of the "
                    "map replies",
                )
            )
    return hits


def stacked_analogies(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of analogies in a row, in the view of a reader.

    `ANALOGY_RUN` units or more in a row of one paragraph have the force
    `exemplify`, and each of them expresses a premise of a step with the
    scheme `analogy`. The hit has the words from the first of these units to
    the last one.
    """
    units = units_in_order(records)
    if not units:
        return []
    premises = {
        prem
        for step in records[0]["map"]["steps"]
        if step.get("scheme") == "analogy"
        for prem in step["prems"]
    }

    def is_analogy(unit: Json) -> bool:
        return unit["force"] == "exemplify" and bool(premises & set(unit.get("props", [])))

    hits: list[Hit] = []
    for number, record in enumerate(records):
        own = [unit for unit in units if unit["para"] == record["para"]]
        for found, group in itertools.groupby(own, key=is_analogy):
            run = list(group)
            if found and len(run) >= ANALOGY_RUN:
                stop = max(unit["span"][1] for unit in run)
                why = f"{ANALOGY_RUN} analogies or more in a row"
                hits.append((number, run[0]["span"][0], stop, why))
    return hits


def repeated_openings(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of three sentences or more in a row with the same first two words."""
    hits: list[Hit] = []
    for number, record in enumerate(records):
        spans = sentences_of(record)
        openings = [sentence_keys(record, span)[:2] for span in spans]
        for first, after in runs(openings):
            words = openings[first]
            if len(words) > 1 and after - first >= REPEATS:
                why = f'{after - first} sentences open with "{words[0]} {words[1]}"'
                hits.append((number, spans[first][0], spans[after - 1][1], why))
    return hits


def semicolon_chains(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of a sentence with two semicolons or more."""
    hits: list[Hit] = []
    for number, record in enumerate(records):
        for start, stop in sentences_of(record):
            count = sum(1 for word in record["words"][start:stop] if word["form"] == ";")
            if count > 1:
                hits.append((number, start, stop, f"{count} semicolons in one sentence"))
    return hits


def has_end(record: Json, span: tuple[int, int]) -> bool:
    """Say whether a sentence ends in an end mark. A title does not."""
    return record["words"][span[1] - 1]["form"] in END_MARKS


def short_sentences(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of a sentence of at most 4 words in a paragraph of more sentences."""
    hits: list[Hit] = []
    for number, record in enumerate(records):
        spans = sentences_of(record)
        for span in spans if len(spans) > 1 else []:
            count = len(sentence_keys(record, span))
            if has_end(record, span) and 0 < count <= EFFECT_WORDS:
                hits.append((number, *span, f"a sentence of {plural(count, 'word')}"))
    return hits


def short_paragraphs(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of a paragraph of one sentence with at most 8 words.

    A heading, a list item, a block quotation and a footnote definition are
    not paragraphs.
    """
    hits: list[Hit] = []
    for number, record in enumerate(records):
        spans = sentences_of(record)
        short = len(spans) == 1 and has_end(record, spans[0]) and is_short(record, spans[0])
        if short and is_paragraph(record):
            count = len(sentence_keys(record, spans[0]))
            why = f"a paragraph of one sentence with {plural(count, 'word')}"
            hits.append((number, *spans[0], why))
    return hits


def opening_emphasis(record: Json) -> Json | None:
    """Return the span of emphasis or of strong emphasis at the start of the content of a block.

    The content starts at the first token, or at the first span that is no
    marker of the block.
    """
    spans = [span for span in BLOCK_SPANS.get(record["sha"], []) if span["type"] != "marker"]
    starts = [token["start"] for token in record["tokens"]] + [span["start"] for span in spans]
    first = min(starts, default=-1)
    at_start = [span for span in spans if span["start"] == first]
    return next((span for span in at_start if span["type"] in EMPHASIS), None)


def emphasis_at_start(kind: str, *types: str) -> Detector:
    """Return the detector of the blocks of a kind that start with emphasis of one of some types.

    The hit is the words of the emphasis. Emphasis with no word gives no hit.
    """

    def find(records: list[Json], _lexicon: Json) -> list[Hit]:
        hits: list[Hit] = []
        for number, record in enumerate(records):
            span = opening_emphasis(record)
            if span is None or span["type"] not in types:
                continue
            if BLOCK_KINDS.get(record["sha"], "para") != kind:
                continue
            tokens = [record["tokens"][word["tok"]] for word in record["words"]]
            inside = [
                word["w"]
                for word, token in zip(record["words"], tokens, strict=True)
                if span["start"] <= token["start"] and token["end"] <= span["end"]
            ]
            if inside:
                why = f"{EMPHASIS[span['type']]} at the start of {BLOCK_NAMES[kind]}"
                hits.append((number, inside[0], inside[-1] + 1, why))
        return hits

    return find


def citations_of(record: Json) -> list[Json]:
    """Return the citations of a block of text, in text order.

    A citation in brackets has a locator if its text outside its keys has a
    mark of a locator. A key with no brackets has its locator in brackets
    after it.
    """
    text = BLOCK_TEXTS.get(record["sha"], "").encode()
    found: list[Json] = []
    for span in BLOCK_SPANS.get(record["sha"], []):
        if span["type"] != "cite":
            continue
        cite = text[span["start"] : span["end"]].decode()
        after = re.match(r" *\[([^\]]*)\]", text[span["end"] :].decode())
        bracketed = cite.startswith("[")
        outside = CITATION_KEY.sub("", cite) if bracketed else (after.group(1) if after else "")
        key = cast("re.Match[str]", CITATION_KEY.search(cite)).group()[1:]
        located = LOCATOR.search(outside) is not None
        found.append(span | {"key": key, "bracketed": bracketed, "located": located})
    return found


def sentence_of(record: Json, cite: Json, spans: list[tuple[int, int]]) -> int | None:
    """Return the number of the sentence of a citation.

    Between two words of one sentence, the citation is of that sentence.
    Between two sentences, a citation in brackets is of the sentence before
    it, and a key with no brackets is of the sentence after it.
    """
    starts = [record["tokens"][word["tok"]]["start"] for word in record["words"]]
    before = [number for number, start in enumerate(starts) if start < cite["start"]]
    after = [number for number, start in enumerate(starts) if start >= cite["end"]]
    near = [before[-1:], after[:1]] if cite["bracketed"] else [after[:1], before[-1:]]
    holding = [
        number
        for words in near
        for word in words
        for number, (first, stop) in enumerate(spans)
        if first <= word < stop
    ]
    return holding[0] if holding else None


def unlocated(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of the quotations whose citation has no locator.

    A sentence with quoted words and with a citation is a hit if no citation
    of the sentence has a locator. The hit is the quoted words of the
    sentence: those of its first quotation.
    """
    hits: list[Hit] = []
    for number, record in enumerate(records):
        spans = sentences_of(record)
        placed = [(sentence_of(record, cite, spans), cite) for cite in citations_of(record)]
        for index, (first, stop) in enumerate(spans):
            here = [cite for place, cite in placed if place == index]
            quoted = [
                (max(first, start), min(stop, after))
                for start, after in quoted_spans(record)
                if max(first, start) < min(stop, after)
            ]
            if here and quoted and not any(cite["located"] for cite in here):
                why = f"the citation @{here[0]['key']} has no page or section"
                hits.append((number, *quoted[0], why))
    return hits


def headings(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of the headings with a word: the words of the heading, and its level."""
    return [
        (number, 0, len(record["words"]), f"level {BLOCK_LEVELS[record['sha']]}")
        for number, record in enumerate(records)
        if BLOCK_KINDS.get(record["sha"]) == "heading" and record["words"]
    ]


def is_inside(inner: Hit, outer: Hit) -> bool:
    """Say whether the words of one hit are words of another hit, in one paragraph."""
    return inner[0] == outer[0] and outer[1] <= inner[1] and inner[2] <= outer[2]


def scale_terms(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the terms of the estimative scale, each with its column as the reason.

    A term inside a longer term, such as `likely` in `very likely`, is not a
    term of its own.
    """
    found: list[Hit] = [
        (*hit, f"class {column}")
        for column in SCALE_COLUMNS
        for hit in hits_of(column, set(), records, lexicon)
    ]
    return [
        term
        for term in found
        if not any(is_inside(term, other) and term[:3] != other[:3] for other in found)
    ]


def mixed_scale(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the terms of the column that is not the column of the first term of the document."""
    terms = sorted(scale_terms(records, lexicon), key=lambda hit: hit[:3])
    first = terms[0][3] if terms else ""
    return [
        (*term[:3], f"{term[3]} in a document that starts with {first}")
        for term in terms
        if term[3] != first
    ]


def with_confidence(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of a term of the scale and a level of confidence in one sentence.

    A hit is the words from the first of them to the last.
    """
    terms = scale_terms(records, lexicon)
    levels: list[Hit] = [(*hit, "") for hit in hits_of("confidence", set(), records, lexicon)]
    why = "a term of the estimative scale and a level of confidence in one sentence"
    hits: list[Hit] = []
    for number, record in enumerate(records):
        for start, stop in sentences_of(record):
            sentence: Hit = (number, start, stop, "")
            both = [[hit for hit in kind if is_inside(hit, sentence)] for kind in (terms, levels)]
            if all(both):
                found = both[0] + both[1]
                hits.append(
                    (number, min(hit[1] for hit in found), max(hit[2] for hit in found), why)
                )
    return hits


def certainty_words(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the members of the class `certainty` that are not a part of a term of the scale."""
    terms = scale_terms(records, lexicon)
    words: list[Hit] = [
        (*hit, "class certainty") for hit in hits_of("certainty", set(), records, lexicon)
    ]
    return [word for word in words if not any(is_inside(word, term) for term in terms)]


def runs_of(keys: list[str], size: int) -> list[str]:
    """Return each run of `size` keys that follow each other, as one text."""
    return [" ".join(keys[place : place + size]) for place in range(len(keys) - size + 1)]


def duplicates(records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return the hits of duplicated text.

    A paragraph is a hit if it shares half or more of its runs of 5 words with
    an earlier paragraph, and the earlier paragraph shares half or more of its
    runs with it. A run of 12 words or more that is in the text for the second
    time is a hit too, but not in a paragraph with a hit of the first kind. A
    run of words is a run of the keys of the words with a letter or a digit.
    """
    lexical = [
        [word for word in record["words"] if LEXICAL.search(word["form"])] for record in records
    ]
    keys = [[key(word["form"]) for word in words] for words in lexical]
    shared = [set(runs_of(paragraph, SHARED_RUN)) for paragraph in keys]
    hits: list[Hit] = []
    copies: set[int] = set()
    for number, runs in enumerate(shared):
        for earlier in range(number):
            common = len(runs & shared[earlier])
            if common and 2 * common >= max(len(runs), len(shared[earlier])):
                why = f"shares {common} runs of {SHARED_RUN} words with {records[earlier]['para']}"
                hits.append((number, 0, len(records[number]["words"]), why))
                copies.add(number)
                break
    first: dict[str, int] = {}
    for number, paragraph in enumerate(keys):
        again: list[tuple[int, int]] = []
        for place, run in enumerate(runs_of(paragraph, REPEATED_RUN)):
            if run in first:
                again.append((place, first[run]))
            first.setdefault(run, number)
        starts = [
            spot
            for spot, (place, _) in enumerate(again)
            if spot == 0 or again[spot - 1][0] != place - 1
        ]
        for start, after in itertools.pairwise([*starts, len(again)]):
            if number in copies:
                break
            begin, end = again[start][0], again[after - 1][0] + REPEATED_RUN - 1
            source = records[again[start][1]]["para"]
            why = f"a run of {end - begin + 1} words repeats words of {source}"
            hits.append((number, lexical[number][begin]["w"], lexical[number][end]["w"] + 1, why))
    return hits


def flat_rhythm(records: list[Json]) -> list[str]:
    """Return the reason for a finding of flat rhythm, or no reason.

    The document has 12 sentences or more with a word, and the coefficient of
    variation of their lengths, which is the standard deviation divided by
    the mean, is under 0.35.
    """
    lengths = [
        len(sentence_keys(record, span))
        for record in records
        for span in sentences_of(record)
        if sentence_keys(record, span)
    ]
    if len(lengths) < RHYTHM_SENTENCES:
        return []
    mean = Fraction(sum(lengths), len(lengths))
    variance = Fraction(sum(length * length for length in lengths), len(lengths)) - mean * mean
    flat = variance < (FLAT_RHYTHM * mean) ** 2
    return ["the lengths of the sentences vary by less than 35% of their mean"] if flat else []


def ordinal_runs(records: list[Json], lexicon: Json) -> list[Hit]:
    """Return the hits of a list that is written as prose.

    A hit is three sentences or more of one paragraph in a row that open with
    a word of the class `ordinal`. Three paragraphs or more in a row that open
    with such a word give a hit too: the ordinal of the first paragraph.
    """
    ordinal = forms_of(lexicon, "ordinal")
    hits: list[Hit] = []
    for number, record in enumerate(records):
        spans = sentences_of(record)
        opens = [opens_with(record, span, ordinal) for span in spans]
        hits += [
            (
                number,
                spans[first][0],
                spans[after - 1][1],
                f"{after - first} sentences open with an ordinal",
            )
            for first, after in runs(opens)
            if opens[first] and after - first >= REPEATS
        ]
    starts = [
        is_paragraph(record) and opens_with(record, sentences_of(record)[0], ordinal)
        for record in records
    ]
    for first, after in runs(starts):
        if starts[first] and after - first >= REPEATS:
            words = records[first]["words"]
            place = next(word["w"] for word in words if LEXICAL.search(word["form"]))
            hits.append(
                (first, place, place + 1, f"{after - first} paragraphs open with an ordinal")
            )
    return hits


def no_hit(_records: list[Json], _lexicon: Json) -> list[Hit]:
    """Return no hit: the second detector of a rule that has one reaction."""
    return []


TECHNICAL = "If the word is a term of the field, register it as technical."


SENTENCE_RULES = (
    "STY-S02",
    "STY-S03",
    "STY-S04",
    "STY-S05",
    "STY-P01",
    "STY-P03",
    "STY-P04",
    "STY-P05",
    "STY-P06",
    "STY-C07",
    "STY-E03",
    "STY-Q03",
)
"""The rules that read the sentences. For them, this build reads the syntax layer: with a
syntax annotation in force, the sentences are those of the annotation."""


def catalogue() -> list[Json]:
    """Return the style rules of the executable, each with its pack, in the order of the packs.

    The field `built` of a rule holds the refining layers that this build reads for it.
    """
    return [
        {"pack": pack_of(rule["id"])}
        | ({"built": ["syntax"]} if rule["id"] in SENTENCE_RULES else {})
        | rule
        for rule in rules_of_the_build()
    ]


def pack_of(rule: str) -> str:
    """Return the pack of a rule, by its id (the specification, appendix A).

    The pack `clarity` holds the rules `STY-S10` and later, and `STY-P04` and
    later. Each other rule is in the pack of its letter.
    """
    letter, number = rule[4], int(rule[5:])
    return "clarity" if number >= CLARITY_FROM.get(letter, number + 1) else PACK_OF[letter]


def reads(rule: Json, layer: str) -> bool:
    """Say whether this build reads a layer for a rule.

    The rule needs the layer, or the layer refines it and this build reads it.
    """
    return layer in rule.get("built", []) or layer in needed_by(rule)


def reads_syntax(rule: Json) -> bool:
    """Say whether this build reads the syntax layer for a rule."""
    return reads(rule, "syntax")


def reads_reading(rule: Json) -> bool:
    """Say whether this build reads a reading for a rule."""
    return reads(rule, "reading")


def sound_readings(records: Sequence[Json], stored: Mapping[str, Json]) -> list[Json]:
    """Return the well-formed readings of a version, in the order of the names of the readers.

    `stored` has the record of the reading of each reader. A reading of the
    result is the part of a stored reading that is current for the paragraphs
    of `records`, if this part has no fault of its form.
    """
    shape = reading.Text(
        [record["para"] for record in records],
        {record["para"]: len(record["words"]) for record in records},
    )
    stamps = {record["para"]: str(record["sha"]) for record in records}
    current = [reading.current(stored[name], stamps.get)[0] for name in sorted(stored)]
    return [source for source in current if not reading.form_faults(shape, source)]


def read_by(records: Sequence[Json], source: Json) -> list[Json]:
    """Return the records of a version as the reader of a reading reads the version.

    Each record gets, in the field `answers`, the answers of the reading
    `source` to the obligations of its paragraph, in the field `chains` the
    chains of the reading, in the field `units` its units, and in the field
    `map` its argument map.
    """
    return [
        record
        | {
            "answers": {
                name: answer
                for name, answer in source["answers"].items()
                if reading.key_parts(name)[0] == record["para"]
            },
            "chains": source["chains"],
            "units": source["units"],
            "map": reading.map_of(source),
        }
        for record in records
    ]


def unread_paras(records: Sequence[Json], sources: Sequence[Json]) -> list[str]:
    """Return the paragraphs with a word that none of the readings reads, in text order."""
    read = {para for source in sources for para in reading.scope_of(source)}
    return [record["para"] for record in records if record["words"] and record["para"] not in read]


def gaps_of(records: Sequence[Json]) -> list[str]:
    """Return the paragraphs with a word and with no annotation in force, in text order."""
    return [record["para"] for record in records if record["words"] and "reader" not in record]


def is_covered(records: Sequence[Json]) -> bool:
    """Say whether each paragraph with a word has a syntax annotation in force."""
    return any("reader" in record for record in records) and not gaps_of(records)


def rules_of_the_build() -> list[Json]:
    """Return the style rules of the executable, in the order of the catalogue.

    The fields `repair`, `find`, `strong`, `whole` and `refines` describe a
    rule for this module; a response does not have them. `find` is the
    detector of the rule, and `refines` names the layers that refine the rule.
    `strong` is a second detector with a severity of its own. `whole` gives
    the reasons for a finding about the document as a whole. `in_quotations`
    says that the rule reads the inside of a quotation. `off` says that the
    rule is off by default.
    """
    return [
        {
            "id": "STY-W01",
            "title": "Emphasis adverb",
            "severity": "ban",
            "repair": "Remove the adverb, or state what the emphasis stands for.",
            "find": of_classes("emphasis-adverb"),
        },
        {
            "id": "STY-W02",
            "title": "Stock vocabulary",
            "severity": "ban",
            "repair": "Use a plain word, or remove the word.",
            "find": of_classes("stock"),
        },
        {
            "id": "STY-W03",
            "title": "Grand noun",
            "severity": "ban",
            "repair": f"Name the thing itself. {TECHNICAL}",
            "find": of_classes("grand-noun", exempt_technical=True),
        },
        {
            "id": "STY-W04",
            "title": "Doing work",
            "severity": "ban",
            "repair": "Say what the thing does.",
            "find": doing_work_refined,
            "refines": ["syntax"],
            "built": ["syntax"],
        },
        {
            "id": "STY-W05",
            "title": "Force word",
            "severity": "ban",
            "repair": f"Say what one claim does to the other. {TECHNICAL}",
            "find": of_classes("force-word", exempt_technical=True),
        },
        {
            "id": "STY-W06",
            "title": "Copula substitute",
            "severity": "ban",
            "repair": 'Use a form of "be".',
            "find": copula_substitutes,
            "refines": ["syntax"],
            "built": ["syntax"],
        },
        {
            "id": "STY-W07",
            "title": "Sincerity marker",
            "severity": "ban",
            "repair": "Remove the marker.",
            "find": of_classes("sincerity"),
        },
        {
            "id": "STY-W08",
            "title": "Intensifiers",
            "severity": "warn",
            "budget": {"limit": 1, "per": 200},
            "repair": "Remove the intensifier, or state the degree with a fact.",
            "find": of_classes("intensifier"),
        },
        {
            "id": "STY-W09",
            "title": "Adverb load",
            "severity": "warn",
            "budget": {"limit": 2, "per": 100},
            "repair": "Remove the adverb, or use a verb or a noun that says it.",
            "find": adverb_load,
            "needs": "syntax",
        },
        {
            "id": "STY-S01",
            "title": "Denial then correction",
            "severity": "warn",
            "repair": (
                "State the claim of the correction without the denial, or name who holds the "
                "denied claim."
            ),
            "find": denials(by_nobody=False),
            "strong": ("ban", denials(by_nobody=True)),
            "needs": "reading",
        },
        {
            "id": "STY-S02",
            "title": "Countdown of denials",
            "severity": "ban",
            "repair": "State the positive claim first.",
            "find": countdown,
            "refines": ["syntax"],
        },
        {
            "id": "STY-S03",
            "title": "Question answered at once",
            "severity": "ban",
            "repair": "State the answer as a claim.",
            "find": answered,
            "refines": ["syntax", "reading"],
            "built": ["syntax", "reading"],
        },
        {
            "id": "STY-S04",
            "title": "Repeated openings",
            "severity": "ban",
            "repair": "Vary the openings, or join the sentences.",
            "find": repeated_openings,
            "refines": ["syntax"],
        },
        {
            "id": "STY-S05",
            "title": "Triad or semicolon chain",
            "severity": "warn",
            "repair": "Divide the sentence.",
            "budget": {"limit": 1, "per": 300},
            "find": triads,
            "strong": ("warn", semicolon_chains),
            "refines": ["syntax"],
        },
        {
            "id": "STY-S06",
            "title": "Filler transition",
            "severity": "ban",
            "repair": "Start with the claim itself.",
            "find": of_classes("throat"),
        },
        {
            "id": "STY-S07",
            "title": "Trailing participle",
            "severity": "ban",
            "repair": (
                "State the point of the clause in a sentence of its own, or remove the clause."
            ),
            "find": trailing_participles,
            "needs": "syntax",
        },
        {
            "id": "STY-S08",
            "title": "Range without a scale",
            "severity": "warn",
            "repair": (
                "Name the things that the text speaks of, or give the scale that joins the two "
                "ends."
            ),
            "find": ranges_with_no_scale,
            "needs": "reading",
        },
        {
            "id": "STY-S09",
            "title": "Gerund fragment",
            "severity": "ban",
            "repair": "Join the fragment to the sentence before it, or give it a finite verb.",
            "find": gerund_fragments,
            "needs": "syntax",
        },
        {
            "id": "STY-P01",
            "title": "Short sentence for effect",
            "severity": "warn",
            "budget": {"limit": 1, "per": 300},
            "repair": "Join the sentence to the sentence before it or after it.",
            "find": short_sentences,
            "strong": ("ban", short_paragraphs),
            "refines": ["syntax"],
        },
        {
            "id": "STY-P02",
            "title": "Short abstract claim",
            "severity": "ban",
            "repair": "Give the grounds of the claim, or remove the sentence.",
            "find": short_claims,
            "needs": "syntax",
            "refines": ["reading"],
            "built": ["reading"],
        },
        {
            "id": "STY-P03",
            "title": "List written as prose",
            "severity": "warn",
            "repair": "Write a list, or connect the points in prose.",
            "find": ordinal_runs,
            "refines": ["syntax"],
        },
        {
            "id": "STY-T01",
            "title": "False suspense",
            "severity": "ban",
            "repair": "State the point.",
            "find": of_classes("suspense"),
        },
        {
            "id": "STY-T02",
            "title": "Classroom frame",
            "severity": "ban",
            "repair": "Start the analysis; do not announce it.",
            "find": of_classes("classroom"),
        },
        {
            "id": "STY-T03",
            "title": "Analogy frame",
            "severity": "warn",
            "repair": "State the claim; add the analogy only if it gives new information.",
            "find": of_classes("analogy"),
        },
        {
            "id": "STY-T04",
            "title": "Invitation to imagine",
            "severity": "ban",
            "repair": "State the case as a supposition.",
            "find": of_classes("imagine"),
        },
        {
            "id": "STY-T05",
            "title": "Asserted obviousness",
            "severity": "warn",
            "repair": "Remove the word, or give the reason.",
            "find": marked_claims("obvious", supported=True),
            "strong": ("ban", marked_claims("obvious", supported=False)),
            "refines": ["reading"],
            "built": ["reading"],
        },
        {
            "id": "STY-T06",
            "title": "Inflated stakes",
            "severity": "ban",
            "repair": "State the fact that makes the thing important.",
            "find": modified(("significance", "vague"), ("scope", "trend")),
            "refines": ["syntax"],
            "built": ["syntax"],
        },
        {
            "id": "STY-T07",
            "title": "Vague attribution",
            "severity": "ban",
            "repair": "Name the source, or give a citation of it.",
            "find": vague_attributions,
            "needs": "syntax",
        },
        {
            "id": "STY-T08",
            "title": "Coined label",
            "severity": "warn",
            "repair": (
                "Say in plain words what the label names, or define the label at its first use."
            ),
            "find": coined_labels(undefined=False),
            "strong": ("ban", coined_labels(undefined=True)),
            "needs": "syntax",
            "refines": ["reading"],
            "built": ["reading"],
        },
        {
            "id": "STY-T09",
            "title": "Hype or filler",
            "severity": "ban",
            "repair": "Remove the words, or give the fact that they stand for.",
            "find": of_classes("hype", "filler"),
        },
        {
            "id": "STY-T10",
            "title": "Staged candour",
            "severity": "warn",
            "repair": "Remove the frame and state the point.",
            "find": of_classes("candour"),
        },
        {
            "id": "STY-C01",
            "title": "Announced conclusion",
            "severity": "ban",
            "repair": "State the conclusion; do not announce it.",
            "find": of_classes("conclusion"),
        },
        {
            "id": "STY-C02",
            "title": "Duplicated text",
            "severity": "ban",
            "repair": "Remove the second copy, or refer to the first place.",
            "find": duplicates,
        },
        {
            "id": "STY-C03",
            "title": "Point restated",
            "severity": "warn",
            "repair": (
                "Say the point one time in the body of the text, or say something new about it."
            ),
            "find": restated,
            "needs": "reading",
        },
        {
            "id": "STY-C04",
            "title": "Signposting at every level",
            "severity": "warn",
            "budget": {"limit": 1, "per": 250},
            "repair": "Remove the signpost, or keep one signpost for each part of the text.",
            "find": signposts,
            "strong": ("warn", previews_with_recaps),
            "needs": "reading",
        },
        {
            "id": "STY-C05",
            "title": "Concession dismissed",
            "severity": "warn",
            "repair": (
                "Say what follows from the point that the text grants, or say why the point "
                "does not count against the claim."
            ),
            "find": dismissed,
            "needs": "reading",
        },
        {
            "id": "STY-C06",
            "title": "Stacked analogies",
            "severity": "warn",
            "repair": (
                "Keep the analogy that does the most work, and state the point in plain words."
            ),
            "find": stacked_analogies,
            "needs": "reading",
        },
        {
            "id": "STY-C07",
            "title": "Flat rhythm",
            "severity": "note",
            "repair": "Vary the length of the sentences.",
            "find": no_hit,
            "whole": flat_rhythm,
            "refines": ["syntax"],
        },
        {
            "id": "STY-S10",
            "title": "Agentless passive",
            "severity": "warn",
            "repair": "Name who does the action, or say why the agent is not important.",
            "budget": {"limit": 1, "per": 10, "unit": "clauses"},
            "find": agentless_passives,
            "needs": "syntax",
        },
        {
            "id": "STY-S11",
            "title": "Action hidden in a noun",
            "severity": "warn",
            "repair": "Use a verb for the action: say who does what.",
            "find": hidden_actions,
            "needs": "syntax",
        },
        {
            "id": "STY-S12",
            "title": "Inanimate actor",
            "severity": "warn",
            "repair": "Name the person who does the action, or use a verb for what the thing does.",
            "find": inanimate_actors,
            "needs": ("syntax", "reading"),
        },
        {
            "id": "STY-S13",
            "title": "Late subject",
            "severity": "warn",
            "repair": "Move the subject to the start of the sentence, or divide the sentence.",
            "find": late_subjects,
            "needs": "syntax",
        },
        {
            "id": "STY-S14",
            "title": "Stacked asides",
            "severity": "warn",
            "repair": "Divide the sentence, or remove an aside.",
            "find": stacked_asides,
            "needs": "syntax",
        },
        {
            "id": "STY-S15",
            "title": "Noun stack",
            "severity": "warn",
            "repair": (
                "Show how the nouns relate, with a preposition or a verb. If a noun is a term "
                "of the field, register it as technical."
            ),
            "find": noun_stacks,
            "needs": "syntax",
        },
        {
            "id": "STY-S16",
            "title": "Dramatic dash or colon",
            "severity": "ban",
            "repair": (
                "Write two sentences, or join the clauses with a word that says how they relate."
            ),
            "find": dramatic_marks("dash"),
            "strong": ("warn", dramatic_marks("colon")),
            "needs": "syntax",
        },
        {
            "id": "STY-S17",
            "title": "Cleft for emphasis",
            "severity": "warn",
            "repair": "State the point directly, with its subject first.",
            "find": clefts,
            "needs": "syntax",
        },
        {
            "id": "STY-S18",
            "title": "Bare relative clause",
            "severity": "warn",
            "repair": (
                "Use a modifier before the noun in the place of the clause, or let the clause "
                "say more."
            ),
            "find": bare_relatives,
            "needs": "syntax",
        },
        {
            "id": "STY-P04",
            "title": "Closing sentence adds nothing",
            "severity": "warn",
            "repair": "Remove the sentence, or say something new in it.",
            "find": empty_closings,
            "needs": "reading",
            "refines": ["syntax"],
        },
        {
            "id": "STY-P05",
            "title": "Unconnected neighbours",
            "severity": "warn",
            "repair": (
                "Say how the sentence follows from the sentence before it, or start a new "
                "paragraph."
            ),
            "find": unconnected,
            "needs": "reading",
            "refines": ["syntax"],
        },
        {
            "id": "STY-P06",
            "title": "Contrast with nothing",
            "severity": "warn",
            "repair": "Say what the sentence is in contrast with, or use another connective.",
            "find": empty_contrasts,
            "needs": "reading",
            "refines": ["syntax"],
        },
        {
            "id": "STY-F01",
            "title": "Em dashes",
            "severity": "ban",
            "budget": {"limit": 2},
            "repair": "Use a comma, a colon or two sentences.",
            "find": of_classes("em-dash"),
            "in_quotations": True,
        },
        {
            "id": "STY-F02",
            "title": "Bold opening of a list item",
            "severity": "ban",
            "repair": "Remove the strong emphasis, and write the item as a sentence.",
            "find": emphasis_at_start("item", "strong"),
            "in_quotations": True,
        },
        {
            "id": "STY-F03",
            "title": "Decorative character",
            "severity": "ban",
            "repair": "Use a plain character: a straight quotation mark, or a word for an arrow.",
            "find": characters("decor"),
            "in_quotations": True,
        },
        {
            "id": "STY-F04",
            "title": "Emphasis as structure",
            "severity": "ban",
            "repair": "Remove the emphasis at the start of the paragraph.",
            "find": emphasis_at_start("para", "emph", "strong"),
            "in_quotations": True,
        },
        {
            "id": "STY-F05",
            "title": "Heading",
            "severity": "warn",
            "repair": (
                "Remove the heading, and let the first sentence of the part state its subject."
            ),
            "find": headings,
            "in_quotations": True,
            "off": True,
        },
        {
            "id": "STY-E01",
            "title": "Vague likelihood word",
            "severity": "warn",
            "repair": "Use a term of the estimative scale.",
            "find": asserted(of_classes("likelihood-vague")),
            "refines": ["reading"],
            "built": ["reading"],
        },
        {
            "id": "STY-E02",
            "title": "Mixed scale terms",
            "severity": "warn",
            "repair": "Use the terms of one column of the scale.",
            "find": mixed_scale,
        },
        {
            "id": "STY-E03",
            "title": "Likelihood and confidence together",
            "severity": "warn",
            "repair": "Give the likelihood and the confidence in two sentences.",
            "find": with_confidence,
            "refines": ["syntax"],
        },
        {
            "id": "STY-E04",
            "title": "Certainty word",
            "severity": "warn",
            "repair": "Give the grounds, or use a term of the estimative scale.",
            "find": asserted(certainty_words),
            "refines": ["reading"],
            "built": ["reading"],
        },
        {
            "id": "STY-Q01",
            "title": "Quotation with no source",
            "severity": "ban",
            "repair": "Name the source of the quoted words, with a citation.",
            "find": quotations_with_no_source,
            "needs": "reading",
            "in_quotations": True,
        },
        {
            "id": "STY-Q02",
            "title": "Quotation not found in its source",
            "severity": "ban",
            "repair": (
                "Quote the words of the source exactly. Mark words that you leave out with an "
                "ellipsis, and words that you add with square brackets."
            ),
            "find": misquoted,
            "needs": "sources",
            "refines": ["syntax"],
            "in_quotations": True,
        },
        {
            "id": "STY-Q03",
            "title": "Quotation with no locator",
            "severity": "warn",
            "repair": "Give the page or the section of the quoted words, as in [@key, p. 12].",
            "find": unlocated,
            "refines": ["syntax"],
            "in_quotations": True,
        },
    ]


def found_hits(rule: Json, records: list[Json], lexicon: Json) -> tuple[list[Hit], list[Hit]]:
    """Return the hits that a rule finds: those of its detector, and those of its second detector.

    A hit whose words are all quoted is no hit, if the rule does not read
    quotations.
    """
    find: Detector = rule["find"]
    _, find_more = cast("tuple[str, Detector]", rule.get("strong", ("", no_hit)))

    def is_read(hit: Hit) -> bool:
        """Say whether the rule reads the words of a hit: they are not all quoted."""
        quoted = any(
            first <= hit[1] and hit[2] <= after for first, after in quoted_spans(records[hit[0]])
        )
        return rule.get("in_quotations", False) or not quoted

    return (
        [hit for hit in find(records, lexicon) if is_read(hit)],
        [hit for hit in find_more(records, lexicon) if is_read(hit)],
    )


def removed_by(rule: Json, records: list[Json], lexicon: Json) -> dict[tuple[bool, Hit], list[str]]:
    """Return the hits of a rule that depend on the analysis, each with the words that remove it.

    A paragraph with an annotation in force has one analysis for each live
    alternative of one of its words: the rows with the alternative in the
    place of the head and the relation of the word. A hit depends on the
    analysis if the rule gives it for the paragraph alone, and does not give
    it for the paragraph alone with one of these analyses. The key of a hit is
    `True` for a hit of the second detector of the rule, and the hit. The
    value holds the forms of the words whose alternative removes the hit.
    """
    removed: dict[tuple[bool, Hit], list[tuple[int, str]]] = {}
    if not reads_syntax(rule):
        return {}
    for number, record in enumerate(records):
        rows: Sequence[syntax.Word] = record.get("rows", [])
        alternatives = [(row, head, relation) for row in rows for head, relation in row.alts]
        given: tuple[list[Hit], list[Hit]] = ([], [])
        if alternatives:
            given = found_hits(rule, [record], lexicon)
        for row, head, relation in alternatives:
            changed: list[syntax.Word] = [
                replace(other, head=head, relation=relation) if other is row else other
                for other in rows
            ]
            others = found_hits(rule, [record | {"rows": changed}], lexicon)
            for strong in (False, True):
                for hit in given[strong]:
                    if hit not in others[strong]:
                        words = removed.setdefault((strong, (number, *hit[1:])), [])
                        words.append((row.word, row.form))
    return {hit: [form for _, form in dict.fromkeys(words)] for hit, words in removed.items()}


def rule_findings(
    rule: Json, records: list[Json], paras: list[str], lexicon: Json, waived: Sequence[str] = ()
) -> list[Json]:
    """Return the findings of one rule.

    The hits of the rule are in text order. With a budget, only the hits over
    the budget are findings: the hits after the first hits of the text. A hit
    in one of the blocks `waived`, for which the source waives the rule, is no
    hit: it is no finding and it does not count for the budget.

    A rule can have a second detector with a severity of its own, in the field
    `strong`. The budget does not count the hits of this detector: each of
    them is a finding. A severity of the owner is the severity of each finding.
    The budget of a rule that needs the syntax layer counts the words of the
    paragraphs with an annotation in force. A budget for a number of clauses
    counts the clauses of these paragraphs.

    A finding rests on a syntax annotation if the rule does not give its hit
    for the records without the syntax layer. Such a finding names the reader
    of the annotation in force for its paragraph. A finding of a hit that
    depends on the analysis (`removed_by`) has the flag `analysis-dependent`,
    and its message names the words whose alternative removes the hit. A finding about the document
    as a whole that the rule does not give without the layer names each reader
    with an annotation in force.
    """
    own = cast("tuple[str, Detector]", rule.get("strong", (rule["severity"], no_hit)))[0]
    first_hits, more_hits = (
        [hit for hit in hits if records[hit[0]]["para"] not in waived]
        for hits in found_hits(rule, records, lexicon)
    )
    annotated = any("reader" in record for record in records)
    bare = without_layer(records)
    known = found_hits(rule, bare, lexicon) if annotated else (first_hits, more_hits)
    plain: list[tuple[Hit, str]] = [(hit, rule["severity"]) for hit in first_hits]
    marked: list[tuple[Hit, str]] = [
        (hit, rule["severity"] if rule["uniform"] else own) for hit in more_hits
    ]
    budget = rule.get("budget")
    counted_records = [
        record for record in records if "syntax" not in needed_by(rule) or "reader" in record
    ]
    first = (
        0
        if budget is None
        else allowed_hits(budget, word_count(counted_records), clause_count(records))
    )
    numbers = {hit: number for number, (hit, _) in enumerate(sorted(plain), 1)}
    removed = removed_by(rule, records, lexicon)
    found: list[Json] = []
    for hit, severity in sorted(plain + marked, key=lambda pair: pair[0][:3]):
        para, start, stop, why = hit
        counts = budget is not None and (hit, severity) in plain
        if counts and numbers[hit] <= first:
            continue
        evidence = {"rule": rule["title"], "why": why}
        counted = ""
        if budget is not None and counts:
            evidence["budget"] = budget_text(budget)
            counted = (
                f" This is hit {numbers[hit]} of {len(plain)}; the budget is {budget_text(budget)}."
            )
        record = records[para]
        place = {
            "para": record["para"],
            "span": [start, stop],
            "quote": quote_of(record, paras[para], start, stop),
        }
        is_strong = (hit, severity) not in plain
        is_known = hit in known[1 if is_strong else 0]
        readers = [record["reader"]] if "reader" in record and not is_known else []
        words = [f'"{form}"' for form in removed.get((is_strong, hit), [])]
        dependent = (
            f" The hit is not there with the alternative analysis of {' or '.join(words)}."
            if words
            else ""
        )
        message = f"{rule['title']} ({why}).{counted}{dependent}"
        flags = ["analysis-dependent"] if words else []
        found.append(
            finding(rule, severity, message, evidence, place, readers=readers, flags=flags)
        )
    whole: Callable[[list[Json]], list[str]] = rule.get("whole", no_reason)
    in_force = sorted({record["reader"] for record in records if "reader" in record})
    return found + [
        finding(
            rule,
            rule["severity"],
            f"{rule['title']} ({why}).",
            {"rule": rule["title"], "why": why},
            {},
            readers=in_force if why not in whole(bare) else [],
        )
        for why in whole(records)
    ]


def no_reason(_records: list[Json]) -> list[str]:
    """Return no reason: a rule with no finding about the document as a whole."""
    return []


def version_findings(  # noqa: PLR0913 - the rule, the layers of a version and its readings
    rule: Json,
    records: list[Json],
    paras: list[str],
    lexicon: Json,
    waived: Sequence[str],
    *,
    sources: Sequence[Json],
) -> list[Json]:
    """Return the findings of one rule in a version with the well-formed readings `sources`.

    A rule that a reading refines reads the version as each reader reads it.
    A finding of the version with no reading stays a finding if the rule gives
    it for one reader at least: it has the same key, so it names no reader of
    a reading. Each other finding for a reader rests on the reading: it names
    this reader first, and it has the flag for the independence of its
    readers. A rule that reads no reading has the findings of the version
    with no reading, and so has each rule in a version with no reading.
    """
    alone = rule_findings(rule, records, paras, lexicon, waived)
    if not (reads_reading(rule) and sources):
        return alone
    known = {item["key"] for item in alone}
    kept: set[str] = set()
    read: list[Json] = []
    for source in sources:
        name = source["reader"]["id"]
        for item in rule_findings(rule, read_by(records, source), paras, lexicon, waived):
            if item["key"] in known:
                kept.add(item["key"])
                continue
            readers = list(dict.fromkeys([name, *item["readers"]]))
            place: Json = {name: item[name] for name in ("para", "span", "quote") if name in item}
            key_of_item = finding_key(rule["id"], place, item["evidence"], readers)
            read.append(item | {"readers": readers, "key": key_of_item})
    layers_of_readers = [{"reader": source["reader"]} for source in sources]
    return [item for item in alone if item["key"] in kept] + flagged(layers_of_readers, read)


def finding(  # noqa: PLR0913 - the fields of a finding
    rule: Json,
    severity: str,
    message: str,
    evidence: Json,
    place: Json,
    *,
    readers: Sequence[str] = (),
    flags: Sequence[str] = (),
) -> Json:
    """Return the record of a new finding of a rule.

    `place` holds the paragraph, the span and the quoted words. It is empty
    for a finding about the document as a whole. `readers` are the readers on
    whose annotations the finding rests, and `flags` are the marks of the
    finding.
    """
    return {
        "key": finding_key(rule["id"], place, evidence, readers),
        "check": rule["id"],
        "severity": FINDING_SEVERITY[severity],
        **place,
        "message": message,
        "evidence": evidence,
        "repairs": [rule["repair"]],
        "readers": list(readers),
        "flags": list(flags),
        "blame": "open",
        "status": "open",
    }


def waiver_lines(rules: list[Json]) -> list[str]:
    """Return the line of text about the rules that the source waives for a block, if any."""
    waived = [f"{rule['id']} in {para}" for rule in rules for para in rule.get("waived", [])]
    return [f"Waived in the source: {', '.join(waived)}."] if waived else []


def state_lines(
    rules: list[Json], records: Sequence[Json] = (), sources: Sequence[Json] = ()
) -> list[str]:
    """Return the lines of text about the rules that are off or that ran without a layer.

    One line names the rules of each state. A layer that the version has for
    some paragraphs of `records` and not for others has two lines: one for
    the rules that do not read the layer in this build, and one, with the
    paragraphs that do not have the layer, for the rules that read it. A
    paragraph has the syntax layer if it has an annotation in force. It has
    the layer of the readings if one of the well-formed readings `sources`
    reads it.
    """
    off = [rule["id"] for rule in rules if rule["status"] == "off"]
    lines = [f"Off: {', '.join(off)}."] if off else []
    for layer in LAYERS:
        absent = [rule["id"] for rule in rules if rule.get("needs") == layer]
        if absent:
            lines.append(f"Not run, because the layer {layer} is absent: {', '.join(absent)}.")
    reading_by = {
        "syntax": {rule["id"] for rule in catalogue() if reads_syntax(rule)},
        "reading": {rule["id"] for rule in catalogue() if reads_reading(rule)},
    }
    present = {"syntax": any("reader" in record for record in records), "reading": bool(sources)}
    gaps = {"syntax": gaps_of(records), "reading": unread_paras(records, sources)}
    for layer in LAYERS:
        without = [rule["id"] for rule in rules if layer in rule.get("without", [])]
        split = present.get(layer, False)
        readers = reading_by.get(layer, set())
        groups = [
            ("", [name for name in without if not (split and name in readers)]),
            (
                f" for {', '.join(gaps.get(layer, []))}",
                [name for name in without if split and name in readers],
            ),
        ]
        lines += [
            f"Run without the layer {layer}{where}: {', '.join(names)}."
            for where, names in groups
            if names
        ]
    return lines


def check_line(rule: Json) -> str:
    """Return the line of a report for a rule: what the style check did with the rule."""
    layers = rule.get("without", [])
    if rule["status"] == "off":
        state = "off"
    elif rule["status"] == "not-run":
        state = f"not run. It needs the layer {rule['needs']}"
    elif layers:
        state = f"run without the layer{'s' if len(layers) > 1 else ''} {' and '.join(layers)}"
    else:
        state = "run"
    return f"- {rule['id']} ({rule['title']}): {state}."


def style_findings(  # noqa: PLR0913 - the layers of a version and the choices of a request
    records: list[Json],
    paras: list[str],
    lexicon: Json,
    packs: tuple[str, ...] = PACKS,
    waivers: Sequence[Json] = (),
    *,
    sources: Sequence[Json] = (),
) -> list[Json]:
    """Return the findings of the rules of some packs that are not off.

    `waivers` are the waivers of the source: a rule leaves out its hits in a
    block for which the source waives it. `sources` are the well-formed
    readings of the version: a rule that a reading refines reads the version
    as each of their readers reads it.

    The findings in words are first, in text order: by paragraph, then by the
    first word, then by the word after the last word, then by the id of the
    rule. The findings about the document as a whole are last, in the order of
    the rules.
    """
    found = [
        item
        for rule in configured(lexicon, packs, records, sources)
        if rule["status"] == "run"
        for item in version_findings(
            rule,
            list(records),
            paras,
            lexicon,
            [waiver["para"] for waiver in waivers if waiver["rule"] == rule["id"]],
            sources=sources,
        )
    ]
    return in_text_order(found, records)


def current_findings(  # noqa: PLR0913 - the layers of a version and the choices of a request
    records: Sequence[Json],
    paras: list[str],
    lexicon: Json,
    packs: tuple[str, ...],
    waivers: Sequence[Json],
    *,
    remarks: Sequence[Json],
    about_source: Sequence[Json],
    of_readings: Sequence[Json] = (),
    sources: Sequence[Json] = (),
) -> list[Json]:
    """Return the current findings of a version, in the order of a response.

    The findings in words are first, in text order: those of the style rules,
    those of the current annotations (`remarks`) and those of the readings
    (`of_readings`). Then come the findings about the source, and then the
    findings about the document as a whole of the rules and of the readings.
    `sources` are the well-formed readings of the version, for the rules that
    a reading refines.
    """
    found = style_findings(list(records), paras, lexicon, packs, waivers, sources=sources)
    placed = [item for item in found if "para" in item] + list(remarks)
    placed += [item for item in of_readings if "para" in item]
    whole = [item for item in found if "para" not in item]
    whole += [item for item in of_readings if "para" not in item]
    return in_text_order(placed, records) + list(about_source) + whole


def inactive_lines(lexicon: Json, records: Sequence[Json] = ()) -> list[str]:
    """Return the line of text about the members with a part of speech that did not apply.

    With an annotation in force for some paragraphs of `records`, the line
    names the other paragraphs. There is no line if each member applied.
    """
    count = inactive_entries(lexicon, records)
    if count == 0:
        return []
    subject = "1 lexicon entry" if count == 1 else f"{count} lexicon entries"
    pronoun = "it needs" if count == 1 else "they need"
    partly = any("reader" in record for record in records)
    places = f" in {', '.join(gaps_of(records))}" if partly else ""
    return [f"{subject} with a part of speech did not apply{places}: {pronoun} the layer syntax."]


def finding_text(item: Json, places: Mapping[str, tuple[Json, str]]) -> str:
    """Return the text of a finding for a line: its check, its severity, its place, its message.

    `places` holds the record of the words and the text of each paragraph. A
    long quote has its short form.
    """
    place = ""
    if "para" in item:
        start, stop = item["span"]
        quote = short_quote(*places[item["para"]], start, stop)
        place = f' {item["para"]} [{start}, {stop}) "{quote}"'
    return f"{item['check']} {item['severity']}{place}: {item['message']}"


def provenance(item: Json) -> str:
    """Return the readers and the flags of a finding, as text after its message.

    A finding with no reader has no text for the readers, and a finding with
    no flag has no text for the flags.
    """
    readers = f" Readers: {', '.join(item['readers'])}." if item["readers"] else ""
    flags = f" Flags: {', '.join(item['flags'])}." if item["flags"] else ""
    return readers + flags


def finding_lines(found: Sequence[Json], places: Mapping[str, tuple[Json, str]]) -> list[str]:
    """Return the lines of text for some findings of the log.

    A line has the id of the finding, its text, its readers and its flags if
    it has them, and its status if a decision was made. The lines are those of
    the first 30 findings, and a line that counts the rest.
    """
    lines = [
        f"{item['id']} {finding_text(item, places)}{provenance(item)}"
        + ("" if item["status"] == "open" else f" [{item['status']}]")
        for item in found[:FINDING_LIMIT]
    ]
    rest = len(found) - FINDING_LIMIT
    if rest > 0:
        noun = "finding" if rest == 1 else "findings"
        lines.append(f"... and {rest} more {noun}. Call report for all findings.")
    return lines


def style(  # noqa: PLR0913 - the layers of a document and the choices of a request
    records: list[Json],
    paras: list[str],
    lexicon: Json,
    log: list[Json],
    *,
    chosen: list[str] | None = None,
    only: list[str] | None = None,
    about_source: list[Json] | None = None,
    waivers: Sequence[Json] = (),
    reopen: bool = False,
    annotations: Mapping[str, Mapping[str, str]] | None = None,
    readings: Mapping[str, Json] | None = None,
    texts: Texts | None = None,
) -> tuple[Json, list[str]]:
    """Return the fields and the lines of text that hold the result of the style rules.

    `chosen` names the packs that run, in any order. With no choice, each pack
    runs. `only` names paragraphs: then the result lists the findings in these
    paragraphs, and the log still gets each new finding of the document.
    `about_source` holds the findings about the source, for a result that
    lists them with the findings of the rules. `waivers` are the waivers of
    the source. `reopen` is for a later version of a document, whose log is
    the log of the version before it: a finding with the decision `fixed` is
    open again, because the text still has it. `annotations` are the syntax
    annotations of the version: the rules read the annotation in force for
    each paragraph, and the result has the findings of each current annotation.
    `readings` are the records of the readings of the version: a rule that a
    reading refines reads the version as each reader with a well-formed
    reading reads it. The result does not have the findings of the readings
    themselves. `texts` are the registered source texts.
    """
    packs = tuple(pack for pack in PACKS if chosen is None or pack in chosen)
    records, remarks = parsed(records, paras, annotations or {})
    records = with_texts(records, texts)
    sources = sound_readings(records, readings or {})
    every = current_findings(
        records,
        paras,
        lexicon,
        packs,
        waivers,
        remarks=remarks,
        about_source=about_source or [],
        sources=sources,
    )
    again: list[Json] = [
        {"finding": item["id"], "status": "open", "blame": "open", "reason": STILL_THERE}
        for item in recorded(every, log)[0]
        if reopen and item["status"] == "fixed"
    ]
    current, new = recorded(every, log + again)
    found = [item for item in current if only is None or item.get("para") in only]
    still_open = sum(1 for item in found if item["status"] == "open")
    rules = rules_of(lexicon, packs, waivers, records, sources)
    ran = sum(1 for rule in rules if rule["status"] == "run")
    named = [record["para"] for record in records if only is not None and record["para"] in only]
    where = "" if only is None else f" in {', '.join(named)}"
    about = sum(1 for item in found if item["check"].startswith("SRC-"))
    of_layer = sum(1 for item in found if item["check"].startswith(("SYN-", "DIFF-ATTACH")))
    of_rules = len(found) - about - of_layer
    counted = f"Style: {plural(of_rules, 'finding')}{where} from {plural(ran, 'rule')}"
    lines = [f"Source: {plural(about, 'finding')}."] if about_source else []
    current_layer = remarks or any("reader" in record for record in records)
    lines += [f"Syntax: {plural(of_layer, 'finding')}."] if current_layer else []
    lines.append(counted + ("." if still_open == len(found) else f"; {still_open} open."))
    places = {record["para"]: (record, text) for record, text in zip(records, paras, strict=True)}
    lines += finding_lines(found, places)
    if again:
        names = ", ".join(record["finding"] for record in again)
        lines.append(f"Open again, because the text still has the fault: {names}.")
    in_force = [
        {"para": record["para"], "reader": record["reader"]}
        for record in records
        if "reader" in record
    ]
    fields = {
        "findings": found[:FINDING_LIMIT],
        "findings_total": len(found),
        "append": again + new,
        "packs": list(packs),
        "rules": rules,
        "in_force": in_force,
        "inactive_entries": inactive_entries(lexicon, records),
    }
    more = state_lines(rules, records, sources) + waiver_lines(rules)
    return fields, lines + in_force_lines(in_force) + more + inactive_lines(lexicon, records)


def in_force_lines(in_force: Sequence[Json]) -> list[str]:
    """Return the line of text about the annotations in force, or no line.

    The line names, for each reader in the order of the names, the paragraphs.
    """
    return [f"Syntax in force: {by_reader(in_force)}."] if in_force else []


def by_reader(items: Sequence[Json]) -> str:
    """Return some annotations as text: for each reader in the order of the names, the paragraphs.

    An annotation is a paragraph and the name of a reader, as in `s1 for p01, p02; s2 for p03`.
    """
    return "; ".join(
        f"{reader} for {', '.join(item['para'] for item in items if item['reader'] == reader)}"
        for reader in sorted({item["reader"] for item in items})
    )


def stored_states(
    annotations: Mapping[str, Mapping[str, str]], records: Sequence[Json]
) -> list[Json]:
    """Return the stored annotations of a version, each with its state `current` or `stale`.

    The annotations are in the order of the names of the readers, and then of
    the paragraphs. A paragraph with no word has no annotation.
    """
    return [
        {
            "reader": reader,
            "para": record["para"],
            "state": "current"
            if is_current(annotations[reader][record["para"]], record)
            else "stale",
        }
        for reader in sorted(annotations)
        for record in records
        if record["words"] and record["para"] in annotations[reader]
    ]


def added_members(lexicon: Json) -> list[Json]:
    """Return the members that readers added to classes: those of the later documents first."""
    return [
        {"cls": name, "member": member, "reader": readers[member]}
        for document in reversed(documents_of(lexicon))
        for name, readers in sorted(document.get("added", {}).items())
        for member in sorted(readers)
    ]


def uncertified(verbs: Sequence[Json], nouns: Sequence[Json], records: Sequence[Json]) -> list[str]:
    """Return the reasons why the pack `clarity` is not certified for a document, or none.

    The pack is certified if each paragraph with a word has a syntax
    annotation in force, and the lists of the audit are empty.
    """
    reasons = ["the lists of the audit are not empty"] if verbs or nouns else []
    gaps = gaps_of(records)
    if not any("reader" in record for record in records):
        reasons.append("no paragraph has a syntax annotation in force")
    elif gaps:
        has = "has" if len(gaps) == 1 else "have"
        reasons.append(f"{', '.join(gaps)} {has} no syntax annotation in force")
    return reasons


def described(
    source: str, records: list[Json], statuses: Mapping[str, str]
) -> tuple[Json, list[str]]:
    """Return the fields and the lines of text that describe the blocks of a version.

    `statuses` says what each block of text is to the version before it. A
    first version has no status.
    """
    kinds = MARKDOWN.get(source, PLAIN).kinds
    blocks: list[Json] = []
    lines: list[str] = []
    for number, record in enumerate(records, 1):
        kind = kinds.get(f"p{number:02d}", "para")
        count = sum(1 for word in record["words"] if LEXICAL.search(word["form"]))
        status = statuses.get(record["para"])
        notes = [kind] * (kind != "para") + [status or ""] * (status in {"changed", "new"})
        noted = f" ({', '.join(notes)})" if notes else ""
        lines.append(f"{record['para']}{noted}: {plural(count, 'word')}")
        named = {"status": status} if status else {}
        blocks.append({"id": record["para"], "kind": kind, "words": count} | named)
    nouns = {
        "code": "code block",
        "comment": "HTML comment",
        "unsupported": "unsupported construct",
    }
    others = [block["kind"] for block in other_blocks(source)]
    present = [plural(others.count(kind), noun) for kind, noun in nouns.items() if kind in others]
    lines += [f"Not read as text: {', '.join(present)}."] if present else []
    fields = {"paras": blocks, "other_blocks": {kind: others.count(kind) for kind in nouns}}
    return fields, lines


def size_of(fields: Json) -> str:
    """Return the number of blocks of text and the number of words of a version, as a text."""
    total = sum(block["words"] for block in fields["paras"])
    return f"{plural(len(fields['paras']), 'paragraph')}, {plural(total, 'word')}"


def doc_open(  # noqa: PLR0913 - the fields of a request and the hand-made splits of a draft
    source: str,
    title: str | None,
    paras: list[str],
    lexicon: Json,
    splits: Splits | None = None,
    *,
    packs: list[str] | None = None,
    texts: Texts | None = None,
) -> Json:
    """Return the response of `doc_open`.

    `packs` names the packs that run, and `texts` are the registered source
    texts.
    """
    blocks, records = layers(source, paras, splits or {})
    name = "-".join(re.findall(r"[a-z0-9]+", (title or "").lower())) or "doc"
    handle = f"{name}-{sha(source)[:4]}@v001"
    waivers, faults = source_waivers(source, paras)
    fields, style_lines = style(
        records,
        paras,
        lexicon,
        [],
        chosen=packs,
        about_source=source_findings(source) + faults,
        waivers=waivers,
        texts=texts,
    )
    version, lines = described(source, records, {})
    response: Json = {
        "schema": SCHEMA,
        "doc": handle,
        **version,
        "text": "\n".join([f"Opened {handle}: {size_of(version)}.", *lines, *style_lines]),
        "records": {"blocks": blocks} | {f"{record['para']}.words": record for record in records},
        **fields,
    }
    if title is not None:
        response["title"] = title
    return response


NEXT_CALLS = {
    "doc_revise": (
        "call doc_revise with the text of the draft. The next version has a current record "
        "for each paragraph."
    ),
    "report": (
        "call report to read each finding. Then record each decision with finding_set, "
        "or revise the draft and call doc_revise."
    ),
    None: "no call. No finding is open, and this build has no check of a later tier.",
}
"""The text about the call to make next, by the name of the tool."""


def gaps(states: Mapping[str, str]) -> str:
    """Return the words about a layer for a line of text.

    `states` holds the state of the layer for each paragraph. The words name
    the paragraphs of each state that is not `current`.
    """
    faulty = [
        f"{state} for {', '.join(para for para, value in states.items() if value == state)}"
        for state in ("stale", "open", "absent")
        if state in states.values()
    ]
    return "; ".join(faulty) or "current for each paragraph"


def syntax_states(
    annotations: Mapping[str, Mapping[str, str]], records: list[Json]
) -> dict[str, dict[str, str]]:
    """Return the state of the layer of syntax of a version.

    The result has, for each reader with an annotation, in the order of the
    names, the state of the annotation of each paragraph that has a word. A
    paragraph with no word has no annotation.
    """
    with_words = [record for record in records if record["words"]]
    states: dict[str, dict[str, str]] = {}
    for reader in sorted(annotations):
        texts = annotations[reader]
        if any(record["para"] in texts for record in with_words):
            states[reader] = {
                record["para"]: "absent"
                if record["para"] not in texts
                else "current"
                if is_current(texts[record["para"]], record)
                else "stale"
                for record in with_words
            }
    return states


def next_annotation(states: Mapping[str, Mapping[str, str]]) -> str | None:
    """Return the text about the next call for the first annotation that is not current."""
    for reader, found in states.items():
        for para, state in found.items():
            if state == "stale":
                return (
                    f"call syntax_put with a new annotation of {para} by the reader {reader}. "
                    "The annotation of the workspace is stale: it is not a correct annotation "
                    "of the words of the paragraph."
                )
            if state == "absent":
                return (
                    f"call syntax_put with the annotation of {para} by the reader {reader}. "
                    "The reader gave an annotation of other paragraphs, and not of this one."
                )
    return None


def next_reading(states: Mapping[str, Mapping[str, str]]) -> str | None:
    """Return the text about the next call for the first paragraph that a reading must do again.

    A paragraph that is stale or open for a reading is such a paragraph. An
    absent paragraph is not: a reader can read a part of a document.
    """
    for reader, found in states.items():
        for para, state in found.items():
            if state == "stale":
                return (
                    f"call reading_put with the items of {para} by the reader {reader} again. "
                    "The stored items of the paragraph were for another text."
                )
            if state == "open":
                return (
                    f"call reading_put with the rest of the reading of {para} by the reader "
                    f"{reader}: an obligation of the paragraph has no answer."
                )
    return None


def next_call(
    readers: Mapping[str, Mapping[str, str]],
    read: Sequence[Json],
    formal: Sequence[Json],
    *,
    still_open: bool,
) -> tuple[str | None, str]:
    """Return the tool to call next for a version with a current record of each paragraph.

    The result has the name of the tool, if there is one, and the advice.
    `readers` has the state of the syntax annotations of each reader, `read`
    has the layer of each reading, and `formal` has what tier T4 knows of
    each reading with forms.
    """
    annotation = next_annotation(readers)
    rest = next_reading({layer["reader"]["id"]: layer["states"] for layer in read})
    if annotation is not None:
        return "syntax_put", annotation
    if rest is not None:
        return "reading_put", rest
    waiting = [layer for layer in formal if awaited_count(layer)]
    if waiting:
        count = awaited_count(waiting[0])
        return "check", (
            f"call check with the tier T4 for the reader {waiting[0]['reader']['id']}. "
            f"{plural(count, 'proof file')} of the reading {'has' if count == 1 else 'have'} "
            "no run, and the server then runs Lean."
        )
    call = "report" if still_open else None
    return call, NEXT_CALLS[call]


def doc_status(  # noqa: PLR0913 - the version and the layers of the workspace
    handle: str,
    draft: Draft,
    lexicon: Json,
    log: list[Json],
    *,
    stored: Json | None = None,
    annotations: Mapping[str, Mapping[str, str]] | None = None,
    readings: Mapping[str, Json] | None = None,
    sheet: Json | None = None,
    profile: Json | None = None,
    proofs: Mapping[str, Json] | None = None,
    texts: Texts | None = None,
) -> Json:
    """Return the response of `doc_status`.

    `stored` holds the layer records of the request, by their names. With no
    such value, the request has the record of the words of each paragraph.
    `annotations` are the syntax annotations of the version. Tier T1 has the
    findings of the validation of the annotations, and those of the rules that
    need the syntax layer. `readings` are the records of the readings of the
    version, and tier T2 has their findings. `sheet` is the record of the
    intent sheet of the version. `profile` is the document of the profile of
    the request: with it and with a reading, tier T3 has the findings of the
    checks of the coherence of the text. `proofs` has the runs of proof files
    that the server has: the labelling of tier T3 reads the verdicts of the
    logic.
    """
    _, records = layers(draft.source, draft.paras, draft.splits)
    if stored is None:
        stored = {f"{record['para']}.words": record for record in records}
    stamps = {name.removesuffix(".words"): record["sha"] for name, record in stored.items()}
    states = {
        record["para"]: "current" if stamps.get(record["para"]) == record["sha"] else "stale"
        for record in records
    } | {record["para"]: "absent" for record in records if record["para"] not in stamps}
    readers = syntax_states(annotations or {}, records)
    waivers, faults = source_waivers(draft.source, draft.paras)
    with_layer, remarks = parsed(records, draft.paras, annotations or {})
    with_layer = with_texts(with_layer, texts)
    about_source = source_findings(draft.source) + faults
    read = reading_layer(with_layer, draft.paras, lexicon, readings or {})
    compared, _ = comparison_layer(with_layer, draft.paras, lexicon, readings or {}, sheet)
    _, third = coherence_of(
        with_layer, draft.paras, lexicon, readings or {}, profile, proofs=proofs or {}
    )
    logical = validity_layer(with_layer, draft.paras, lexicon, readings or {}, proofs or {})
    formal = [layer for layer in logical if layer["formal"]]
    third = [*third, *(item for layer in logical for item in layer["findings"])]
    second = flagged(read, [*(item for layer in read for item in layer["findings"]), *compared])
    every = current_findings(
        with_layer,
        draft.paras,
        lexicon,
        PACKS,
        waivers,
        remarks=remarks,
        about_source=about_source,
        of_readings=[*second, *third],
        sources=sound_readings(with_layer, readings or {}),
    )
    found, _ = recorded(every, log)
    still_open = sum(1 for item in found if item["status"] == "open")
    has_layer = any("reader" in record for record in with_layer)
    by_reading = {rule["id"] for rule in catalogue() if "reading" in needed_by(rule)}
    by_syntax = {rule["id"] for rule in catalogue() if "syntax" in needed_by(rule)} - by_reading
    second_tier = by_syntax | {
        item["check"] for item in found if item["check"].startswith(("SYN-", "DIFF-ATTACH"))
    }
    fourth_tier = set(rstate.CHECKS)
    fifth_tier = set(valid.CHECKS)
    third_tier = (
        (
            by_reading
            | {
                item["check"]
                for item in found
                if item["check"].startswith(("READ-", "OBL-", "DIFF-"))
            }
        )
        - fourth_tier
        - second_tier
    )
    later = second_tier | third_tier | fourth_tier | fifth_tier
    of_tiers = (
        ("T0", [item for item in found if item["check"] not in later], True),
        ("T1", [item for item in found if item["check"] in second_tier], has_layer),
        ("T2", [item for item in found if item["check"] in third_tier], bool(read)),
        (
            "T3",
            [item for item in found if item["check"] in fourth_tier],
            bool(read) and profile is not None,
        ),
        ("T4", [item for item in found if item["check"] in fifth_tier], bool(formal)),
    )
    tiers: list[Json] = [
        {
            "tier": tier,
            "findings": len(of_tier),
            "open": sum(1 for item in of_tier if item["status"] == "open"),
        }
        for tier, of_tier, present in of_tiers
        if present
    ]
    version, _ = described(draft.source, records, {})
    sheet_state, sheet_line = intent.state(
        sheet, {record["para"]: str(record["sha"]) for record in records}.get
    )
    call: str | None
    if any(state != "current" for state in states.values()):
        call, advice = "doc_revise", NEXT_CALLS["doc_revise"]
    else:
        call, advice = next_call(readers, read, formal, still_open=bool(still_open))
    lines = [
        f"Status of {handle}: {size_of(version)}.",
        f"Layer words: {gaps(states)}.",
        *(f"Layer syntax of the reader {reader}: {gaps(readers[reader])}." for reader in readers),
        *([] if readers else ["Layer syntax: no annotation."]),
        *(
            f"Layer reading of the reader {layer['reader']['id']}: {gaps(layer['states'])}."
            for layer in read
        ),
        *([] if read else ["Layer reading: no reading."]),
        sheet_line,
        *(
            f"Tier {tier['tier']}"
            + (f", for the profile {profile['name']}" if profile and tier["tier"] == "T3" else "")
            + f": {plural(tier['findings'], 'finding')}"
            + (f", {tier['open']} open." if tier["findings"] else ".")
            for tier in tiers
        ),
        f"Next: {advice}",
    ]
    response: Json = {
        "schema": SCHEMA,
        "doc": handle,
        "paras": [
            block
            | {
                "layers": {
                    "words": states[block["id"]],
                    "syntax": {
                        reader: readers[reader][block["id"]]
                        for reader in readers
                        if block["id"] in readers[reader]
                    },
                    "reading": {
                        layer["reader"]["id"]: layer["states"][block["id"]]
                        for layer in read
                        if block["id"] in layer["states"]
                    },
                }
            }
            for block in version["paras"]
        ],
        "open_obligations": [
            {"reader": layer["reader"]["id"], "open": layer["open"]} for layer in read
        ],
        "intent_sheet": sheet_state,
        "tiers": tiers,
        "text": "\n".join(lines),
    }
    named = {"profile": profile["name"]} if profile else {}
    return response | named | ({"next": call} if call else {})


def lexicon_get(lexicon: Json, cls: str | None = None) -> Json:
    """Return the response of `lexicon` for the operation `get`.

    With the name of a class in `cls`, the response has this class only.
    """
    names = sorted({name for document in documents_of(lexicon) for name in document["cls"]})
    registers = dict(sorted(registers_of(lexicon).items()))
    senses = dict(sorted(senses_of(lexicon).items()))
    drops = drops_of(lexicon)
    if cls is None:
        counts = (
            f"{len(names)} class{'' if len(names) == 1 else 'es'}",
            plural(len(registers), "register"),
            plural(len(drops), "drop"),
        )
        lines = [f"The lexicon has {counts[0]}, {counts[1]} and {counts[2]}."]
        lines += [f"{name}: {plural(len(members_of(lexicon, name)), 'member')}" for name in names]
        if registers:
            listed = ", ".join(f"{word} ({register})" for word, register in registers.items())
            lines.append(f"Registers: {listed}.")
        if senses:
            listed = "; ".join(f"{word} ({', '.join(ids)})" for word, ids in senses.items())
            lines.append(f"Senses: {listed}.")
        if drops:
            listed = ", ".join(
                f"{member_text(drop['member'])} from {drop['cls']}" for drop in drops
            )
            lines.append(f"Drops: {listed}.")
        counts_of = [f"{kind} {len(entries)}" for kind, entries in triggers_of(lexicon).items()]
        if counts_of:
            lines.append(f"Triggers: {', '.join(counts_of)}.")
    else:
        members = members_of(lexicon, cls)
        lines = [
            f"Class {cls}: {plural(len(members), 'member')}.",
            ", ".join(member_text(member) for member in members),
        ]
    return {
        "schema": SCHEMA,
        "op": "get",
        "classes": {name: members_of(lexicon, name) for name in ([cls] if cls else names)},
        "register": registers,
        "sense": senses,
        "drops": drops,
        "triggers": triggers_of(lexicon),
        "text": "\n".join(lines),
    }


def lexicon_put(
    lexicon: Json,
    registers: Mapping[str, str],
    reader: str,
    classes: Mapping[str, Sequence[str]] | None = None,
    senses: Mapping[str, Sequence[str]] | None = None,
) -> Json:
    """Return the response of `lexicon` for the operation `put`.

    `registers` gives the register that the reader `reader` decided for each
    word, `classes` gives the members that the reader adds to classes, and
    `senses` gives the senses of technical terms. The new local document is
    the local document of the lexicon with these registers, with each member
    that its class does not have in the lexicon, with the name of the reader
    for each of them, and with these senses.
    """
    before = registers_of(lexicon)
    local: Json = lexicon.get("local") or {"schema": SCHEMA, "cls": {}}
    words = sorted(registers)
    chosen: Mapping[str, Sequence[str]] = classes or {}
    members = [(name, member) for name in sorted(chosen) for member in dict.fromkeys(chosen[name])]
    fresh = [(name, member) for name, member in members if member not in members_of(lexicon, name)]
    decisions = [
        {"word": word, "register": registers[word], "reader": reader}
        | ({"before": before[word]} if word in before else {})
        for word in words
    ]
    decisions += [
        {"cls": name, "member": member, "reader": reader}
        | ({} if (name, member) in fresh else {"before": True})
        for name, member in members
    ]
    given: Mapping[str, Sequence[str]] = senses or {}
    earlier = senses_of(lexicon)
    sensed = [
        {"word": word, "senses": list(given[word]), "reader": reader}
        | ({"before": earlier[word]} if word in earlier else {})
        for word in sorted(given)
    ]
    count = plural(len(decisions) + len(sensed), "decision")
    lines = [f"Recorded {count} of the reader {reader} in the local lexicon."]
    lines += [
        f"{item['word']}: {item['register']}"
        + (f" (before: {item['before']})" if "before" in item else "")
        for item in decisions[: len(words)]
    ]
    lines += [
        f"{item['member']}: class {item['cls']}"
        + (" (a member before)" if "before" in item else "")
        for item in decisions[len(words) :]
    ]
    lines += [
        f"{item['word']}: senses {', '.join(item['senses'])}"
        + (f" (before: {', '.join(item['before'])})" if "before" in item else "")
        for item in sensed
    ]
    document = dict(local)
    if words:
        document |= {
            "register": local.get("register", {}) | dict(registers),
            "decided": local.get("decided", {}) | dict.fromkeys(words, reader),
        }
    if fresh:
        cls = {name: list(had) for name, had in local.get("cls", {}).items()}
        added = {name: dict(readers) for name, readers in local.get("added", {}).items()}
        for name, member in fresh:
            cls.setdefault(name, []).append(member)
            added.setdefault(name, {})[member] = reader
        document |= {"cls": cls, "added": added}
    if sensed:
        document |= {
            "sense": local.get("sense", {}) | {word: list(ids) for word, ids in given.items()}
        }
    return {
        "schema": SCHEMA,
        "op": "put",
        "local": document,
        "decisions": decisions + sensed,
        "text": "\n".join(lines),
    }


def entries_of(lexicon: Json) -> tuple[set[str], set[str]]:
    """Return the entries of a lexicon: the words with an entry, and the members with a tag.

    A word has an entry if it has a register, or if it is a member of a class
    as a form. A member with a tag is a lemma with a part of speech, such as
    `leverage/VERB`.
    """
    classes = {name for document in documents_of(lexicon) for name in document["cls"]}
    members = {
        member
        for name in classes
        for member in members_of(lexicon, name)
        if isinstance(member, str)
    }
    tagged = {member for member in members if "/" in member}
    return {*registers_of(lexicon), *(members - tagged)}, tagged


def is_decided(word: str, lexicon: Json, common: Sequence[str]) -> bool:
    """Say whether somebody classified a word: it is common, has a register or is in a class.

    A compound with hyphens is also classified if each of its parts is.
    """
    known = {*common, *entries_of(lexicon)[0]}
    return word in known or ("-" in word and all(part in known for part in word.split("-")))


def is_classified(form: str, row: syntax.Word, lexicon: Json) -> bool:
    """Say whether the word of a row has a decision on a class.

    The form or the lemma of the word has an entry in the lexicon, or the
    lemma with the part of speech of the row is a member of a class.
    """
    words, tagged = entries_of(lexicon)
    lemma = key(row.lemma)
    return form in words or lemma in words or f"{lemma}/{row.upos}" in tagged


def is_vocabulary(form: str) -> bool:
    """Say whether a key is a word of the vocabulary: two characters, a letter and no digit."""
    return len(form) > 1 and bool(LEXICAL.search(form)) and not re.search(r"[0-9]", form)


def looks_nominal(word: str) -> bool:
    """Say whether a key looks like a nominalisation: one of the endings after three characters.

    A final `s` is not read.
    """

    def ends(text: str) -> bool:
        return any(
            text.endswith(ending) and len(text) >= len(ending) + NOMINAL_STEM
            for ending in NOMINAL_ENDINGS
        )

    return ends(word) or (word.endswith("s") and ends(word[:-1]))


def audit_lines(words: Sequence[Json]) -> list[str]:
    """Return the lines of text for the words of a list of an audit: 30 words at most."""
    lines = [
        f"{word['word']}: {plural(word['count'], 'place')}, first in {word['para']} "
        f"[{word['span'][0]}, {word['span'][1]})"
        for word in words[:FINDING_LIMIT]
    ]
    if len(words) > FINDING_LIMIT:
        rest = plural(len(words) - FINDING_LIMIT, "more word")
        lines.append(f"... and {rest}. The structured content has each word.")
    return lines


def class_lines(words: Sequence[Json], everyone: str, some: str, advice: str) -> list[str]:
    """Return the lines of text for a list of an audit that needs the syntax layer."""
    return [f"{some}: {len(words)}.", *audit_lines(words), advice] if words else [everyone]


def lexicon_audit(
    handle: str,
    draft: Draft,
    lexicon: Json,
    common: Sequence[str],
    annotations: Mapping[str, Mapping[str, str]] | None = None,
) -> Json:
    """Return the response of `lexicon` for the operation `audit`.

    The audit reads the first word of each token. A word of the vocabulary has
    two characters or more, a letter and no digit. In a paragraph with a
    syntax annotation in force, a word is in a list under its lemma, and a
    decision about the lemma is a decision about the word. The lists of the
    verbs and of the nouns read these paragraphs only.
    """
    _, records = layers(draft.source, draft.paras, draft.splits)
    with_layer, _ = parsed(records, draft.paras, annotations or {})
    found, verbs, nouns = audit_lists(with_layer, lexicon, common)
    several = len(found) != 1
    lines = [
        (
            f"Audit of {handle}: {plural(len(found), 'word')} {'are' if several else 'is'} not "
            f"in the list of common words and {'have' if several else 'has'} no register."
        ),
        *audit_lines(found),
        (
            f"{'Each of them needs' if several else 'It needs'} a register in the local lexicon: "
            "technical, proper, rare or plain."
        ),
    ]
    if not found:
        lines = [f"Audit of {handle}: each word is in the list of common words or has a register."]
    in_force = [
        {"para": record["para"], "reader": record["reader"]}
        for record in with_layer
        if "reader" in record
    ]
    gaps = gaps_of(with_layer)
    if in_force:
        lines += class_lines(
            verbs,
            "Each verb has a decision on the class animate.",
            "Verbs with no decision on the class animate",
            "Add each verb that only a person does to the class animate, and give each other "
            "verb a register.",
        )
        lines += class_lines(
            nouns,
            "Each noun that looks like a nominalisation has a decision on the class nominal.",
            "Nouns that look like nominalisations, with no decision on the class nominal",
            "Add each noun that names an action to the class nominal, and give each other noun "
            "a register.",
        )
        lines += in_force_lines(in_force)
        if gaps:
            lines.append(
                f"The audit did not read the verbs and the nouns of {', '.join(gaps)}: no syntax "
                "annotation is in force there."
            )
    else:
        lines.append(
            "The audit of the verbs and of the nouns needs the layer syntax: no paragraph has an "
            "annotation in force."
        )
    return {
        "schema": SCHEMA,
        "op": "audit",
        "doc": handle,
        "undecided": found,
        "verbs": verbs,
        "nouns": nouns,
        "in_force": in_force,
        "text": "\n".join(lines),
    }


def audit_lists(
    with_layer: Sequence[Json], lexicon: Json, common: Sequence[str]
) -> tuple[list[Json], list[Json], list[Json]]:
    """Return the three lists of an audit of the records of a version with its syntax layer.

    The lists are the words with no register, the verbs with no decision on
    the class `animate`, and the nouns that look like nominalisations with no
    decision on the class `nominal`.
    """
    lists: dict[str, dict[str, Json]] = {"undecided": {}, "verbs": {}, "nouns": {}}
    for record in with_layer:
        rows: Sequence[syntax.Word] | None = record.get("rows")
        firsts = [
            word
            for word, before in zip(record["words"], [None, *record["words"]], strict=False)
            if before is None or before["tok"] != word["tok"]
        ]
        for word in firsts:
            form = key(word["form"])
            if not is_vocabulary(form):
                continue
            row: syntax.Word | None = None if rows is None else rows[int(word["w"])]
            lemma = "" if row is None or not is_vocabulary(key(row.lemma)) else key(row.lemma)
            entry = lemma or form
            upos = "" if row is None or is_classified(form, row, lexicon) else row.upos
            needed: dict[str, bool] = {
                "undecided": not is_decided(form, lexicon, common)
                and not (lemma and is_decided(lemma, lexicon, common)),
                "verbs": upos == "VERB",
                "nouns": upos == "NOUN" and looks_nominal(entry),
            }
            place = {"para": record["para"], "span": [word["w"], word["w"] + 1]}
            for name in [name for name, need in needed.items() if need]:
                lists[name].setdefault(entry, {"word": entry, "count": 0} | place)["count"] += 1
    found = list(lists["undecided"].values())
    return found, list(lists["verbs"].values()), list(lists["nouns"].values())


def lexical_keys(text: str) -> list[str]:
    """Return the keys of the words of a block that have a letter or a digit.

    The texts of the cases for a revision have no token of two words.
    """
    record = words_record("p00", text, {}, BLOCK_SPANS.get(sha(text), []))
    return [key(word["form"]) for word in record["words"] if LEXICAL.search(word["form"])]


def likeness(first: list[str], second: list[str]) -> Fraction:
    """Return how much two blocks are alike: the share of their runs of words that both have.

    The runs are of two words, or of one word if a block has one word. The
    share is of the block with more distinct runs.
    """
    size = min(2, len(first), len(second))
    if size == 0:
        return Fraction(0)
    runs = [
        {tuple(keys[at : at + size]) for at in range(len(keys) - size + 1)}
        for keys in (first, second)
    ]
    return Fraction(len(runs[0] & runs[1]), max(len(runs[0]), len(runs[1])))


def align(
    old: list[tuple[str, str]], last: int, new: list[str]
) -> tuple[list[tuple[str, str]], list[str], int]:
    """Return the alignment of the blocks of a new text with the blocks of the version before.

    `old` holds the id and the text of each old block, and `last` is the
    number of the last id. The result has the id and the status of each new
    block, the ids of the removed blocks, and the number of the new last id.

    First, each new block takes the first free old block with its text. Then
    each other new block, in text order, takes the free old block that is most
    like it, if the two share half of their runs or more. Each other new block
    gets the next id.
    """
    free = list(old)
    same: list[str | None] = []
    for text in new:
        partner = next((item for item in free if item[1] == text), None)
        free = [item for item in free if item is not partner]
        same.append(partner[0] if partner else None)
    changes: list[tuple[str, str]] = []
    for text, found in zip(new, same, strict=True):
        scored = [
            (likeness(lexical_keys(text), lexical_keys(other)), -place, para)
            for place, (para, other) in enumerate(free)
        ]
        best = max(scored, default=(Fraction(0), 0, ""))
        if found is not None:
            changes.append((found, "unchanged"))
        elif best[0] >= Fraction(1, 2):
            free = [item for item in free if item[0] != best[2]]
            changes.append((best[2], "changed"))
        else:
            last += 1
            changes.append((f"p{last:02d}", "new"))
    return changes, [para for para, _ in free], last


def validated(
    record: Json, sentences: Sequence[Sequence[syntax.Row]]
) -> tuple[list[syntax.Fault], bool]:
    """Return the findings of the validation of an annotation of a paragraph, and its verdict."""
    forms = [word["form"] for word in record["words"]]
    return syntax.validate(forms, sentences, lambda form: LEXICAL.search(form) is not None)


def annotation_findings(
    found: Sequence[syntax.Fault], record: Json, text: str, reader: str
) -> list[Json]:
    """Return the records of the findings of the validation of an annotation by a reader.

    `record` is the record of the words of the paragraph, and `text` is its text.
    """
    items: list[Json] = []
    for fault in found:
        start, stop = fault.span
        place = {
            "para": record["para"],
            "span": [start, stop],
            "quote": quote_of(record, text, start, stop),
        }
        items.append(
            {
                "key": finding_key(fault.check, place, fault.evidence, [reader]),
                "check": fault.check,
                "severity": fault.severity,
                **place,
                "message": fault.message,
                "evidence": fault.evidence,
                "repairs": [fault.repair],
                "readers": [reader],
                "flags": [],
                "blame": "open",
                "status": "open",
            }
        )
    return items


ATTACH_REPAIR = (
    "Read the sentence in the two ways. If a reader can take it in the two ways, change the "
    "sentence so that it has one structure. If one annotation is wrong, send it again with "
    "syntax_put."
)
"""The repair of a finding of `DIFF-ATTACH`."""


def head_text(rows: Sequence[syntax.Word], row: syntax.Word) -> str:
    """Return the head of a row as text: its form and its number, or the fact that it is a root."""
    if row.head is None:
        return "no head (the root of its sentence)"
    return f'"{rows[row.head].form}" ({row.head})'


Rows = tuple[str, Sequence[syntax.Word]]
"""The typed rows of an annotation of a paragraph, with the name of its reader."""


def attach_findings(record: Json, text: str, first: Rows, second: Rows) -> list[Json]:
    """Return the findings of `DIFF-ATTACH` for two annotations of one paragraph.

    A word to which the two annotations give two heads has a finding: a note
    that rests on the two readers. A word that one of them takes as a
    punctuation mark has none.
    """
    (reader, rows), (other, other_rows) = first, second
    items: list[Json] = []
    for one, two in zip(rows, other_rows, strict=True):
        if one.head == two.head or "PUNCT" in {one.upos, two.upos}:
            continue
        heads = [head_text(rows, one), head_text(other_rows, two)]
        place = {
            "para": record["para"],
            "span": [one.word, one.word + 1],
            "quote": quote_of(record, text, one.word, one.word + 1),
        }
        evidence = {"heads": heads}
        message = (
            f'The readers {reader} and {other} give the word "{one.form}" two heads: '
            f"{' and '.join(heads)}. The structure of the sentence is possibly ambiguous."
        )
        items.append(
            {
                "key": finding_key("DIFF-ATTACH", place, evidence, [reader, other]),
                "check": "DIFF-ATTACH",
                "severity": "note",
                **place,
                "message": message,
                "evidence": evidence,
                "repairs": [ATTACH_REPAIR],
                "readers": [reader, other],
                "flags": [],
                "blame": "open",
                "status": "open",
            }
        )
    return items


def is_current(annotation: str, record: Json) -> bool:
    """Say whether a stored annotation is a correct annotation of the words of a paragraph."""
    sentences, faults = syntax.read_conllu(annotation)
    return not faults and validated(record, sentences)[1]


def parsed(
    records: Sequence[Json], paras: Sequence[str], annotations: Mapping[str, Mapping[str, str]]
) -> tuple[list[Json], list[Json]]:
    """Return the records of a version with its syntax layer, and the findings of the layer.

    `annotations` holds the annotations of the version: for each reader, the
    text for each paragraph. An annotation is current if it is a correct
    annotation of the words of its paragraph. The annotation in force for a
    paragraph is the current annotation of the first reader in the order of
    the names: the record of such a paragraph gets the name of the reader in
    the field `reader`, the sentences of the annotation in the field
    `sentences`, and the rows of the annotation, each with its place in the
    paragraph, in the field `rows`. The findings are the warnings and the notes of each current
    annotation, in the order of the readers and then of the paragraphs. After them come the
    findings of `DIFF-ATTACH`: the words to which the annotation in force of a paragraph and
    another current annotation of it give two heads.
    """
    with_layer = [dict(record) for record in records]
    remarks: list[Json] = []
    current: dict[str, list[Rows]] = {}
    for reader in sorted(annotations):
        for record, text in zip(with_layer, paras, strict=True):
            annotation = annotations[reader].get(record["para"])
            if annotation is None or not record["words"] or not is_current(annotation, record):
                continue
            sentences, _ = syntax.read_conllu(annotation)
            remarks += annotation_findings(validated(record, sentences)[0], record, text, reader)
            current.setdefault(record["para"], []).append((reader, syntax.typed(sentences)))
            if "reader" not in record:
                ends = list(itertools.accumulate(len(sentence) for sentence in sentences))
                record["reader"] = reader
                record["sentences"] = list(zip([0, *ends], ends, strict=False))
                record["rows"] = syntax.typed(sentences)
    apart = [
        item
        for reader in sorted(annotations)
        for record, text in zip(with_layer, paras, strict=True)
        for name, rows in current.get(record["para"], [])[1:]
        if name == reader
        for item in attach_findings(record, text, current[record["para"]][0], (name, rows))
    ]
    return with_layer, remarks + apart


def without_layer(records: Sequence[Json]) -> list[Json]:
    """Return the records of a version without its syntax layer."""
    return [
        {name: value for name, value in record.items() if name not in LAYER_FIELDS}
        for record in records
    ]


def in_text_order(found: Sequence[Json], records: Sequence[Json]) -> list[Json]:
    """Return the findings in words in text order, and then the other findings.

    The order is by paragraph, then by the first word, then by the word after
    the last word, then by the id of the check. Two findings with one place and
    one check keep their order.
    """
    order = {record["para"]: number for number, record in enumerate(records)}
    in_words = [item for item in found if "para" in item]
    in_words.sort(key=lambda item: (order[item["para"]], *item["span"], item["check"]))
    return in_words + [item for item in found if "para" not in item]


def carried(
    annotations: Mapping[str, Mapping[str, str]], records: list[Json]
) -> tuple[list[Json], list[Json]]:
    """Return the annotations that a version takes, and those of them that are stale.

    `annotations` holds the annotations of the version before it: for each
    reader, the text for each paragraph. `records` are the records of the
    words of the new version. The annotations are in the order of the names
    of the readers, and then in the order of the paragraphs.
    """
    kept: list[Json] = []
    stale: list[Json] = []
    for reader in sorted(annotations):
        for record in records:
            para = record["para"]
            if para in annotations[reader]:
                text = annotations[reader][para]
                kept.append({"reader": reader, "para": para, "conllu": text})
                if not is_current(text, record):
                    stale.append({"reader": reader, "para": para})
    return kept, stale


def stale_lines(stale: list[Json]) -> list[str]:
    """Return the line of text about the stale annotations, or no line."""
    readers = list(dict.fromkeys(item["reader"] for item in stale))
    named = [
        f"{reader} for {', '.join(item['para'] for item in stale if item['reader'] == reader)}"
        for reader in readers
    ]
    if not named:
        return []
    advice = "Send a new annotation of each of these paragraphs with syntax_put."
    return [f"Stale annotations: {'; '.join(named)}. {advice}"]


def stale_reading_lines(stale: list[Json]) -> list[str]:
    """Return the line of text about the stale paragraphs of the readings, or no line."""
    if not stale:
        return []
    advice = "The items for these paragraphs are removed: send them again with reading_put."
    return [f"Stale readings: {by_reader(stale)}. {advice}"]


def stale_intent_lines(stale: Sequence[str]) -> list[str]:
    """Return the line of text about the stale paragraphs of the intent sheet, if there are some."""
    if not stale:
        return []
    these = "this paragraph" if len(stale) == 1 else "these paragraphs"
    line = (
        f"Stale paragraphs of the intent sheet: {', '.join(stale)}. The sheet has no place in "
        f"{these} now: send the sheet again with intent_put."
    )
    return [line]


def doc_revise(  # noqa: PLR0913 - the version before, the new text and the fields of a request
    before: Version,
    source: str,
    paras: list[str],
    lexicon: Json,
    log: list[Json] | None = None,
    *,
    packs: list[str] | None = None,
    splits: Splits | None = None,
    annotations: Mapping[str, Mapping[str, str]] | None = None,
    readings: Mapping[str, Json] | None = None,
    sheet: Json | None = None,
    texts: Texts | None = None,
) -> Json:
    """Return the response of `doc_revise`.

    `before` is the version that the author revised. `source` is the new
    text, `paras` are the texts of its blocks of text, and `splits` holds the
    words of each of its tokens that is more than one word. `annotations` are
    the syntax annotations of the version before, `readings` are the records
    of its readings, by the names of the readers, and `sheet` is the record of
    its intent sheet.
    """
    ids = [block["id"] for block in before.record["blocks"] if "id" in block]
    changes, removed, last = align(
        list(zip(ids, before.paras, strict=True)), int(before.record["last_id"][1:]), paras
    )
    new_ids = [para for para, _ in changes]
    blocks, records = layers(source, paras, splits or {}, new_ids, f"p{last:02d}")
    kept, stale = carried(annotations or {}, records)
    stamps = {record["para"]: str(record["sha"]) for record in records}
    reread: list[Json] = []
    stale_readings: list[Json] = []
    for reader in sorted(readings or {}):
        current, gone = reading.current((readings or {})[reader], stamps.get)
        reread.append(reading.stamped(current, stamps.get, SCHEMA))
        stale_readings += [{"reader": reader, "para": para} for para in gone]
    carried_sheet: Json = {}
    stale_intent: list[str] = []
    if sheet is not None:
        kept_sheet, stale_intent = intent.current(sheet, stamps.get)
        carried_sheet = {"intent": intent.stamped(kept_sheet, stamps.get, SCHEMA)}
    waivers, faults = source_waivers(source, paras, new_ids)
    fields, style_lines = style(
        records,
        paras,
        lexicon,
        log or [],
        chosen=packs,
        about_source=source_findings(source) + faults,
        waivers=waivers,
        reopen=True,
        annotations=annotations,
        readings={record["reader"]["id"]: record for record in reread},
        texts=texts,
    )
    document, number = before.handle.split("@v")
    revised = f"{document}@v{int(number) + 1:03d}"
    version, lines = described(source, records, dict(changes))
    statuses = [status for _, status in changes]
    counts = ", ".join(
        f"{statuses.count(status)} {status}" for status in ("unchanged", "changed", "new")
    )
    summary = [
        f"Revised {before.handle} to {revised}: {size_of(version)}.",
        f"Paragraphs: {counts}, {len(removed)} removed.",
        *lines[: len(paras)],
        *([f"Removed: {', '.join(removed)}."] if removed else []),
        *lines[len(paras) :],
        *stale_lines(stale),
        *stale_reading_lines(stale_readings),
        *stale_intent_lines(stale_intent),
    ]
    return {
        "schema": SCHEMA,
        "doc": revised,
        **version,
        "removed": removed,
        "annotations": kept,
        "stale": stale,
        "readings": reread,
        "stale_readings": stale_readings,
        "stale_intent": stale_intent,
        **carried_sheet,
        "text": "\n".join(summary + style_lines),
        "records": {"blocks": blocks} | {f"{record['para']}.words": record for record in records},
        **fields,
    }


def style_check(  # noqa: PLR0913 - the fields of a request and the hand-made splits of a draft
    source: str,
    paras: list[str],
    lexicon: Json,
    splits: Splits | None = None,
    log: list[Json] | None = None,
    *,
    packs: list[str] | None = None,
    only: list[str] | None = None,
    annotations: Mapping[str, Mapping[str, str]] | None = None,
    readings: Mapping[str, Json] | None = None,
    texts: Texts | None = None,
) -> Json:
    """Return the response of `style_check`.

    `packs` names the packs that run, and `only` names the paragraphs whose
    findings the response lists. `annotations` are the syntax annotations of
    the version, and `readings` are the records of its readings.
    """
    _, records = layers(source, paras, splits or {})
    waivers, _ = source_waivers(source, paras)
    fields, lines = style(
        records,
        paras,
        lexicon,
        log or [],
        chosen=packs,
        only=only,
        waivers=waivers,
        annotations=annotations,
        readings=readings,
        texts=texts,
    )
    return {"schema": SCHEMA, "text": "\n".join(lines), **fields}


def finding_set(finding: str, status: str, blame: str, reason: str) -> Json:
    """Return the response of `finding_set` for a decision that the log accepts."""
    record = {"finding": finding, "status": status, "blame": blame, "reason": reason}
    text = f"{finding} is now {status}" + (f": {reason}" if reason else ".")
    return {"schema": SCHEMA, "record": record, "append": [record], "text": text}


def words(source: str, paras: list[str], asked: list[str], splits: Splits | None = None) -> Json:
    """Return the response of `words` for the paragraph ids `asked`."""
    _, records = layers(source, paras, splits or {})
    forms = {record["para"]: [word["form"] for word in record["words"]] for record in records}
    tables = [
        para + "\n" + "".join(f"{number}\t{form}\n" for number, form in enumerate(forms[para]))
        for para in asked
    ]
    return {
        "schema": SCHEMA,
        "paras": [{"id": para, "words": forms[para]} for para in asked],
        "text": "\n".join(tables),
    }


def report_item(item: Json) -> str:
    """Return the list item of a report for a finding."""
    place = ""
    if "para" in item:
        start, stop = item["span"]
        place = f', words [{start}, {stop}) "{item["quote"]}"'
    decided = "" if item["status"] == "open" else f" Status: {item['status']}."
    head = f"- {item['id']} {item['check']} {item['severity']}{place}"
    repairs = f" Repair: {' '.join(item['repairs'])}"
    return f"{head}. {item['message']}{provenance(item)}{repairs}{decided}"


def left_out(waiver: Json, records: list[Json], lexicon: Json, sources: Sequence[Json] = ()) -> int:
    """Return the number of hits that a waiver of the source leaves out.

    A waiver for a rule that is off leaves out no hit. `sources` are the
    well-formed readings of the version: the hits of a rule that a reading
    refines are its hits for each reader, each one time.
    """
    ran = [
        rule
        for rule in configured(lexicon, PACKS, records, sources)
        if rule["status"] == "run" and rule["id"] == waiver["rule"]
    ]
    found: set[tuple[bool, Hit]] = set()
    for rule in ran:
        views = (
            [read_by(records, source) for source in sources]
            if reads_reading(rule) and sources
            else [records]
        )
        for view in views:
            first, more = found_hits(rule, view, lexicon)
            found |= {(False, hit) for hit in first} | {(True, hit) for hit in more}
    return sum(1 for _, hit in found if records[hit[0]]["para"] == waiver["para"])


def waivers_of(found: list[Json], log: list[Json], in_source: list[tuple[Json, int]]) -> list[Json]:
    """Return the waivers of a report.

    A waiver by the tool is a finding with the status `waived`: it has the
    reason of its last decision. A waiver in the source has the number of
    hits that it leaves out.
    """
    reasons = {record["finding"]: record["reason"] for record in log if "finding" in record}
    by_tool = [
        {"by": "tool", "finding": item["id"], "reason": reasons[item["id"]]}
        for item in found
        if item["status"] == "waived"
    ]
    return by_tool + [{"by": "source", "hits": hits} | waiver for waiver, hits in in_source]


def waiver_line(waiver: Json) -> str:
    """Return the line of a report for a waiver."""
    if waiver["by"] == "tool":
        return f"- {waiver['finding']}: {waiver['reason']}"
    hits = plural(waiver["hits"], "hit")
    place = f"{waiver['rule']} in {waiver['para']}"
    return f"- {place} (comment in the source, {hits} left out): {waiver['reason']}"


def registered_words(records: Sequence[Json], lexicon: Json) -> list[Json]:
    """Return the words of a document that have a register, in the order of their first places.

    A word has the name of the reader who decided its register, if the last
    document that gives the register also names a reader for the word.
    """
    registers = registers_of(lexicon)
    last = {
        word: document.get("decided", {}).get(word)
        for document in documents_of(lexicon)
        for word in document.get("register", {})
    }
    keys = dict.fromkeys(key(word["form"]) for record in records for word in record["words"])
    return [
        {"word": word, "register": registers[word]} | ({"reader": last[word]} if last[word] else {})
        for word in keys
        if word in registers
    ]


def coherence_of(  # noqa: PLR0913 - the layers of a version
    records: Sequence[Json],
    texts: Sequence[str],
    lexicon: Json,
    stored: Mapping[str, Json],
    profile: Json | None,
    *,
    proofs: Mapping[str, Json],
) -> tuple[Json | None, list[Json]]:
    """Return what tier T3 knows of a version for a report, and the findings of the tier.

    A request with no profile has no check of the tier. With a profile, the
    first value has the name of the profile, and the blocked paragraphs of
    each reader with a well-formed reading. `proofs` has the runs of proof
    files that the server has: the labelling reads the verdicts of the logic.
    """
    if profile is None:
        return None, []
    layer = coherence_layer(records, texts, lexicon, stored, profile, proofs=proofs)
    known = {
        "profile": profile["name"],
        "readings": [
            {"reader": item["reader"]["id"], "blocked": item["blocked"]} for item in layer
        ],
    }
    return known, [finding for item in layer for finding in item["findings"]]


def coherence_lines(coherent: Json | None) -> list[str]:
    """Return the lines of a report about tier T3.

    They name the profile and the readers of the readings that the tier
    reads, and the paragraphs that an open obligation blocks.
    """
    if coherent is None:
        return ["Tier T3: not run. The request has no profile."]
    readings: list[Json] = coherent["readings"]
    if not readings:
        return [f"Tier T3: the profile {coherent['profile']}; no well-formed reading."]
    readers = ", ".join(item["reader"] for item in readings)
    closed = "; ".join(
        f"{item['reader']} for "
        + ", ".join(
            f"{para['para']} ({plural(para['open'], 'open obligation')})"
            for para in item["blocked"]
        )
        for item in readings
        if item["blocked"]
    )
    lines = [f"Tier T3: the profile {coherent['profile']}; the readings of {readers}."]
    if closed:
        lines.append(
            f"Paragraphs that tier T3 does not read: {closed}. An obligation with no answer "
            "blocks the tier for its paragraph."
        )
    return lines


def report_markdown(  # noqa: PLR0913 - the version, its layers and what the report lists
    handle: str,
    draft: Draft,
    found: list[Json],
    waivers: list[Json],
    lexicon: Json,
    *,
    records: Sequence[Json],
    states: Sequence[Json],
    read: Sequence[Json],
    sheet_line: str,
    comparisons: Sequence[Json],
    sources: Sequence[Json],
    coherent: Json | None = None,
    logical: Sequence[Json] = (),
) -> str:
    """Return the Markdown text of a report that shows every finding.

    `logical` has what tier T4 knows of each well-formed reading.

    `waivers` are the waivers of the report: by the tool and in the source.
    `records` are the records of the words, with the syntax layer, `states`
    are the stored annotations with their states, `read` is what the checks
    know of each stored reading, `sheet_line` is the line about the intent
    sheet, `sources` are the well-formed readings of the version, and
    `coherent` is what tier T3 knows of the version, if the request has a
    profile.
    """
    blocks, _ = layers(draft.source, draft.paras, draft.splits)
    by_severity = {
        name: sum(1 for item in found if item["severity"] == name) for name in SEVERITIES
    }
    still_open = sum(1 for item in found if item["status"] == "open")
    size = f"{plural(len(draft.paras), 'paragraph')}, {plural(word_count(records), 'word')}"
    totals = ", ".join(f"{by_severity[name]} {name}" for name in SEVERITIES)
    lines = [
        f"# Report for {handle}",
        "",
        f"baroco {VERSION}. Source SHA-256 {sha(draft.source)}. {size}.",
        "",
        f"Findings: {len(found)} ({totals}). Open: {still_open}.",
        "",
    ]
    for para in [block["id"] for block in blocks["blocks"] if "id" in block]:
        here = [item for item in found if item.get("para") == para]
        if here:
            lines += [f"## {para}", "", *[report_item(item) for item in here], ""]
    about_document = [report_item(item) for item in found if "para" not in item]
    lines += ["## Document", ""]
    lines += [*(about_document or ["No finding is about the document as a whole."]), ""]
    lines += ["## Checks", ""]
    in_source = [waiver for waiver in waivers if waiver["by"] == "source"]
    lines += [check_line(rule) for rule in rules_of(lexicon, PACKS, in_source, records, sources)]
    lines += [f"- {line}" for line in inactive_lines(lexicon, records)]
    in_force = [
        {"para": record["para"], "reader": record["reader"]}
        for record in records
        if "reader" in record
    ]
    without = gaps_of(records)
    stale = [item for item in states if item["state"] == "stale"]
    others = [
        item
        for item in states
        if item["state"] == "current"
        and {"para": item["para"], "reader": item["reader"]} not in in_force
    ]
    lines += [f"- {line}" for line in in_force_lines(in_force)]
    if not in_force:
        lines.append("- No syntax annotation is in force.")
    elif others:
        lines.append(f"- Current syntax annotations that are not in force: {by_reader(others)}.")
    if stale:
        lines.append(
            f"- Stale syntax annotations: {by_reader(stale)}. No check reads a stale annotation."
        )
    if in_force and without:
        lines.append(f"- No syntax annotation is in force for {', '.join(without)}.")
    raised, quiet = obligations_of(records, draft.paras, lexicon)
    lines += [*reading_check_lines(read, records, sources), f"- {sheet_line}"]
    lines += [
        *(f"- {line}" for line in coherence_lines(coherent)),
        *(f"- {line}" for line in validity_lines(logical)),
        "- Tier T5: not in this build.",
        "",
        "## Obligations",
        "",
    ]
    lines += [f"- {oblig.count_line(raised)}", f"- {oblig.silent_line(oblig.silent_counts(quiet))}"]
    lines += [
        *reading_number_lines(read, sum(1 for record in records if record["words"])),
        "",
        "## Readers",
        "",
        *reader_lines(read, states),
        "",
        "## Comparisons",
        "",
        *(comparison_lines(comparisons) or ["None."]),
    ]
    lines += ["", "## Waivers", ""]
    lines += [waiver_line(waiver) for waiver in waivers] or ["None."]
    lines += ["", "## Lexicon overrides", ""]
    lines += [
        f'- The class {drop["cls"]} does not have "{member_text(drop["member"])}": '
        "a lexicon document drops it."
        for drop in drops_of(lexicon)
    ] + [
        f'- The class {item["cls"]} has "{item["member"]}": the reader {item["reader"]} added it.'
        for item in added_members(lexicon)
    ] or ["None."]
    lines += ["", "## Registers", ""]
    lines += [
        f"- {item['word']}: {item['register']}, "
        + (f"decided by {item['reader']}" if "reader" in item else "in a lexicon file")
        for item in registered_words(records, lexicon)
    ] or ["None."]
    _, verbs, nouns = audit_lists(records, lexicon, [])
    lines += ["", "## Lexicon audit", ""]
    if in_force:
        lines.append(
            f"- Verbs with no decision on the class animate: {named(verbs)}."
            if verbs
            else "- Each verb has a decision on the class animate."
        )
        lines.append(
            "- Nouns that look like nominalisations, with no decision on the class nominal: "
            f"{named(nouns)}."
            if nouns
            else "- Each noun that looks like a nominalisation has a decision on the class nominal."
        )
    else:
        lines.append(
            "- The audit of the verbs and of the nouns needs the layer syntax: no paragraph has "
            "an annotation in force."
        )
    reasons = uncertified(verbs, nouns, records)
    lines.append(
        f"- The pack clarity is not certified for this document: {', and '.join(reasons)}."
        if reasons
        else "- The pack clarity is certified for this document: each paragraph has a syntax "
        "annotation in force, and the lists of the audit are empty."
    )
    return "\n".join([*lines, ""])


def named_reader(layer: Json) -> str:
    """Return the name of the reader of a stored reading."""
    return str(layer["reader"]["id"])


def reader_line(reader: Json) -> str:
    """Return the list item of a report for the record of a reader."""
    saw = ", ".join(reader["saw"]) or "nothing"
    return (
        f"- {reader['id']}: role {reader['role']}, independence {reader['independence']}; "
        f"saw {saw}."
    )


def comparison_lines(comparisons: Sequence[Json]) -> list[str]:
    """Return the list item of a report for each comparison: its two sides and the agreement."""
    return [
        f"- Comparison of {compare.sides_text(comparison)}: "
        f"{compare.agreement_text(comparison['items'], compare.ITEM_KINDS)}."
        for comparison in comparisons
    ]


def reading_check_lines(
    read: Sequence[Json], records: Sequence[Json], sources: Sequence[Json]
) -> list[str]:
    """Return the list items of a report about tier T2.

    The items name the readers and the stale paragraphs. `sources` are the
    well-formed readings of the version. If the version has one, the last
    item names the paragraphs of `records` with a word that none of them
    reads.
    """
    if not read:
        return ["- Tier T2: no reading."]
    lines = [f"- Tier T2: the readings of {', '.join(named_reader(item) for item in read)}."]
    gone = [{"reader": named_reader(item), "para": para} for item in read for para in item["stale"]]
    if gone:
        lines.append(
            f"- Stale paragraphs of readings: {by_reader(gone)}. No check reads the items of a "
            "stale paragraph."
        )
    unread = unread_paras(records, sources) if sources else []
    if unread:
        lines.append(f"- No well-formed reading reads {', '.join(unread)}.")
    return lines


def reading_number_lines(read: Sequence[Json], with_words: int) -> list[str]:
    """Return the list item of a report for the numbers of each reading.

    `with_words` is the number of paragraphs with a word: a reading that reads
    each of them reads each paragraph.
    """
    lines: list[str] = []
    for item in read:
        scope = item["scope"]
        reads = (
            "no paragraph"
            if not scope
            else "each paragraph"
            if len(scope) == with_words
            else ", ".join(scope)
        )
        lines.append(f"- Reading of {named_reader(item)}: {reads}. {tally_text(item['tally'])}")
    return lines


def reader_lines(read: Sequence[Json], states: Sequence[Json]) -> list[str]:
    """Return the list items of the section of a report about the readers, in name order.

    A reader with a reading has its record. A reader with a syntax annotation
    and no reading has no record.
    """
    known = {named_reader(item): reader_line(item["reader"]) for item in read}
    others = {
        str(item["reader"]): f"- {item['reader']}: syntax annotations; the reader has no record."
        for item in states
        if item["reader"] not in known
    }
    return [line for _, line in sorted((known | others).items())] or ["None."]


def tally_text(numbers: Sequence[Json]) -> str:
    """Return the numbers of a reading as text.

    The text has the obligations, those with no answer by kind, and the
    reasons for no answer with the number of obligations of their kind.
    """
    reasons = [item for item in numbers if item["na"]]
    rates = ", ".join(f"{item['kind']} {item['na']} of {item['total']}" for item in reasons)
    return (
        f"Obligations: {sum(item['total'] for item in numbers)}; open: "
        f"{with_kinds([(item['kind'], item['open']) for item in numbers])}; reasons for no "
        f"answer: {sum(item['na'] for item in reasons)}" + (f" ({rates})." if reasons else ".")
    )


def named(words: Sequence[Json]) -> str:
    """Return the words of a list of an audit, with a comma between each two of them."""
    return ", ".join(word["word"] for word in words)


def argdown_text(text: str) -> str:
    """Return a text of a reader for one line of an Argdown document.

    A space is in the place of each line break and each tab, and two slashes
    do not follow each other: in Argdown, `//` starts a comment.
    """
    flat = re.sub(r"[\n\r\t]", " ", text)
    while "//" in flat:
        flat = flat.replace("//", "/ /")
    return flat


def argdown_relation(reader: str, steps: Mapping[str, Json], attack: Json) -> str:
    """Return the relation line of an attack below the step that attacks.

    An attack that rebuts points at the conclusion of its target, an attack
    that undermines points at the premise that it denies, and an attack that
    undercuts points at the step. An attack with no such statement points at
    the step.
    """
    target = steps.get(attack["tgt"])
    step = f"<{reader} {attack['tgt']}>"
    if attack["how"] == "undercut":
        return f"    _> {step}"
    if attack["how"] == "undermine" and attack.get("on"):
        return f"    -> [{reader} {attack['on']}]"
    if attack["how"] == "rebut" and target:
        return f"    -> [{reader} {target['concl']}]"
    return f"    -> {step}"


def argdown_step(reader: str, step: Json) -> list[str]:
    """Return the top-level elements of a step: an argument with its premises and conclusion.

    A step with no premise is an argument that supports its conclusion.
    """
    title = f"<{reader} {step['id']}>"
    conclusion = f"[{reader} {step['concl']}]"
    if not step["prems"]:
        return [f"{title}\n    +> {conclusion}"]
    numbered = [
        f"({number}) [{reader} {prem}]" for number, prem in enumerate(step["prems"], start=1)
    ]
    last = f"({len(numbered) + 1}) {conclusion}"
    return [title, "\n".join([*numbered, "--", step["mode"], "--", last])]


def argdown_blocks(source: Json) -> list[str]:
    """Return the top-level elements of an Argdown document for the map of one reading.

    Each proposition is a statement with its gloss, the thesis has a tag, each
    step is an argument with its premises, its mode and its conclusion, and
    the attacks of a step are relations below the step.
    """
    reader = source["reader"]["id"]
    chart: Json = source["map"]
    steps: list[Json] = chart.get("steps", [])
    by_id = {step["id"]: step for step in steps}
    props: Json = chart.get("props", {})
    blocks = [f"[{reader} {name}]: {argdown_text(props[name]['gloss'])}" for name in sorted(props)]
    if chart.get("thesis"):
        blocks.append(f"[{reader} {chart['thesis']}] #thesis")
    for step in steps:
        blocks += argdown_step(reader, step)
    for step in steps:
        own = [attack for attack in chart.get("attacks", []) if attack["src"] == step["id"]]
        if own:
            relations = [argdown_relation(reader, by_id, attack) for attack in own]
            blocks.append("\n".join([f"<{reader} {step['id']}>", *relations]))
    return blocks


def argdown(handle: str, sources: Sequence[Json]) -> str:
    """Return the Argdown document for a version with some well-formed readings.

    The document has a section for each reading with a map, in the order of
    the readings.
    """
    mapped = [
        source
        for source in sources
        if any(source.get("map", {}).get(part) for part in ("props", "steps", "attacks", "thesis"))
    ]
    body = [
        block
        for source in mapped
        for block in (f"## Reader {source['reader']['id']}", *argdown_blocks(source))
    ] or ["// No reading of this version has an argument map."]
    return "\n\n".join([f"# Argument maps of {handle}", *body]) + "\n"


def report(  # noqa: PLR0913 - the version, its layers and the form of the report
    handle: str,
    draft: Draft,
    lexicon: Json,
    log: list[Json],
    form: str,
    *,
    annotations: Mapping[str, Mapping[str, str]] | None = None,
    readings: Mapping[str, Json] | None = None,
    sheet: Json | None = None,
    profile: Json | None = None,
    proofs: Mapping[str, Json] | None = None,
    texts: Texts | None = None,
) -> Json:
    """Return the response of `report` with the lowest severity `note`.

    `annotations` are the syntax annotations of the version, `readings` are
    the records of its readings, `sheet` is the record of its intent sheet,
    and `profile` is the document of the profile of the request: with it,
    the report has the findings of tier T3. `proofs` has the runs of proof
    files that the server has: the labelling of tier T3 reads the verdicts of
    the logic.
    """
    blocks, plain = layers(draft.source, draft.paras, draft.splits)
    in_source, faults = source_waivers(draft.source, draft.paras)
    records, remarks = parsed(plain, draft.paras, annotations or {})
    records = with_texts(records, texts)
    about_source = source_findings(draft.source) + faults
    read = reading_layer(records, draft.paras, lexicon, readings or {})
    compared, comparisons = comparison_layer(records, draft.paras, lexicon, readings or {}, sheet)
    sources = sound_readings(records, readings or {})
    coherent, third = coherence_of(
        records, draft.paras, lexicon, readings or {}, profile, proofs=proofs or {}
    )
    logical = validity_layer(records, draft.paras, lexicon, readings or {}, proofs or {})
    fourth = [item for layer in logical for item in layer["findings"]]
    second = flagged(read, [*(item for layer in read for item in layer["findings"]), *compared])
    every = current_findings(
        records,
        draft.paras,
        lexicon,
        PACKS,
        in_source,
        remarks=remarks,
        about_source=about_source,
        of_readings=[*second, *third, *fourth],
        sources=sources,
    )
    found, new = recorded(every, log)
    waivers = waivers_of(
        found, log, [(waiver, left_out(waiver, records, lexicon, sources)) for waiver in in_source]
    )
    states = stored_states(annotations or {}, plain)
    sheet_state, sheet_line = intent.state(
        sheet, {record["para"]: str(record["sha"]) for record in records}.get
    )
    if form == "argdown":
        return {
            "schema": SCHEMA,
            "format": "argdown",
            "text": argdown(handle, sources),
            "append": new,
        }
    if form == "markdown":
        text = report_markdown(
            handle,
            draft,
            found,
            waivers,
            lexicon,
            records=records,
            states=states,
            read=read,
            sheet_line=sheet_line,
            comparisons=comparisons,
            sources=sources,
            coherent=coherent,
            logical=logical,
        )
        return {"schema": SCHEMA, "format": "markdown", "text": text, "append": new}
    _, verbs, nouns = audit_lists(records, lexicon, [])
    raised, quiet = obligations_of(records, draft.paras, lexicon)
    still_open = sum(1 for item in found if item["status"] == "open")
    content = {
        "doc": handle,
        "version": VERSION,
        "sha": sha(draft.source),
        "paras": len(draft.paras),
        "words": word_count(records),
        "counts": {
            "shown": len(found),
            "hidden": 0,
            "open": still_open,
            **{name: sum(1 for item in found if item["severity"] == name) for name in SEVERITIES},
        },
        "min_severity": "note",
        "paragraphs": [
            {
                "id": block["id"],
                "findings": [item for item in found if item.get("para") == block["id"]],
            }
            for block in blocks["blocks"]
            if "id" in block and any(item.get("para") == block["id"] for item in found)
        ],
        "document": [item for item in found if "para" not in item],
        "packs": list(PACKS),
        "rules": rules_of(lexicon, PACKS, in_source, records, sources),
        "in_force": [
            {"para": record["para"], "reader": record["reader"]}
            for record in records
            if "reader" in record
        ],
        "syntax": states,
        "inactive_entries": inactive_entries(lexicon, records),
        "waivers": waivers,
        "drops": drops_of(lexicon),
        "added": added_members(lexicon),
        "audit": {"verbs": verbs, "nouns": nouns},
        "certified": [] if uncertified(verbs, nouns, records) else ["clarity"],
        "obligations": {
            "counts": oblig.kind_counts(raised),
            "silent": oblig.silent_counts(quiet),
        },
        "readers": [layer["reader"] for layer in read],
        "readings": [
            {
                "reader": named_reader(layer),
                "scope": layer["scope"],
                "stale": layer["stale"],
                "obligations": layer["tally"],
            }
            for layer in read
        ],
        "intent_sheet": sheet_state,
        "comparisons": [
            {
                "a": comparison["first"],
                "b": comparison["second"],
                "rates": compare.rates(comparison["items"]),
                "unaligned": {"a": comparison["first_only"], "b": comparison["second_only"]},
            }
            for comparison in comparisons
        ],
        "coherence": coherent,
        "validity": [
            {
                "reader": layer["reader"]["id"],
                "blocked": layer["blocked"],
                "steps": [
                    {"id": result.step["id"]} | valid.fields_of(result)
                    for result in layer["results"]
                ],
                "commitments": valid.commitments_fields(layer["commitments"]),
                "restated": valid.restated_fields(layer["drifts"]),
                "awaited": awaited_count(layer),
            }
            for layer in logical
            if layer["formal"]
        ],
        "registers": registered_words(records, lexicon),
    }
    text = f"Report for {handle}: {plural(len(found), 'finding')}, {still_open} open."
    return {"schema": SCHEMA, "format": "json", "text": text, "report": content, "append": new}


def rejected(code: str, message: str) -> Json:
    """Return the response to a rejected request."""
    return {"schema": SCHEMA, "error": {"code": code, "message": message}}


def syntax_request(  # noqa: PLR0913 - the fields of a request
    draft: Draft,
    para: str,
    reader: str,
    conllu: str,
    log: Sequence[Json] | None = None,
    *,
    lexicon: Json | None = None,
    annotations: Mapping[str, Mapping[str, str]] | None = None,
) -> Json:
    """Return a request of `syntax_put` for a paragraph of the first version of a draft.

    With no lexicon, the request has the lexicon of the syntax cases, which
    has no trigger. `annotations` are the annotations that the workspace has.
    """
    record, _ = layers(draft.source, draft.paras, draft.splits)
    request: Json = {
        "schema": SCHEMA,
        "para": para,
        "reader": reader,
        "conllu": conllu,
        "source": draft.source,
        "blocks": record,
        "lexicon": lexicon or SYNTAX_LEXICON,
    }
    if annotations is not None:
        request["syntax"] = annotations
    return request if log is None else request | {"log": list(log)}


def parser_sentences(draft: Draft, para: str) -> list[list[str]]:
    """Return the forms of the words of each provisional sentence of a paragraph."""
    _, bare = layers(draft.source, draft.paras, draft.splits)
    record = next(item for item in bare if item["para"] == para)
    forms = [word["form"] for word in record["words"]]
    return [forms[start:stop] for start, stop in sentences_of(record) if start < stop]


def parse_request(  # noqa: PLR0913 - the fields of a request
    draft: Draft,
    para: str,
    reader: str,
    output: str | None = None,
    *,
    lexicon: Json | None = None,
    annotations: Mapping[str, Mapping[str, str]] | None = None,
) -> Json:
    """Return a request of `syntax_parse` for a paragraph of the first version of a draft.

    `output` is the output of a parser, for the second call.
    """
    request = syntax_request(draft, para, reader, "", lexicon=lexicon, annotations=annotations)
    del request["conllu"]
    return request if output is None else request | {"parsed": output}


def fitted(draft: Draft, para: str, output: str) -> str | None:
    """Return the output of a parser as an annotation of a paragraph, as CoNLL-U text.

    Each row has the form of its word and the columns that the checks read.
    There is no annotation if the output has another number of sentences
    than the paragraph, or if a sentence has another number of rows than it
    has words.
    """
    sentences, _ = syntax.read_conllu(output)
    words = parser_sentences(draft, para)
    if [len(sentence) for sentence in sentences] != [len(forms) for forms in words]:
        return None
    lines: list[str] = []
    for sentence, forms in zip(sentences, words, strict=True):
        for item, form in zip(sentence, forms, strict=True):
            feats = "|".join(f"{name}={value}" for name, value in item.feats.items()) or "_"
            columns = [str(item.number), form, item.lemma, item.upos, "_", feats]
            lines.append("\t".join([*columns, str(item.head), item.deprel, "_", "_"]))
        lines.append("")
    return "\n".join(lines[:-1]) + "\n"


def syntax_parse(  # noqa: PLR0913 - the fields of a request
    draft: Draft,
    para: str,
    reader: str,
    output: str | None = None,
    *,
    lexicon: Json | None = None,
    annotations: Mapping[str, Mapping[str, str]] | None = None,
) -> Json:
    """Return the response of `syntax_parse`.

    Without the output of a parser, the response has the words of the
    paragraph for a parser. With an output that keeps the sentences and the
    words, the response is that of `syntax_put` for the rows of the parser.
    An output that does not keep them is rejected.
    """
    words = parser_sentences(draft, para)
    if output is None:
        rows = [
            f"{number}\t{form}\t_\t_\t_\t_\t_\t_\t_\t_\n"
            for forms in words
            for number, form in enumerate(forms, 1)
        ]
        count = len(rows)
        ends = set(itertools.accumulate(len(forms) for forms in words[:-1]))
        text = "".join(line + ("\n" if index in ends else "") for index, line in enumerate(rows, 1))
        return {
            "schema": SCHEMA,
            "para": para,
            "reader": reader,
            "parse": text,
            "sentences": len(words),
            "rows": count,
            "text": (
                f"The words of {para} for a parser: {plural(len(words), 'sentence')}, "
                f'{plural(count, "row")}. Run the parser on the text of the field "parse", and '
                'give its output in the field "parsed".'
            ),
        }
    annotation = fitted(draft, para, output)
    if annotation is None:
        given = [len(sentence) for sentence in syntax.read_conllu(output)[0]]
        needed = [len(forms) for forms in words]
        return rejected(
            "parser-output",
            f"The output of the parser has {plural(len(given), 'sentence')}, with the numbers of "
            f"rows {', '.join(map(str, given))}. The paragraph has "
            f"{plural(len(needed), 'sentence')}, with the numbers of words "
            f"{', '.join(map(str, needed))}. A parser must keep the sentences and the words "
            "that it gets.",
        )
    return syntax_put(draft, para, reader, annotation, lexicon=lexicon, annotations=annotations)


def added_obligations(  # noqa: PLR0913 - the document, the annotation and the layers
    draft: Draft,
    para: str,
    reader: str,
    conllu: str,
    *,
    lexicon: Json,
    annotations: Mapping[str, Mapping[str, str]],
) -> tuple[Json, list[str]]:
    """Return the fields and the lines for the obligations that an accepted annotation adds.

    The annotation in force for the paragraph is that of the first reader in
    the order of the names. If it is this annotation, the new obligations are
    those that the paragraph has with it and does not have, by id, with no
    annotation of this paragraph. The other paragraphs keep their annotations:
    the first use of a technical term is a fact about the document. If the
    annotation in force is that of another reader, this annotation adds none.
    """
    _, bare = layers(draft.source, draft.paras, draft.splits)
    record = next(item for item in bare if item["para"] == para)
    earlier = sorted(
        name
        for name, stored in annotations.items()
        if name < reader and para in stored and is_current(stored[para], record)
    )
    in_force = earlier[0] if earlier else reader
    added: list[Json] = []
    if in_force == reader:
        others = {
            name: {other: text for other, text in stored.items() if other != para}
            for name, stored in annotations.items()
        }
        without, _ = parsed(bare, draft.paras, others)
        with_layer, _ = parsed(
            bare, draft.paras, others | {reader: others.get(reader, {}) | {para: conllu}}
        )
        before = {item["id"] for item in obligations_of(without, draft.paras, lexicon)[0]}
        raised, _ = obligations_of(with_layer, draft.paras, lexicon, [para])
        added = [item for item in raised if item["id"] not in before]
    if in_force != reader:
        other = f"The annotation of the reader {in_force} is in force for {para}"
        lines = [f"{other}, so this annotation adds no obligation."]
    elif added:
        lines = [
            f"Obligations that the annotation adds: {len(added)} ({oblig.kinds_text(added)}).",
            *(oblig.line(item) for item in added),
        ]
    else:
        lines = ["The annotation adds no obligation."]
    return {"in_force": [{"para": para, "reader": in_force}], "obligations": added}, lines


def syntax_put(  # noqa: PLR0913 - the fields of a request
    draft: Draft,
    para: str,
    reader: str,
    conllu: str,
    log: Sequence[Json] = (),
    *,
    lexicon: Json | None = None,
    annotations: Mapping[str, Mapping[str, str]] | None = None,
) -> Json:
    """Return the response of `syntax_put` for an annotation that is CoNLL-U text.

    An annotation with an error is rejected: its findings have no id, and the
    log gets no record. The warnings and the notes of an accepted annotation
    have their ids and their states from the log, and the response has the
    obligations that the annotation adds. With no lexicon, the request has
    the lexicon of the syntax cases.
    """
    _, records = layers(draft.source, draft.paras, draft.splits)
    index = [record["para"] for record in records].index(para)
    record, text = records[index], draft.paras[index]
    sentences, faults = syntax.read_conllu(conllu)
    if faults:
        message = f"The annotation has a fault of the form at line {faults[0][0]}."
        raise ValueError(message)
    found, accepted = validated(record, sentences)
    items = annotation_findings(found, record, text, reader)
    places = {para: (record, text)}
    rows = sum(len(sentence) for sentence in sentences)
    named = f"the annotation of {para} by the reader {reader}"
    response: Json = {
        "schema": SCHEMA,
        "para": para,
        "reader": reader,
        "accepted": accepted,
        "sentences": len(sentences),
        "rows": rows,
    }
    if not accepted:
        lines = [
            (
                f"Rejected {named}: {plural(len(items), 'error')}. Correct the rows and send "
                "the annotation again."
            ),
            *(finding_text(item, places) for item in items[:FINDING_LIMIT]),
        ]
        if len(items) > FINDING_LIMIT:
            lines.append(f"... and {plural(len(items) - FINDING_LIMIT, 'more error')}.")
        return response | {
            "findings": items[:FINDING_LIMIT],
            "findings_total": len(items),
            "append": [],
            "text": "\n".join(lines),
        }
    current, new = recorded(items, list(log))
    still_open = sum(1 for item in current if item["status"] == "open")
    counted = f"Syntax: {plural(len(current), 'finding')}"
    added, added_lines = added_obligations(
        draft,
        para,
        reader,
        conllu,
        lexicon=lexicon or SYNTAX_LEXICON,
        annotations=annotations or {},
    )
    lines = [
        f"Accepted {named}: {plural(len(sentences), 'sentence')}, {plural(rows, 'row')}.",
        counted + ("." if still_open == len(current) else f"; {still_open} open."),
        *finding_lines(current, places),
        *added_lines,
    ]
    return response | {
        "annotation": {"reader": reader, "para": para, "conllu": syntax.conllu_file(conllu)},
        "findings": current[:FINDING_LIMIT],
        "findings_total": len(current),
        "append": new,
        **added,
        "text": "\n".join(lines),
    }


def view_of(record: Json, text: str) -> oblig.Para:
    """Return what the obligations of a paragraph depend on, from its records."""
    forms = [word["form"] for word in record["words"]]
    sentences = [
        oblig.Sentence(
            span[0], span[1], len(sentence_keys(record, span)), is_question(record, span)
        )
        for span in sentences_of(record)
    ]
    return oblig.Para(
        record["para"],
        [key(form) for form in forms],
        [LEXICAL.search(form) is not None for form in forms],
        sentences,
        lambda start, stop: quote_of(record, text, start, stop),
        record.get("rows"),
        [key(row.lemma) for row in record["rows"]] if "rows" in record else None,
        quoted_spans(record),
        [
            (place, cite["key"])
            for cite in citations_of(record)
            if (place := sentence_of(record, cite, sentences_of(record))) is not None
        ],
    )


def obligations_of(
    records: Sequence[Json], texts: Sequence[str], lexicon: Json, paras: Sequence[str] | None = None
) -> tuple[list[Json], list[tuple[str, str]]]:
    """Return the obligations of a document, in text order, and their silent places.

    `records` are the records of the words of each paragraph of the document,
    with the syntax layer, and `texts` are their texts. The first use of a
    technical term is a fact about the document, so the model reads each
    paragraph. With `paras`, the result has the obligations and the silent
    places of these paragraphs only, in the order of `paras`.
    """
    triggers = trigger_lists(lexicon)
    technical = {
        word for word, register in registers_of(lexicon).items() if register == "technical"
    }
    parts: dict[str, tuple[list[Json], list[tuple[str, str]]]] = {}
    known: list[str] = []
    heard: set[str] = set()
    senses = senses_of(lexicon)
    for record, text in zip(records, texts, strict=True):
        view = view_of(record, text)
        terms, known = oblig.of_terms(view, technical, known, senses)
        definites = oblig.of_definites(view, heard)
        heard |= set(view.keys)
        parts[record["para"]] = oblig.raised(view, triggers, [*terms, *definites])
    chosen = [parts[para] for para in (list(parts) if paras is None else paras)]
    return (
        [item for found, _ in chosen for item in found],
        [item for _, silent in chosen for item in silent],
    )


def obligations_request(draft: Draft, lexicon: Json | None, **fields: Any) -> Json:  # noqa: ANN401
    """Return a request of `obligations` for the first version of a draft."""
    record, _ = layers(draft.source, draft.paras, draft.splits)
    request: Json = {"schema": SCHEMA, "source": draft.source, "blocks": record}
    if lexicon is not None:
        request["lexicon"] = lexicon
    return request | fields


def obligations(
    draft: Draft,
    lexicon: Json,
    *,
    annotations: Mapping[str, Mapping[str, str]] | None = None,
    paras: Sequence[str] | None = None,
    kinds: Sequence[str] | None = None,
) -> Json:
    """Return the response of `obligations` for the first version of a draft.

    `annotations` are the syntax annotations of the version. `paras` names
    the paragraphs of the response, and `kinds` names its kinds; without
    them the response has each paragraph and each kind.
    """
    _, bare = layers(draft.source, draft.paras, draft.splits)
    records, _ = parsed(bare, draft.paras, annotations or {})
    places = {
        record["para"]: (record, text) for record, text in zip(records, draft.paras, strict=True)
    }
    chosen = [places[para] for para in paras or list(places)]
    raised, quiet = obligations_of(
        records, draft.paras, lexicon, [record["para"] for record, _ in chosen]
    )
    found = [item for item in raised if kinds is None or item["kind"] in kinds]
    counts = oblig.silent_counts([item for item in quiet if kinds is None or item[0] in kinds])
    in_force = [
        {"para": record["para"], "reader": record["reader"]}
        for record, _ in chosen
        if "reader" in record
    ]
    lines = [
        oblig.count_line(found),
        *(oblig.line(item) for item in found),
        *([oblig.silent_line(counts)] if counts else []),
        *in_force_lines(in_force),
    ]
    return {
        "schema": SCHEMA,
        "obligations": found,
        "silent": counts,
        "in_force": in_force,
        "text": "\n".join(lines),
    }


def new_blind_id(names: Collection[str]) -> str:
    """Return the name of a new blind reader: `b` and the first number that makes a new name."""
    return next(
        name for name in (f"b{number}" for number in itertools.count(1)) if name not in names
    )


def packet_rows(annotation: str) -> list[str]:
    """Return the rows of a current annotation as the lines of a blind packet.

    The lines have what the checks read: the id, the form, the lemma, the tag,
    the features, the head, the relation and the alternatives. Each other
    column is `_`, a comment is no line, and one empty line is between two
    sentences.
    """
    sentences: list[list[str]] = [[]]
    for raw in annotation.split("\n"):
        content = raw.removesuffix("\r")
        if not content.strip(syntax.SPACE):
            sentences.append([])
        elif not content.startswith("#"):
            number, form, lemma, upos, _, feats, head, deprel, _, misc = content.split("\t")
            if "-" in number:
                ends = "-".join(str(int(end)) for end in number.split("-"))
                sentences[-1].append("\t".join([ends, form, *["_"] * 8]))
                continue
            alts = [
                f"Alt={int(item[4:].split(':')[0])}:{item.split(':', 1)[1]}"
                for item in misc.split("|")
                if item.startswith("Alt=")
            ]
            columns = [str(int(number)), form, lemma, upos, "_", feats, str(int(head)), deprel]
            sentences[-1].append("\t".join([*columns, "_", "|".join(alts) or "_"]))
    with_rows = [sentence for sentence in sentences if sentence]
    return [
        line
        for place, sentence in enumerate(with_rows)
        for line in ([""] if place else []) + sentence
    ]


def first_paras(records: Sequence[Json]) -> list[str]:
    """Return the paragraphs of the packet for a request that names no paragraph.

    These are the first block of the document, and each block after it while
    the blocks have 500 words or fewer together. A punctuation mark is no word
    of the text.
    """
    asked: list[str] = []
    total = 0
    for record in records:
        total += sum(1 for word in record["words"] if LEXICAL.search(word["form"]))
        if asked and total > PACKET_WORDS:
            break
        asked.append(record["para"])
    return asked


def packet_request(draft: Draft, lexicon: Json, **fields: Any) -> Json:  # noqa: ANN401
    """Return a request of `blind_packet` for the first version of a draft.

    The request has the level `words` if `fields` does not give another one.
    """
    record, _ = layers(draft.source, draft.paras, draft.splits)
    request: Json = {"schema": SCHEMA, "source": draft.source, "blocks": record, "lexicon": lexicon}
    return request | {"level": "words"} | fields


def packet_reader(
    level: str,
    annotations: Mapping[str, Mapping[str, str]],
    readers: Mapping[str, Json],
    reader: str | None,
    records: Sequence[Json],
) -> Json:
    """Return the record of the reader of a blind packet.

    A new reader gets a name that no reader of the version has: no reader with
    a reading, and no reader with an annotation of a paragraph with a word. It
    is a new context that saw only the packet. A reader of the version keeps
    its record, and it also saw what the packet shows.
    """
    if reader is not None:
        stored = readers[reader]
        saw = [item for item in SEEN if item in stored["saw"] or item in PACKET_SHOWS[level]]
        return stored | {"saw": saw}
    annotators = {
        name
        for name, given in annotations.items()
        if any(record["para"] in given for record in records if record["words"])
    }
    return {
        "id": new_blind_id(annotators | set(readers)),
        "role": "blind",
        "independence": "fresh",
        "saw": list(PACKET_SHOWS[level]),
    }


def packet_head(who: Json, level: str, parts: Mapping[str, Sequence[str]]) -> list[str]:
    """Return the first lines of a blind packet: the reader, the level and the paragraphs.

    `parts` has the ids of the paragraphs that the reader reads (`paras`), of
    the context (`before`), of the later paragraphs (`later`) and of the
    paragraphs of the next packet (`next`).
    """
    lines = [
        f"Blind packet for the reader {who['id']}, at the level {level}.",
        f"Paragraphs to read: {', '.join(parts['paras'])}.",
    ]
    if parts["before"]:
        context = ", ".join(parts["before"])
        lines.append(f"Paragraphs of the context, with their text only: {context}.")
    if parts["later"]:
        following = ", ".join(parts["next"])
        call = f'call blind_packet with the reader "{who["id"]}" and the paragraphs {following}'
        lines += [f"Later paragraphs: {', '.join(parts['later'])}.", f"The next packet: {call}."]
    record = f"The record of the reader, for the argument reader of reading_put: {compact(who)}"
    return [*lines, record]


def packet_block(
    record: Json, text: str, found: Sequence[Json] | None, rows: str | None, level: str
) -> list[list[str]]:
    """Return the parts of a blind packet for one block, each a list of lines.

    `found` are the obligations of a block that the reader reads; a block of
    the context has `None`, and the packet has its text only. `rows` is the
    text of the annotation in force for the block, if it has one.
    """
    kind = BLOCK_KINDS.get(record["sha"], "para")
    shown = without_comments(text, 0, len(text.encode()))
    if found is None:
        return [[f"## {record['para']} ({kind}), context"], [shown]]
    parts = [
        [f"## {record['para']} ({kind})"],
        [shown],
        ["Words:", *(f"{word['w']}\t{word['form']}" for word in record["words"])],
        [oblig.count_line(found), *(oblig.line(item) for item in found)],
    ]
    if level == "syntax":
        parts.append(
            ["Syntax: no annotation."] if rows is None else ["Syntax:", *packet_rows(rows)]
        )
    return parts


def blind_packet(  # noqa: PLR0913 - the fields of a request
    draft: Draft,
    lexicon: Json,
    *,
    level: str = "words",
    annotations: Mapping[str, Mapping[str, str]] | None = None,
    readers: Mapping[str, Json] | None = None,
    paras: Sequence[str] | None = None,
    reader: str | None = None,
) -> Json:
    """Return the response of `blind_packet` for the first version of a draft.

    `annotations` are the syntax annotations of the version, and `readers`
    are the records of its readers with a reading. With no `reader`, the
    packet is for a new reader: it starts at the start of the document, and
    the response has the record of an empty reading for the workspace. One
    more packet for a reader starts at the first paragraph that the reader
    reads. With no `paras`, the reader reads the first paragraphs of the
    document.
    """
    given = annotations or {}
    _, bare = layers(draft.source, draft.paras, draft.splits)
    records, _ = parsed(bare, draft.paras, given)
    texts = {record["para"]: text for record, text in zip(records, draft.paras, strict=True)}
    asked = set(first_paras(records) if paras is None else paras)
    places = [place for place, record in enumerate(records) if record["para"] in asked]
    shown = records[0 if reader is None else places[0] : places[-1] + 1]
    rest = records[places[-1] + 1 :]
    read = [record for record in shown if record["para"] in asked]
    ids: dict[str, list[str]] = {
        "paras": [record["para"] for record in read],
        "before": [record["para"] for record in shown if record["para"] not in asked],
        "later": [record["para"] for record in rest],
        "next": first_paras(rest),
    }
    who = packet_reader(level, given, readers or {}, reader, records)
    found, _ = obligations_of(records, draft.paras, lexicon)
    parts = [packet_head(who, level, ids), [READ_BLIND.strip(syntax.SPACE)], ["# Paragraphs"]]
    for record in shown:
        para = record["para"]
        own = [item for item in found if item["para"] == para] if para in asked else None
        rows = given.get(record.get("reader", ""), {}).get(para)
        parts += packet_block(record, texts[para], own, rows, level)
    response: Json = {
        "schema": SCHEMA,
        "reader": who,
        "level": level,
        **ids,
        "text": "\n\n".join("\n".join(part) for part in parts),
    }
    if reader is None:
        empty: Json = {"reader": who, "chains": [], "units": [], "answers": {}}
        response["reading"] = reading.stamped(empty, lambda _: None, SCHEMA)
    return response


def fault_findings(
    faults: Sequence[reading.Fault], places: Mapping[str, tuple[Json, str]], reader: str | None
) -> list[Json]:
    """Return the records of the findings about a reading by a reader, or about an intent sheet.

    `places` holds the record of the words and the text of each paragraph. A
    finding about an intent sheet rests on the layer of no reader.
    """
    items: list[Json] = []
    for fault in faults:
        place: Json = {}
        if fault.place:
            para, start, stop = fault.place
            quote = quote_of(*places[para], start, stop)
            place = {"para": para, "span": [start, stop], "quote": quote}
        own = [] if reader is None else [reader]
        readers = [*own, *(name for name in fault.readers if name != reader)]
        items.append(
            {
                "key": finding_key(fault.check, place, fault.evidence, readers),
                "check": fault.check,
                "severity": fault.severity,
                **place,
                "message": fault.message,
                "evidence": fault.evidence,
                "repairs": list(fault.repairs) or [fault.repair],
                "readers": readers,
                "flags": [],
                "blame": "open",
                "status": "open",
            }
        )
    return items


def intent_request(
    draft: Draft,
    lexicon: Json,
    sheet: Json,
    *,
    stored: Json | None = None,
    annotations: Mapping[str, Mapping[str, str]] | None = None,
) -> Json:
    """Return a request of `intent_put` for the first version of a draft.

    `sheet` has the parts of the sheet, and `stored` is the record of the stored sheet.
    """
    record, _ = layers(draft.source, draft.paras, draft.splits)
    request: Json = {"schema": SCHEMA, "source": draft.source, "blocks": record, **sheet}
    request["lexicon"] = lexicon
    if stored is not None:
        request["intent"] = stored
    return request if annotations is None else request | {"syntax": annotations}


def intent_put(
    draft: Draft,
    lexicon: Json,
    sheet: Json,
    *,
    stored: Json | None = None,
    annotations: Mapping[str, Mapping[str, str]] | None = None,
) -> Json:
    """Return the response of `intent_put` for the first version of a draft.

    The sheet of the request is the whole sheet. A sheet with an error of its
    form is rejected: the findings have no id. For an accepted sheet the
    response has the record for the workspace and the numbers of its parts.
    """
    _, bare = layers(draft.source, draft.paras, draft.splits)
    records, _ = parsed(bare, draft.paras, annotations or {})
    places = {
        record["para"]: (record, text) for record, text in zip(records, draft.paras, strict=True)
    }
    shape = reading.Text(
        [record["para"] for record in records],
        {record["para"]: len(record["words"]) for record in records},
    )
    obligations, _ = obligations_of(records, draft.paras, lexicon)
    refs = {item["id"] for item in obligations if item["kind"] == "REF"}
    parts = intent.normal(sheet)
    faults = intent.form_faults(shape, refs, parts)
    if faults:
        items = fault_findings(faults, places, None)
        lines = [
            (
                f"Rejected the intent sheet: {plural(len(items), 'error')}. Correct the sheet "
                "and send it again."
            ),
            *(finding_text(item, places) for item in items[:FINDING_LIMIT]),
        ]
        if len(items) > FINDING_LIMIT:
            lines.append(f"... and {plural(len(items) - FINDING_LIMIT, 'more error')}.")
        return {
            "schema": SCHEMA,
            "accepted": False,
            "findings": items[:FINDING_LIMIT],
            "findings_total": len(items),
            "text": "\n".join(lines),
        }
    record = intent.stamped(
        parts, lambda para: str(places[para][0]["sha"]) if para in places else None, SCHEMA
    )
    changed = record != stored
    return {
        "schema": SCHEMA,
        "accepted": True,
        "changed": changed,
        "counts": intent.counts(parts),
        "intent": record,
        "text": (
            f"Accepted the intent sheet{'' if changed else ', with no change'}: "
            f"{intent.size_text(parts)}."
        ),
    }


def diff_request(
    draft: Draft, lexicon: Json, readings: Json, a: str, b: str, **fields: object
) -> Json:
    """Return a request of `diff` for the first version of a draft, with the fields `fields`."""
    record, _ = layers(draft.source, draft.paras, draft.splits)
    request: Json = {"schema": SCHEMA, "source": draft.source, "blocks": record}
    return request | {"lexicon": lexicon, "readings": readings, "a": a, "b": b} | fields


def diff(  # noqa: PLR0913 - the fields of a request
    draft: Draft,
    lexicon: Json,
    readings: Mapping[str, Json],
    sides: tuple[str, str],
    *,
    sheet: Json | None = None,
    kinds: Sequence[str] | None = None,
    log: Sequence[Json] = (),
) -> Json:
    """Return the response of `diff` for the first version of a draft.

    `readings` are the records of the readings of the version, `sides` names
    the two sides, and `sheet` is the record of the intent sheet. The response
    has the agreement for each kind, and the findings with their ids from the
    log: the items in which the two sides differ, and the answers of the two
    readers with a live alternative. Two readers are compared in the order of
    their names.
    """
    _, records = layers(draft.source, draft.paras, draft.splits)
    places = {
        record["para"]: (record, text) for record, text in zip(records, draft.paras, strict=True)
    }
    shape = reading.Text(
        [record["para"] for record in records],
        {record["para"]: len(record["words"]) for record in records},
    )
    stamps = {record["para"]: str(record["sha"]) for record in records}
    obligations, _ = obligations_of(records, draft.paras, lexicon)

    def place_text(place: reading.Place) -> str:
        para, start, stop = place
        return f'{para} [{start}, {stop}) "{short_quote(*places[para], start, stop)}"'

    current = {name: reading.current(record, stamps.get)[0] for name, record in readings.items()}
    names = sorted(name for name in set(sides) if name != compare.SHEET)
    if compare.SHEET in sides:
        author = intent.current(cast("Json", sheet), stamps.get)[0]
        whole = compare.compare_sheet(shape, place_text, obligations, author, current[names[0]])
    else:
        whole = compare.compare_readings(
            shape, place_text, obligations, current[names[0]], current[names[-1]]
        )
    chosen = [kind for kind in compare.KINDS if kinds is None or kind in kinds]
    items = [item for item in whole["items"] if item["kind"] in chosen]
    comparison: Json = whole | {"items": items}
    live = [
        fault
        for name in names
        for fault in compare.live_faults(place_text, obligations, current[name])
        if fault.check.removeprefix("DIFF-") in chosen
    ]
    mine = fault_findings([*compare.faults(comparison), *live], places, None)
    # Each finding of the comparison is a finding of the version, and it has its flags there.
    read = reading_layer(records, draft.paras, lexicon, readings)
    compared, _ = comparison_layer(records, draft.paras, lexicon, readings, sheet)
    known = flagged(read, [*(item for layer in read for item in layer["findings"]), *compared])
    flags = {item["key"]: item["flags"] for item in known}
    every = [item | {"flags": flags.get(item["key"], item["flags"])} for item in mine]
    found, new = recorded(in_text_order(every, records), list(log))
    rates = [rate for rate in compare.rates(items) if rate["kind"] in chosen]
    first, second = comparison["first"], comparison["second"]
    lines = [
        f"Comparison of {compare.sides_text(comparison)}.",
        f"Agreement: {compare.agreement_text(items, chosen)}.",
    ]
    alone: tuple[int, int] = (comparison["first_only"], comparison["second_only"])
    if sum(alone) and "UNIT" in chosen:
        lines.append(
            f"Claims of the sheet with a place and no aligned unit: {alone[0]}."
            if first == compare.SHEET
            else f"Units with no aligned unit: {alone[0]} of {first}, {alone[1]} of {second}."
        )
    undecided = sum(1 for item in found if item["status"] == "open")
    lines.append(
        f"Contested: {plural(len(found), 'finding')}"
        + ("." if undecided == len(found) else f"; {undecided} open.")
    )
    return {
        "schema": SCHEMA,
        "a": first,
        "b": second,
        "rates": rates,
        "unaligned": {"a": alone[0], "b": alone[1]},
        "findings": found[:FINDING_LIMIT],
        "findings_total": len(found),
        "append": new,
        "text": "\n".join(lines + finding_lines(found, places)),
    }


def scope_line(scope: Sequence[str], with_words: int) -> str:
    """Return the line of a text that says which paragraphs a reading reads.

    `scope` has these paragraphs in the order of the text, and `with_words`
    is the number of the paragraphs of the document that have a word.
    """
    if not scope:
        return "The reading has no unit and no answer."
    if len(scope) == with_words:
        return "The reading has units or answers for each paragraph."
    return (
        f"The reading has units or answers for {len(scope)} of "
        f"{plural(with_words, 'paragraph')}: {', '.join(scope)}."
    )


def asked_of(
    records: Sequence[Json], texts: Sequence[str], lexicon: Json
) -> tuple[list[Json], dict[str, str]]:
    """Return the obligations of a version, and the readers of the obligations by syntax.

    The second result has, for the id of each obligation that only a syntax
    annotation raises, the reader of the annotation of its paragraph. A
    finding that reads such an obligation rests on this reader too.
    """
    obligations, _ = obligations_of(records, texts, lexicon)
    before = {item["id"] for item in obligations_of(without_layer(records), texts, lexicon)[0]}
    annotators = {record["para"]: record["reader"] for record in records if "reader" in record}
    by_syntax = {
        item["id"]: annotators[item["para"]] for item in obligations if item["id"] not in before
    }
    return obligations, by_syntax


def commitments_of(
    shape: reading.Text, obligations: Sequence[Json], source: Json, proofs: Mapping[str, Json]
) -> valid.Commitments:
    """Return what tier T4 knows of the commitments of the author of a reading.

    The commitments are those of the state of a reader at the end of the
    text, outside each supposition, in the order of the text and each one
    time.
    """
    states = rstate.trace(shape, obligations, source)
    last = states[-1][1] if states else rstate.empty()
    claims: list[tuple[str, bool]] = reading.unique(
        [(item["prop"], item["polarity"]) for item in rstate.author_commits(last)]
    )
    return valid.commitments_of(proofs, source, claims)


def is_formal(source: Json) -> bool:
    """Say whether a reading has forms: a symbol, a form or a bridge premise."""
    forms = reading.forms_of(source)
    signature: Json = forms["sig"]
    return bool(
        signature.get("preds")
        or signature.get("consts")
        or signature.get("modals")
        or forms["props"]
        or forms.get("bridges")
    )


def awaited_count(layer: Json) -> int:
    """Return the number of the proof files that the answers of tier T4 for a reading wait for."""
    return len(valid.proof_files(layer["results"], layer["commitments"], layer["drifts"]))


def blocked_text(layers: Sequence[Json]) -> str:
    """Return the blocked paragraphs of some readers as text, with their open obligations."""
    return "; ".join(
        f"{item['reader']['id']} for "
        + ", ".join(
            f"{para['para']} ({plural(para['open'], 'open obligation')})"
            for para in item["blocked"]
        )
        for item in layers
        if item["blocked"]
    )


def validity_lines(layers: Sequence[Json]) -> list[str]:
    """Return the lines of a report about tier T4.

    They name the readers of the readings with forms, say what the tier knows
    of each of these readings, name the paragraphs that an open obligation
    blocks, and say what to do if an answer waits for the run of a proof file.
    """
    formal = [layer for layer in layers if layer["formal"]]
    if not formal:
        return ["Tier T4: not run. No well-formed reading has forms."]
    lines = [f"Tier T4: the readings of {', '.join(layer['reader']['id'] for layer in formal)}."]
    for layer in formal:
        known = valid.verdict_lines(layer["results"], layer["commitments"], layer["drifts"])
        lines.append(f"Tier T4, the reading of {layer['reader']['id']}. {' '.join(known)}")
    if any(layer["blocked"] for layer in formal):
        lines.append(
            f"Paragraphs that tier T4 does not read: {blocked_text(formal)}. An obligation with "
            "no answer blocks the tier for its paragraph."
        )
    if any(awaited_count(layer) for layer in formal):
        lines.append(
            "Tier T4 waits for the run of a proof file. Call check with the tier T4 for the "
            "reader: the server then runs Lean."
        )
    return lines


OPEN_CLASSES = ("ADJ", "ADV", "INTJ", "NOUN", "PROPN", "VERB")
"""The open classes of Universal Dependencies: the parts of speech of the content words."""


def words_of(records: Sequence[Json]) -> valid.Words:
    """Return what tier T4 reads of the words of a version: the lemma of each word.

    In a paragraph with a syntax annotation in force, the lemma is the lemma
    of the row, and only a word of an open class has one. In each other
    paragraph, the lemma is the key of the form. A punctuation mark has none.
    """
    lemmas: dict[str, list[str | None]] = {}
    for record in records:
        rows: Sequence[syntax.Word] | None = record.get("rows")
        lemmas[record["para"]] = [
            None
            if not LEXICAL.search(word["form"]) or (rows and rows[number].upos not in OPEN_CLASSES)
            else key(rows[number].lemma if rows else word["form"])
            for number, word in enumerate(record["words"])
        ]
    readers = {record["para"]: record["reader"] for record in records if "reader" in record}
    return valid.Words(lemmas, readers)


def validity_layer(
    records: Sequence[Json],
    texts: Sequence[str],
    lexicon: Json,
    stored: Mapping[str, Json],
    proofs: Mapping[str, Json],
) -> list[Json]:
    """Return what tier T4 knows of each well-formed reading of a version.

    `proofs` has the record of the run of each proof file that the server
    has, for the id of the file. The result has an item for each reader with
    a well-formed reading, in the order of the names: the record of the
    reader, what the tier knows of each step that the text presents as
    necessary, and the findings of the checks outside the paragraphs that an
    open obligation blocks. Each finding has the flag for the independence of
    its readers.
    """
    places = {record["para"]: (record, text) for record, text in zip(records, texts, strict=True)}
    shape = reading.Text(
        [record["para"] for record in records],
        {record["para"]: len(record["words"]) for record in records},
    )
    obligations, by_syntax = asked_of(records, texts, lexicon)
    found: list[Json] = []
    sound = sound_readings(records, stored)
    for source in sound:
        blocked = rstate.blocked(shape, obligations, source)
        closed = {item["para"] for item in blocked}
        results = valid.results_of(proofs, words_of(records), source)
        others = [
            (
                other["reader"]["id"],
                sorted(other["units"], key=lambda unit: rstate.text_order(shape, unit)),
            )
            for other in sound
            if other["reader"]["id"] != source["reader"]["id"]
        ]
        drifts = valid.drifts_of(proofs, source, others)
        renderings = valid.renderings_of(
            source, sorted(source["units"], key=lambda unit: rstate.text_order(shape, unit))
        )
        reviews = valid.reviews_of(
            source,
            renderings,
            [other for other in sound if other["reader"]["id"] != source["reader"]["id"]],
        )
        of_steps = [
            fault
            for result in results
            for fault in valid.faults_of(shape, obligations, by_syntax, source, result)
        ]
        of_circles = valid.circle_faults(shape, obligations, by_syntax, source, results)
        faults = [
            fault
            for fault in [
                *of_steps,
                *of_circles,
                *valid.drift_faults(source, drifts),
                *valid.roundtrip_faults(shape, source, reviews),
            ]
            if fault.place is None or fault.place[0] not in closed
        ]
        name = source["reader"]["id"]
        findings = fault_findings(faults, places, name)
        found.append(
            {
                "reader": source["reader"],
                "results": results,
                "commitments": commitments_of(shape, obligations, source, proofs),
                "drifts": drifts,
                "renderings": renderings,
                "reviews": reviews,
                "formal": is_formal(source),
                "blocked": blocked,
                "findings": findings,
            }
        )
    marked = flagged(found, [item for layer in found for item in layer["findings"]])
    return [
        layer
        | {"findings": [item for item in marked if item["readers"][0] == layer["reader"]["id"]]}
        for layer in found
    ]


def coherence_layer(  # noqa: PLR0913 - the layers of a version
    records: Sequence[Json],
    texts: Sequence[str],
    lexicon: Json,
    stored: Mapping[str, Json],
    profile: Json,
    *,
    proofs: Mapping[str, Json],
) -> list[Json]:
    """Return what tier T3 knows of each well-formed reading of a version, for a profile.

    `records` are the records of the words with the syntax layer, `texts` are
    the texts of the paragraphs, and `stored` has the record of the reading of
    each reader. The result has an item for each reader with a well-formed
    reading, in the order of the names: the record of the reader, the
    paragraphs that an open obligation blocks, the findings of the checks
    outside these paragraphs, the labels of the steps of the map, and the
    steps that the logic refutes. Each finding has the flag for the
    independence of its readers.

    The labelling reads the verdicts of the logic for the steps of a reading:
    those of tier T4 with the runs of proof files `proofs`.
    """
    places = {record["para"]: (record, text) for record, text in zip(records, texts, strict=True)}
    shape = reading.Text(
        [record["para"] for record in records],
        {record["para"]: len(record["words"]) for record in records},
    )
    obligations, by_syntax = asked_of(records, texts, lexicon)
    annotators = {record["para"]: record["reader"] for record in records if "reader" in record}
    views = {record["para"]: view_of(record, text) for record, text in places.values()}
    technical = {
        word for word, register in registers_of(lexicon).items() if register == "technical"
    }

    def place_text(place: reading.Place) -> str:
        para, start, stop = place
        return f'{para} [{start}, {stop}) "{short_quote(*places[para], start, stop)}"'

    found: list[Json] = []
    for source in sound_readings(records, stored):
        units = {unit["id"]: unit for unit in source["units"]}
        steps = [(units[name], state) for name, state in rstate.trace(shape, obligations, source)]
        verdicts = {
            result.step["id"]: valid.verdict_of(result)
            for result in valid.results_of(proofs, words_of(records), source)
            if valid.verdict_of(result) != "unknown"
        }
        walk = rstate.Walk(
            shape,
            views,
            obligations,
            by_syntax,
            annotators,
            technical,
            source,
            profile,
            place_text,
            steps,
            verdicts,
            valid.clash_of(commitments_of(shape, obligations, source, proofs)),
        )
        blocked = rstate.blocked(shape, obligations, source)
        closed = {item["para"] for item in blocked}
        faults = [
            fault
            for fault in rstate.walk_faults(walk)
            if fault.place is None or fault.place[0] not in closed
        ]
        name = source["reader"]["id"]
        findings = fault_findings(faults, places, name)
        first = rstate.labels_of(source, verdicts, questions=False)
        second = rstate.labels_of(source, verdicts, questions=True)
        refuted = [step for step in first if verdicts.get(step) == "invalid"]
        labelled = [
            {"id": step, "label": label, "with_questions": second[step]}
            for step, label in first.items()
        ]
        found.append(
            {
                "reader": source["reader"],
                "blocked": blocked,
                "findings": findings,
                "steps": labelled,
                "refuted": refuted,
            }
        )
    marked = flagged(found, [item for layer in found for item in layer["findings"]])
    return [
        layer
        | {"findings": [item for item in marked if item["readers"][0] == layer["reader"]["id"]]}
        for layer in found
    ]


def check(  # noqa: PLR0913 - the fields of a request
    draft: Draft,
    lexicon: Json,
    stored: Mapping[str, Json],
    reader: str,
    profile: Json,
    *,
    annotations: Mapping[str, Mapping[str, str]] | None = None,
    log: Sequence[Json] = (),
    tiers: Sequence[str] = ("T3",),
    proofs: Mapping[str, Json] | None = None,
    steps: Sequence[str] | None = None,
) -> Json:
    """Return the response of `check` for the first version of a draft.

    `stored` has the record of the reading of each reader of the version,
    `reader` names the reader whose reading the tiers read, and `profile` is
    the document of the profile. The response has the findings of the checks
    of the tiers `tiers` in the order of the text, with their ids from the
    log, and the paragraphs that an open obligation blocks. With the tier T4,
    it has the verdict of each step that the text presents as necessary, and
    the proof files that the verdicts wait for: `proofs` has the runs of proof
    files that the server has. With `steps`, the response asks only for the
    proof files of the steps with these ids.
    """
    _, bare = layers(draft.source, draft.paras, draft.splits)
    records, _ = parsed(bare, draft.paras, annotations or {})
    places = {
        record["para"]: (record, text) for record, text in zip(records, draft.paras, strict=True)
    }
    stamps = {record["para"]: str(record["sha"]) for record in records}
    (own,) = [
        layer
        for layer in coherence_layer(
            records, draft.paras, lexicon, stored, profile, proofs=proofs or {}
        )
        if layer["reader"]["id"] == reader
    ]
    logic_layer: Json | None = None
    if "T4" in tiers:
        (logic_layer,) = [
            layer
            for layer in validity_layer(records, draft.paras, lexicon, stored, proofs or {})
            if layer["reader"]["id"] == reader
        ]
    results: list[valid.StepResult] = logic_layer["results"] if logic_layer else []
    verdicts = {result.step["id"]: valid.fields_of(result) for result in results}
    checks: list[str] = [
        *(rstate.CHECKS if "T3" in tiers else ()),
        *(valid.CHECKS if logic_layer else ()),
    ]
    coherent: list[Json] = own["findings"] if "T3" in tiers else []
    logical: list[Json] = logic_layer["findings"] if logic_layer else []
    everything = [*coherent, *logical]
    found, new = recorded(in_text_order(everything, records), list(log))
    current, _ = reading.current(stored[reader], stamps.get)
    scope = [record["para"] for record in records if record["para"] in reading.scope_of(current)]
    undecided = sum(1 for item in found if item["status"] == "open")
    closed = ", ".join(
        f"{item['para']} ({plural(item['open'], 'open obligation')})" for item in own["blocked"]
    )
    named = f"tier {tiers[0]}" if len(tiers) == 1 else f"the tiers {' and '.join(tiers)}"
    wanted = wanted_files(logic_layer, steps) if logic_layer else []
    lines = [
        f"Checks of {named} on the reading of {reader}, for the profile {profile['name']}.",
        scope_line(scope, sum(1 for record in records if record["words"])),
        *(
            [f"Not checked: {closed}. Give each answer with reading_put, and call check again."]
            if closed
            else []
        ),
        *steps_line(own["steps"], own["refuted"]),
        *(
            valid.verdict_lines(results, logic_layer["commitments"], logic_layer["drifts"])
            if logic_layer
            else []
        ),
        *(wanted_line(steps, len(wanted)) if logic_layer else []),
        *(
            rendering_lines(logic_layer["renderings"], logic_layer["reviews"], places)
            if logic_layer
            else []
        ),
        f"Checks: {', '.join(checks)}.",
        f"Found: {plural(len(found), 'finding')}"
        + ("." if undecided == len(found) else f"; {undecided} open."),
    ]
    prove: Json = (
        {
            "renderings": [
                {
                    "prop": prop,
                    "say": say,
                    "reviews": [
                        {"reader": reviewer, "answer": review["answer"]}
                        for reviewer, about, review, current in logic_layer["reviews"]
                        if current and about == prop
                    ],
                    "units": [
                        {
                            "id": unit["id"],
                            "para": unit["para"],
                            "span": list(unit["span"]),
                            "quote": quote_of(*places[unit["para"]], *unit["span"]),
                        }
                        for unit in units
                    ],
                }
                for prop, say, units in logic_layer["renderings"]
            ],
            "stale_reviews": [
                {"reader": reviewer, "prop": prop}
                for reviewer, prop, _, current in logic_layer["reviews"]
                if not current
            ],
            "commitments": valid.commitments_fields(logic_layer["commitments"]),
            "restated": valid.restated_fields(logic_layer["drifts"]),
            "prove": [{"id": logic.proof_id(source), "source": source} for source in wanted],
        }
        if logic_layer
        else {}
    )
    return {
        "schema": SCHEMA,
        "reader": reader,
        "profile": profile["name"],
        "tiers": list(tiers),
        "checks": checks,
        "scope": scope,
        "blocked": own["blocked"],
        "steps": [step | verdicts.get(step["id"], {}) for step in own["steps"]],
        **prove,
        "findings": found[:FINDING_LIMIT],
        "findings_total": len(found),
        "append": new,
        "text": "\n".join(lines + finding_lines(found, places) + repair_lines(found)),
    }


def wanted_files(layer: Json, steps: Sequence[str] | None) -> list[str]:
    """Return the texts of the proof files that a response of `check` asks for.

    With no steps, these are the files that an answer of tier T4 waits for.
    With steps, they are the files of the steps with these ids only.
    """
    if steps is None:
        return valid.proof_files(layer["results"], layer["commitments"], layer["drifts"])
    chosen = [result for result in layer["results"] if result.step["id"] in steps]
    return valid.proof_files(chosen, None, ())


def wanted_line(steps: Sequence[str] | None, count: int) -> list[str]:
    """Return the line of a response of `check` about the proof files of the steps of a request.

    A request with no field `steps` has no such line.
    """
    if steps is None:
        return []
    names = reading.unique(list(steps))
    named = (
        "no step"
        if not names
        else f"the step {names[0]}"
        if len(names) == 1
        else f"the steps {rstate.and_list(names)}"
    )
    return [f"Proof files of {named} with no run: {count}. The response asks for these files only."]


def rendering_lines(
    renderings: Sequence[tuple[str, str, Sequence[Json]]],
    reviews: Sequence[valid.Reviewed],
    places: Mapping[str, tuple[Json, str]],
) -> list[str]:
    """Return the lines of a response of `check` about the forms of a reading in words.

    The first line has the number of the forms. Each other line has a
    proposition, its units with their words, its form in controlled English,
    and the answers of the current reviews. A last line names the reviews
    that are for another form. A reading with no form has no such line.
    """
    if not renderings:
        return []
    lines = [f"Forms in words: {len(renderings)}."]
    for prop, say, units in renderings:
        where = "; ".join(
            f"{unit['para']} [{unit['span'][0]}, {unit['span'][1]}) "
            f'"{short_quote(*places[unit["para"]], *unit["span"])}"'
            for unit in units
        )
        answers = [
            f"{reviewer} {review['answer']}"
            for reviewer, about, review, current in reviews
            if current and about == prop
        ]
        said = f" Reviews: {', '.join(answers)}." if answers else ""
        lines.append(f"- {prop}, {where or 'in no unit'}: {say}.{said}")
    stale = [f"{reviewer} of {prop}" for reviewer, prop, _, current in reviews if not current]
    if stale:
        lines.append(
            f"Reviews of another form: {', '.join(stale)}. A review is for the words that its "
            "reader read: review the new form."
        )
    return lines


def steps_line(steps: Sequence[Json], refuted: Sequence[str]) -> list[str]:
    """Return the line of a response of `check` about the labels of the steps of a map.

    The line names each step that is not `in`: under the attacks of the map,
    and with the critical questions that the reader raises. It names the steps
    `refuted` that the logic refutes: such a step is `out` from the start. A
    map with no step has no such line.
    """

    def named(field: str) -> str:
        others = [f"{step['id']} {step[field]}" for step in steps if step[field] != "in"]
        if not others:
            return "each step is in"
        return ", ".join(others) + ("" if len(others) == len(steps) else "; each other step is in")

    if not steps:
        return []
    same = all(step["label"] == step["with_questions"] for step in steps)
    second = "the same labels" if same else named("with_questions")
    line = (
        f"Steps: {len(steps)}. Under the attacks of the map: {named('label')}. With the critical "
        f"questions that the reader raises: {second}."
    )
    if refuted:
        line += f" A step that is not valid is out: {rstate.and_list(refuted)}."
    return [line]


def repair_lines(found: Sequence[Json]) -> list[str]:
    """Return the lines of the repairs of the checks of tier T3 with a listed finding.

    The lines are after the lines of the findings of a response of `check`:
    one line for each check, in the order of the checks, with the repairs of
    its table.
    """
    listed = {item["check"] for item in found[:FINDING_LIMIT]}
    repairs = rstate.REPAIRS | valid.REPAIRS
    lines = [f"- {name}: {' '.join(repairs[name])}" for name in repairs if name in listed]
    return ["Repairs:", *lines] if lines else []


def readers_request(draft: Draft, lexicon: Json, readings: Json, **fields: object) -> Json:
    """Return a request of a subcommand that reads the reading of one reader.

    The request is for the first version of a draft. The subcommands are
    `reader_state`, `check` and `certify`.
    """
    record, _ = layers(draft.source, draft.paras, draft.splits)
    request: Json = {"schema": SCHEMA, "source": draft.source, "blocks": record}
    return request | {"lexicon": lexicon, "readings": readings} | fields


LITERALS = (
    "source",
    "parts",
    "lexicon",
    "settings",
    "annotations",
    "parses",
    "paras",
    "obligations",
    "reading",
)
"""The names of the literals of a certificate file, in the order of the file."""

TIES = (
    "isSource",
    "areBlocks",
    "areWords",
    "isLexicon",
    "areSettings",
    "areAnnotations",
    "isReading",
)
"""The tests of the `#guard` lines of a certificate file, in the order of the file: each one
ties a literal to its file of the workspace."""


def certificate_theorems(  # noqa: PLR0913, PLR0917 - the layers of a version
    draft: Draft,
    lexicon: Json,
    stored: Json,
    annotations: Mapping[str, Mapping[str, str]],
    proofs: Mapping[str, Json],
    profiles: Sequence[Json],
) -> tuple[list[Json], list[str]]:
    """Return the theorems of a certificate file, and the reasons for a step with none.

    A theorem has its name and its result. `proofs` has the runs of proof
    files that the server has.

    `stored` is the record of the reading that the certificate is for. The
    theorems are about the layers that the checks read: the blocks and the
    words, the syntax annotations in force, the obligations, and what the
    reading does with them. Then they are about the style rules, and about
    the steps that the text presents as necessary.
    """
    _, bare = layers(draft.source, draft.paras, draft.splits)
    records, _ = parsed(bare, draft.paras, annotations)
    obligations, _ = asked_of(records, draft.paras, lexicon)
    stamps = {record["para"]: str(record["sha"]) for record in records}
    current, _ = reading.current(stored, stamps.get)
    read = reading.scope_of(current)
    scope = [record["para"] for record in records if record["para"] in read]
    left = [
        item["id"]
        for item in obligations
        if item["para"] in scope and reading.state_of(current, item) == "open"
    ]
    in_force = sum(1 for record in records if "reader" in record)
    correct = "is a correct annotation" if in_force == 1 else "are correct annotations"
    states = {
        "cover_ok": "The blocks, the tokens and the words fit the source.",
        "syntax_wf": (
            f"The {plural(in_force, 'syntax annotation')} in force {correct} of the words."
            if in_force
            else "No paragraph has a syntax annotation in force."
        ),
        "doc_is": (
            f"The document has {plural(len(records), 'block')} of text with "
            f"{plural(word_count(records), 'word')}."
        ),
        "obligations_are": f"The document raises {plural(len(obligations), 'obligation')}.",
        "reading_wf": "The reading has no fault of its form.",
        "reading_scope": (
            f"The reading reads {plural(len(scope), 'paragraph')}: {', '.join(scope)}."
            if scope
            else "The reading reads no paragraph."
        ),
        "open_obligations": (
            f"The reading leaves {plural(len(left), 'obligation')} open: {', '.join(left)}."
            if left
            else "The reading leaves no obligation open."
        ),
    }
    states |= style_theorems(draft, lexicon, records, current)
    results = valid.results_of(proofs, words_of(records), current)
    of_steps, omitted = step_theorems(results)
    states |= of_steps
    shape = reading.Text(
        [record["para"] for record in records],
        {record["para"]: len(record["words"]) for record in records},
    )
    states |= argument_theorems(
        current, results, commitments_of(shape, obligations, current, proofs)
    )
    for profile in profiles:
        (layer,) = coherence_layer(
            records, draft.paras, lexicon, {"reader": stored}, profile, proofs=proofs
        )
        checks = sorted(finding["check"] for finding in layer["findings"])
        found = (
            f"{plural(len(checks), 'finding')}: "
            + ", ".join(f"{check} {checks.count(check)}" for check in dict.fromkeys(checks))
            if checks
            else "no finding"
        )
        states[f"trace_{profile['name']}"] = (
            f"For the profile {profile['name']}, the checks of the coherence of the text have "
            f"{found}."
        )
    return [{"name": name, "states": text} for name, text in states.items()], omitted


def argument_theorems(
    current: Json, results: Sequence[valid.StepResult], known: valid.Commitments
) -> dict[str, str]:
    """Return the theorems of a certificate file about the argument, each with its result.

    `results` are what tier T4 knows of the steps of the reading `current`,
    and `known` is what it knows of the commitments of the author. If the
    logic refutes the commitments, two theorems say so. Two theorems have the
    labels of the steps of the map.
    """
    states: dict[str, str] = {}
    if valid.clash_of(known):
        states["commitments_forms"] = (
            f"The commitments of the author have {plural(len(known.forms), 'form')}."
        )
        if known.frames:
            each = [f"{frame} for the modality {name}" for name, frame in known.frames]
            states["commitments_frames"] = (
                f"The commitments of the author have the frame condition"
                f"{'' if len(each) == 1 else 's'} {rstate.and_list(each)}."
            )
        states["commitments_clash"] = (
            "The commitments of the author are inconsistent." + assumed_text(known.frames)
        )
    verdicts = {
        result.step["id"]: valid.verdict_of(result)
        for result in results
        if valid.verdict_of(result) != "unknown"
    }
    for name, start, questions in (
        ("labels", "Under the attacks of the map", False),
        ("labels_questions", "With the critical questions that the reader raises", True),
    ):
        labels = rstate.labels_of(current, verdicts, questions=questions)
        others = [f"{step} {label}" for step, label in labels.items() if label != "in"]
        rest = "" if len(others) == len(labels) else "; each other step is in"
        named = ", ".join(others) + rest if others else "each step is in"
        states[name] = f"{start}: {named}." if labels else "The map has no step."
    return states


WHY_UNKNOWN = {
    "modal": (
        "it has a modal operator with a term, an equality or a quantifier, and this build has "
        "no check for such a step"
    ),
    "pending": "its proof file has no run. Call check with the tier T4, and call certify again",
    "unproved": "the checks found no proof and no countermodel",
}
"""Why the checks have no verdict, as the end of a sentence."""


Frames = Sequence[tuple[str, str]]
"""The assumptions of the verdict of a modal step: the name and the frame condition of each
modality of its forms."""


def assumed_text(frames: Frames) -> str:
    """Return the assumptions of the verdict of a modal step as a sentence, after a space."""
    each = [f"{frame} for the modality {name}" for name, frame in frames]
    if not each:
        return ""
    if len(each) == 1:
        return f" The verdict assumes the frame condition {each[0]}."
    return f" The verdict assumes these frame conditions: {rstate.and_list(each)}."


def verdict_theorem(
    stem: str, what: str, result: logic.Result, frames: Frames = ()
) -> tuple[str, str] | str:
    """Return the theorem of a verdict, or the reason why the verdict has no theorem.

    A theorem is its name and its result. `stem` starts the name, and `what`
    names the step in a sentence. `frames` has the assumptions of the verdict
    of a modal step: the result of its theorem has them.
    """
    verdict = result.verdict
    if verdict[0] == "unknown":
        return f"{what} has no theorem: {WHY_UNKNOWN[verdict[1][0]]}."
    if verdict[0] == "invalid":
        size = verdict[1]["n"] + 1
        model = (
            f"world of a Kripke model with {plural(size, 'world')}"
            if frames
            else f"model with {plural(size, 'thing')}"
        )
        states = (
            f"{what} is not valid: its premises are true and its conclusion is false in a {model}."
        )
        return f"{stem}_invalid", states + assumed_text(frames)
    how = {
        "table": ": its truth table has no row with true premises and a false conclusion",
        "script": ": Lean checks a proof of the tactic set",
        "trivial": " for a trivial reason: its premises are inconsistent",
    }[valid.certificate_name(verdict) or ""]
    return f"{stem}_valid", f"{what} is valid{how}." + assumed_text(frames)


def step_theorems(results: Sequence[valid.StepResult]) -> tuple[dict[str, str], list[str]]:
    """Return the theorems of a certificate file about the steps, and the reasons for none.

    A step with a form of each proposition has a theorem for its forms and a
    theorem for its verdict, and so has each live alternative of these forms.
    A modal step with a theorem for its verdict has a theorem for its frame
    conditions too. A verdict that the checks do not have has no theorem: the
    second result says why.
    """
    states: dict[str, str] = {}
    omitted: list[str] = []
    for found in results:
        name = found.step["id"]
        if found.result is None or found.conclusion is None:
            has = "has" if len(found.missing) == 1 else "have"
            omitted.append(
                f"The step {name} has no theorem: {', '.join(found.missing)} {has} no form."
            )
            continue
        states[f"step_{name}_forms"] = (
            f"The step {name} has the forms of {plural(len(found.premises), 'premise')} and of "
            "its conclusion."
        )
        cases: list[tuple[str, str, logic.Result, str | None, Frames]] = [
            (f"step_{name}", f"The step {name}", found.result, None, found.frames)
        ]
        cases += [
            (
                f"alt_{name}_{number}",
                f"With the alternative {alt.number} of the form of {alt.prop}, the step {name}",
                alt.result,
                "has the forms of the alternative.",
                valid.frames_of(found.signature, alt.premises, alt.conclusion),
            )
            for number, alt in enumerate(found.alternatives, start=1)
        ]
        for stem, what, result, tie, frames in cases:
            stated = verdict_theorem(stem, what, result, frames)
            if isinstance(stated, str):
                omitted.append(stated)
                continue
            if tie:
                states[f"{stem}_forms"] = f"{what} {tie}"
            if frames:
                each = [f"{frame} for the modality {modality}" for modality, frame in frames]
                states[f"{stem}_frames"] = (
                    f"{what} has the frame condition{'' if len(each) == 1 else 's'} "
                    f"{rstate.and_list(each)}."
                )
            states[stated[0]] = stated[1]
    return states, omitted


def style_theorems(
    draft: Draft, lexicon: Json, records: Sequence[Json], current: Json
) -> dict[str, str]:
    """Return the theorems of a certificate file about the style rules, each with its result.

    `records` are the records of the version with its syntax layer, and
    `current` is the reading of the certificate. The rules read the document
    as the reader of this reading reads it. The pack `clarity` has a theorem
    only if its audit certifies it.
    """
    in_source, _ = source_waivers(draft.source, draft.paras)
    idle = [
        rule["id"]
        for rule in configured(lexicon, PACKS, records, [current])
        if rule["status"] != "run"
    ]
    _, verbs, nouns = audit_lists(records, lexicon, [])
    reasons = uncertified(verbs, nouns, records)
    states = {
        "style_idle": (
            f"{plural(len(idle), 'style rule')} {'does' if len(idle) == 1 else 'do'} not run: "
            f"{', '.join(idle)}."
            if idle
            else "Each style rule runs."
        ),
        "audit_clarity": (
            "The audit does not certify the pack clarity, so the file has no theorem "
            f"style_clarity: {', and '.join(reasons)}."
            if reasons
            else "The audit certifies the pack clarity: each paragraph with a word has a "
            "syntax annotation in force, and the lists of the audit are empty."
        ),
    }
    for pack in PACKS:
        if pack == "clarity" and reasons:
            continue
        found = style_findings(
            list(records), draft.paras, lexicon, (pack,), in_source, sources=[current]
        )
        hit = {finding["check"] for finding in found}
        failing = [rule["id"] for rule in catalogue() if rule["pack"] == pack and rule["id"] in hit]
        states[f"style_{pack}"] = (
            f"{plural(len(failing), 'rule')} of the pack {pack} "
            f"{'has' if len(failing) == 1 else 'have'} a finding: {', '.join(failing)}."
            if failing
            else f"No rule of the pack {pack} has a finding."
        )
    return states


LEAN_VERSION = (
    (GOLDEN.parents[1] / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[1]
)
"""The version of Lean that builds the executable."""


def json_text(value: object) -> str:
    r"""Return the text of a JSON value with no space, as the executable writes it.

    The fields of an object are in the order of their names. A string has
    escapes for the quotation mark, the backslash, the line feed and the
    carriage return, and a `\\u` escape for each other control character. The
    values of the fixtures have no number with a fraction.
    """
    if value is None:
        return "null"
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, str):
        named = {'"': '\\"', "\\": "\\\\", "\n": "\\n", "\r": "\\r"}
        chars = (
            named.get(char) or (char if ord(char) >= SPACE else f"\\u{ord(char):04x}")
            for char in value
        )
        return '"' + "".join(chars) + '"'
    if isinstance(value, Mapping):
        fields = cast("Mapping[str, object]", value)
        return (
            "{"
            + ",".join(f"{json_text(name)}:{json_text(fields[name])}" for name in sorted(fields))
            + "}"
        )
    if isinstance(value, Sequence):
        return "[" + ",".join(json_text(item) for item in cast("Sequence[object]", value)) + "]"
    message = f"{value!r} is no JSON value of the fixtures"
    raise TypeError(message)


SPACE = 0x20
"""The first character that is no control character."""


def json_hash(value: object) -> str:
    """Return the SHA-256 of a JSON value: of its text with no space and with sorted fields."""
    return sha(json_text(value))


def handle_of(draft: Draft) -> str:
    """Return the handle of the first version of a draft."""
    return f"doc-{sha(draft.source)[:4]}@v001"


def certify(  # noqa: PLR0913 - the fields of a request
    draft: Draft,
    lexicon: Json,
    stored: Mapping[str, Json],
    reader: str,
    annotations: Mapping[str, Mapping[str, str]] | None = None,
    *,
    proofs: Mapping[str, Json] | None = None,
    profiles: Sequence[Json] = (),
) -> Json:
    """Return the response of `certify` for the reading of a reader, without the file.

    `stored` has the record of the reading of each reader of the first
    version of the draft, `proofs` has the runs of proof files that the
    server has, and `profiles` has the documents of the profiles. The
    response of the executable has the text of the
    certificate file too, in the field `cert`. This module does not write the
    file: Lean checks it (`test_acceptance_certificate.py`). The handle of
    the job and one hash of its record come from the text of the file: the
    response has the text `{{job}}` for the first 8 digits of the SHA-256 of
    the file, and `{{cert}}` for the whole SHA-256.
    """
    theorems, omitted = certificate_theorems(
        draft, lexicon, stored[reader], annotations or {}, proofs or {}, profiles
    )
    literals = [*LITERALS, *(f"profile_{profile['name']}" for profile in profiles)]
    record, _ = layers(draft.source, draft.paras, draft.splits)
    handle = handle_of(draft)
    job_id = handle + "#{{job}}"
    first = (
        f"The certificate file of {handle} for the reading of {reader} has {len(literals)} "
        f"literals and {len(theorems)} theorems."
    )
    last = (
        "Lean did not check the file yet. The MCP server runs Lean on it: call job with the "
        f"handle {job_id} for the result."
    )
    lines = [
        first,
        *(f"- {item['name']}: {item['states']}" for item in theorems),
        *(f"- {why}" for why in omitted),
        last,
    ]
    return {
        "schema": SCHEMA,
        "text": "\n".join(lines),
        "job": job_id,
        "literals": literals,
        "theorems": theorems,
        "omitted": omitted,
        "job_record": {
            "schema": SCHEMA,
            "id": job_id,
            "doc": handle,
            "reader": reader,
            "baroco": "{{version}}",
            "lean": LEAN_VERSION,
            "hashes": {
                "source": sha(draft.source),
                "blocks": json_hash(record),
                "lexicon": json_hash(lexicon),
                "syntax": json_hash(annotations),
                "reading": json_hash(stored[reader]),
                "profiles": json_hash(list(profiles) or None),
                "cert": "{{cert}}",
            },
            "theorems": theorems,
            "omitted": omitted,
        },
    }


PERMITTED = ("propext", "Classical.choice", "Quot.sound")
"""The axioms that a proof of a certificate file can use."""


def printed_name(name: str) -> str:
    """Return the name of a theorem of a certificate file as Lean prints it."""
    plain = all(char.isascii() and (char.isalnum() or char == "_") for char in name)
    return f"Certificate.{name}" if plain else f"Certificate.«{name}»"


def theorem_status(run: Json, name: str) -> tuple[str, list[str]]:
    """Return the state of a theorem after a run of Lean, and the axioms of the state.

    A theorem is `proved` with its axioms if each one is permitted, and
    `forbidden` with the axioms that are not permitted. A theorem with no
    line of axioms is `unchecked`.
    """
    axioms: list[str] | None = run["axioms"].get(printed_name(name))
    if axioms is None:
        return "unchecked", []
    outside = [axiom for axiom in axioms if axiom not in PERMITTED]
    return ("forbidden", outside) if outside else ("proved", axioms)


def job_status(record: Json, run: Json | None, *, running: bool) -> str:
    """Return the state of a job: `running`, `lost`, `certified`, `failed` or `stopped`."""
    if run is None:
        return "running" if running else "lost"
    if run["stopped"]:
        return "stopped"
    proved = all(theorem_status(run, item["name"])[0] == "proved" for item in record["theorems"])
    return (
        "certified" if run["elaborated"] and proved and replay_status(run) != "failed" else "failed"
    )


def replay_status(run: Json) -> str | None:
    """Return the result of the replay of a run by the kernel checker, if the run has one."""
    replay: Json | None = run.get("replay")
    return None if replay is None else str(replay["status"])


def tenths_of(seconds: float) -> str:
    """Return a number of seconds with one decimal place: a half goes up."""
    tenths = int((2 * Fraction(str(seconds)) * 10 + 1) // 2)
    return f"{tenths // 10}.{tenths % 10}"


def replay_line(replay: Json) -> str:
    """Return the line of the text of `job` about the replay by the kernel checker."""
    time = tenths_of(replay["seconds"])
    return {
        "passed": f"The kernel checker replayed the file and each module that it imports in "
        f"{time} seconds.",
        "failed": "The kernel checker did not accept the replay of the file.",
        "stopped": f"The kernel checker used its time, and the server stopped it after {time} "
        "seconds: the file has no replay.",
        "absent": "The toolchain has no kernel checker: the file has no replay.",
    }[replay["status"]]


def theorem_line(item: Json, state: str, axioms: Sequence[str]) -> str:
    """Return the line of a theorem after a run: its result, or why it has none."""
    if state == "proved":
        return f"- {item['name']}: {item['states']}"
    if state == "forbidden":
        return (
            f"- {item['name']}: not proved. Its proof has the "
            f"axiom{'' if len(axioms) == 1 else 's'} {', '.join(axioms)} outside the "
            f"permitted axioms. The file states: {item['states']}"
        )
    return (
        f"- {item['name']}: not checked. Lean printed no axioms for it. The file states: "
        f"{item['states']}"
    )


def job_first_line(record: Json, run: Json, status: str, proved: int) -> str:
    """Return the first line of the text of `job` for a run that ended."""
    theorems = plural(len(record["theorems"]), "theorem")
    time = tenths_of(run["seconds"])
    subject = f"Certificate of {record['doc']} for the reading of {record['reader']}"
    if status == "certified":
        return (
            f"{subject}: certified. Lean accepted the file in {time} seconds, and each of the "
            f"{theorems} is proved with permitted axioms only."
        )
    if status == "stopped":
        return (
            f"{subject}: not certified. Lean used its time, and the server stopped it after "
            f"{time} seconds."
        )
    accepted = "accepted the file" if run["elaborated"] else "did not accept the file"
    hint = (
        ""
        if run["elaborated"]
        else " If a file of the workspace changed after the call of certify, call certify again."
    )
    return (
        f"{subject}: not certified. Lean ran for {time} seconds and {accepted}, and {proved} "
        f"of the {theorems} {'is' if proved == 1 else 'are'} proved with permitted axioms "
        f"only.{hint}"
    )


def job_lines(record: Json, run: Json | None, *, running: bool) -> list[str]:
    """Return the lines of the text of `job` for the record of a job and the end of its run."""
    theorems: list[Json] = record["theorems"]
    doc, reader = record["doc"], record["reader"]
    if run is None:
        only = (
            f"Lean checks the certificate file of {doc} for the reading of {reader}: "
            f"{plural(len(theorems), 'theorem')}. Call job again with the handle "
            f"{record['id']}."
            if running
            else f"The job {record['id']} has no result: the server that started it stopped "
            "before the end of the run of Lean. Call certify again."
        )
        return [only]
    status = job_status(record, run, running=running)
    replay: Json | None = run.get("replay")
    states = [(item, *theorem_status(run, item["name"])) for item in theorems]
    proved = sum(1 for _, state, _ in states if state == "proved")
    hashes = record["hashes"]
    sentence = (
        f"For source {hashes['source'][:12]}, reading {reader}@{hashes['reading'][:12]}, "
        f"lexicon {hashes['lexicon'][:12]} and baroco {record['baroco']} on Lean "
        f"{record['lean']}: the file states these results."
    )
    lines = [
        job_first_line(record, run, status, proved),
        *([replay_line(replay)] if replay else []),
        sentence,
        *(theorem_line(item, state, axioms) for item, state, axioms in states),
        *(f"- {why}" for why in record["omitted"]),
    ]
    rejected_replay = replay is not None and replay["status"] == "failed"
    output: str = replay["output"] if replay is not None and rejected_replay else run["output"]
    if status == "certified":
        lines.append(
            "The files of the certificate are cert/Cert.lean and cert/certificate.json in the "
            "directory of the version."
        )
    elif output:
        checker = "the kernel checker" if rejected_replay else "Lean"
        lines += [f"The output of {checker} starts with these lines:", *output.split("\n")]
    return lines


def job(handle: str, record: Json, run: Json | None = None, *, running: bool = False) -> Json:
    """Return the response of `job` for the record of a job and the end of its run.

    `run` has what the server read of the run of Lean, if the run ended, and
    `running` says if the server runs Lean for the job now. When the run
    ended, the response has the certificate of the document.
    """
    response: Json = {
        "schema": SCHEMA,
        "text": "\n".join(job_lines(record, run, running=running)),
        "job": handle,
        "doc": record["doc"],
        "reader": record["reader"],
        "status": job_status(record, run, running=running),
    }
    if run is None:
        return response
    states = [(item, *theorem_status(run, item["name"])) for item in record["theorems"]]
    used = [axiom for _, state, axioms in states if state == "proved" for axiom in axioms]
    certificate: Json = {
        "schema": SCHEMA,
        "job": record["id"],
        "doc": record["doc"],
        "reader": record["reader"],
        "status": response["status"],
        "baroco": record["baroco"],
        "lean": record["lean"],
        "hashes": record["hashes"],
        "theorems": [item | {"status": state, "axioms": axioms} for item, state, axioms in states],
        "omitted": record["omitted"],
        "axioms": list(dict.fromkeys(used)),
        "seconds": run["seconds"],
        "replay": replay_status(run),
    }
    return response | {"certificate": certificate}


def job_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of `job`: the state of the job of a certificate."""
    stored = worked_stored()
    readings: Json = {"b1": stored}
    (second,) = worked_awaited(readings)
    profiles: list[Json] = [SCEPTIC, SCEPTIC | {"name": "my-reader", "accepts": []}]
    made = certify(
        WORKED_DRAFT, STARTING, readings, "b1", proofs={second: PROVED}, profiles=profiles
    )["job_record"]
    handle = f"{WORKED_HANDLE}#1a2b3c4d"
    record: Json = made | {
        "id": handle,
        "baroco": "0.143.0",
        "hashes": made["hashes"] | {"cert": sha("the certificate file")},
    }
    names = [item["name"] for item in record["theorems"]]
    printed: Json = {printed_name(name): list(PERMITTED) for name in names}
    ended: Json = {
        "elaborated": True,
        "stopped": False,
        "axioms": printed,
        "seconds": 8.875,
        "output": "",
    }
    faulty: Json = ended | {
        "elaborated": False,
        "seconds": 3.04,
        "axioms": {name: axioms for name, axioms in printed.items() if "cover_ok" not in name}
        | {"Certificate.labels": ["propext", "sorryAx"]},
        "output": "Cert.lean:201:2: error: Tactic `decide` proved that the proposition\nis false",
    }
    native: Json = ended | {
        "axioms": printed
        | {"Certificate.step_s2_valid": ["Lean.ofReduceBool", "Lean.trustCompiler"]}
    }
    late: Json = {"elaborated": False, "stopped": True, "axioms": {}, "seconds": 600, "output": ""}
    no_axioms: Json = ended | {"axioms": {name: [] for name in printed}}

    def replayed(status: str, seconds: float = 0, output: str = "") -> Json:
        """Return a run that Lean accepted, with a replay by the kernel checker."""
        return ended | {"replay": {"status": status, "seconds": seconds, "output": output}}

    passed = replayed("passed", 53.74)
    rejected_replay = replayed("failed", 12.3, "uncaught exception: (kernel) declaration\nmore")
    silent = replayed("failed", 12.3)

    def asked(run: Json | None = None, **fields: object) -> Json:
        request: Json = {"schema": SCHEMA, "job": handle, "record": record}
        return request | ({} if run is None else {"run": run}) | fields

    def refused(code: str, message: str, **fields: object) -> tuple[Json, Json]:
        changed = {name: value for name, value in (asked() | fields).items() if value is not ...}
        return changed, rejected(code, message)

    other = f"{WORKED_HANDLE}#99999999"
    return {
        ("job", "running"): (asked(running=True), job(handle, record, running=True)),
        ("job", "lost"): (asked(), job(handle, record)),
        ("job", "certified"): (asked(passed), job(handle, record, passed)),
        ("job", "certified-with-no-replay"): (asked(ended), job(handle, record, ended)),
        ("job", "certified-with-a-replay-that-used-its-time"): (
            asked(replayed("stopped", 600)),
            job(handle, record, replayed("stopped", 600)),
        ),
        ("job", "certified-with-no-kernel-checker"): (
            asked(replayed("absent")),
            job(handle, record, replayed("absent")),
        ),
        ("job", "replay-that-the-kernel-checker-did-not-accept"): (
            asked(rejected_replay),
            job(handle, record, rejected_replay),
        ),
        ("job", "replay-that-failed-with-no-output"): (asked(silent), job(handle, record, silent)),
        ("job", "replay-with-an-unknown-result"): refused(
            "bad-request",
            'The field "run.replay.status" must be "passed", "failed", "stopped" or "absent".',
            run=replayed("unknown"),
        ),
        ("job", "certified-with-no-axiom"): (asked(no_axioms), job(handle, record, no_axioms)),
        ("job", "failed"): (asked(faulty), job(handle, record, faulty)),
        ("job", "accepted-with-an-axiom-that-is-not-permitted"): (
            asked(native),
            job(handle, record, native),
        ),
        ("job", "stopped"): (asked(late), job(handle, record, late)),
        ("job", "run-that-ended-and-a-server-that-runs"): (
            asked(ended, running=True),
            job(handle, record, ended),
        ),
        ("job", "version-with-no-job"): refused(
            "unknown-job",
            f"The version {WORKED_HANDLE} has no job of a certificate. Call certify for a "
            "reading of the version.",
            record=...,
        ),
        ("job", "job-that-a-later-job-replaced"): refused(
            "replaced-job",
            f"The job {other} is not the last job of the version: a later call of certify made "
            f"the job {handle}. Call job with this handle.",
            job=other,
        ),
        ("job", "text-that-is-no-handle"): refused(
            "bad-request",
            'The field "job" must be the handle of a job, such as "essay-3f9a@v001#1a2b3c4d".',
            job=WORKED_HANDLE,
        ),
        ("job", "no-handle"): refused("bad-request", 'The request has no field "job".', job=...),
        ("job", "run-with-a-negative-time"): refused(
            "bad-request",
            'The field "run.seconds" must be a number of seconds that is not negative.',
            run=ended | {"seconds": -1},
        ),
    }


def certify_request(draft: Draft, lexicon: Json, readings: Json, **fields: object) -> Json:
    """Return a request of `certify` for the first version of a draft."""
    return readers_request(draft, lexicon, readings, doc=handle_of(draft), **fields)


def certificate_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of `certify`: the certificate file of a reading."""
    stored = worked_stored()
    readings: Json = {"b1": stored}
    damaged: Json = {"b1": stored | {"units": [*stored["units"], unit_at("u99", 0, 99)]}}
    terms: Json = {"b1": reading_put(TERMS_DRAFT, TERMS_LEXICON, TERMS_READING)["reading"]}
    annotations = {"s1": {"p02": TERMS_ROWS}}
    units_only: Json = {
        "b1": reading_put(WORKED_DRAFT, STARTING, {"reader": B1, "units": WORKED_UNITS[:2]})[
            "reading"
        ]
    }
    no_unit: Json = {"b1": reading_put(WORKED_DRAFT, STARTING, {"reader": B1})["reading"]}
    # The runs of the proof file of the second step, and readings with other forms.
    (second,) = worked_awaited(readings)
    proved: Json = {second: PROVED}
    failed: Json = {second: FAILED}
    mapped: Json = WORKED_READING | {"units": WORKED_MAP_UNITS, "map": WORKED_MAP}
    with_map: Json = {"b1": reading_put(WORKED_DRAFT, STARTING, mapped)["reading"]}
    words: list[Json] = WORKED_FORMS["props"]["P2"]["lex"]
    denied = {"P2": {"form": "~(ex c. all e. Event(e) -> Causes(c, e))", "lex": words[:2]}}
    denial: Json = {"b1": worked_changed({"forms": {"props": denied}}, stored)}
    boxed = {
        "P1": {
            "form": "box (all e. Event(e) -> ex c. Causes(c, e))",
            "lex": WORKED_FORMS["props"]["P1"]["lex"],
        }
    }
    modal: Json = {
        "b1": worked_changed({"forms": {"sig": {"modals": MODALS}, "props": boxed}}, stored)
    }
    profiles: list[Json] = [SCEPTIC, SCEPTIC | {"name": "my-reader", "accepts": []}]
    twice: list[Json] = [SCEPTIC, SCEPTIC | {"accepts": []}]
    # A draft and a reading with the marks that end a comment and a string of Lean, and with
    # a character outside ASCII.
    text = ['The note said "stop -/ here" and \\ then, naïvely, it ended.']
    draft = Draft(text[0] + "\n", text, {})
    label = 'the "note" -/ of the café \\'
    chain: Json = {"id": "e1", "label": label, "kind": "abstract", "mentions": [place_at(0, 2)]}
    marks: Json = {"b1": reading_put(draft, STARTING, {"reader": B1, "chains": [chain]})["reading"]}

    def refused(code: str, message: str, **fields: object) -> tuple[Json, Json]:
        """Return the case of a request that the executable rejects.

        The request is that of the worked example, with the fields `fields`.
        A field with the value `...` is no field of the request.
        """
        request = certify_request(WORKED_DRAFT, STARTING, readings, reader="b1")
        changed = {name: value for name, value in (request | fields).items() if value is not ...}
        return changed, rejected(code, message)

    return {
        ("certify", "worked-example"): (
            certify_request(WORKED_DRAFT, STARTING, readings, reader="b1"),
            certify(WORKED_DRAFT, STARTING, readings, "b1"),
        ),
        ("certify", "syntax-annotation"): (
            certify_request(TERMS_DRAFT, TERMS_LEXICON, terms, reader="b1", syntax=annotations),
            certify(TERMS_DRAFT, TERMS_LEXICON, terms, "b1", annotations),
        ),
        ("certify", "text-with-the-marks-of-lean"): (
            certify_request(draft, STARTING, marks, reader="b1"),
            certify(draft, STARTING, marks, "b1"),
        ),
        ("certify", "step-with-a-proof"): (
            certify_request(WORKED_DRAFT, STARTING, readings, reader="b1", proofs=proved),
            certify(WORKED_DRAFT, STARTING, readings, "b1", proofs=proved),
        ),
        ("certify", "step-with-a-proof-that-lean-did-not-accept"): (
            certify_request(WORKED_DRAFT, STARTING, readings, reader="b1", proofs=failed),
            certify(WORKED_DRAFT, STARTING, readings, "b1", proofs=failed),
        ),
        ("certify", "profiles"): (
            certify_request(
                WORKED_DRAFT, STARTING, readings, reader="b1", proofs=proved, profiles=profiles
            ),
            certify(WORKED_DRAFT, STARTING, readings, "b1", proofs=proved, profiles=profiles),
        ),
        ("certify", "commitments-that-the-truth-table-refutes"): (
            certify_request(WORKED_DRAFT, STARTING, denial, reader="b1", profiles=[SCEPTIC]),
            certify(WORKED_DRAFT, STARTING, denial, "b1", profiles=[SCEPTIC]),
        ),
        ("certify", "profile-twice"): refused(
            "repeated-profile",
            'The field "profiles[1]" has a second profile with the name "sceptic". Give each '
            "profile one time.",
            profiles=twice,
        ),
        ("certify", "profiles-that-are-no-list"): refused(
            "bad-request", 'The field "profiles" must be a list.', profiles=SCEPTIC
        ),
        ("certify", "steps-with-no-forms"): (
            certify_request(WORKED_DRAFT, STARTING, with_map, reader="b1"),
            certify(WORKED_DRAFT, STARTING, with_map, "b1"),
        ),
        ("certify", "step-with-inconsistent-premises"): (
            certify_request(WORKED_DRAFT, STARTING, denial, reader="b1"),
            certify(WORKED_DRAFT, STARTING, denial, "b1"),
        ),
        ("certify", "step-with-a-modal-form"): (
            certify_request(WORKED_DRAFT, STARTING, modal, reader="b1"),
            certify(WORKED_DRAFT, STARTING, modal, "b1"),
        ),
        ("certify", "open-obligations"): (
            certify_request(WORKED_DRAFT, STARTING, units_only, reader="b1"),
            certify(WORKED_DRAFT, STARTING, units_only, "b1"),
        ),
        ("certify", "reading-with-no-unit"): (
            certify_request(WORKED_DRAFT, STARTING, no_unit, reader="b1"),
            certify(WORKED_DRAFT, STARTING, no_unit, "b1"),
        ),
        ("certify", "unknown-reader"): refused(
            "unknown-reader",
            'There is no reading of the reader "b7". The readers with a reading are: b1.',
            reader="b7",
        ),
        ("certify", "version-with-no-reading"): refused(
            "unknown-reader",
            'There is no reading of the reader "b1". No reader has a reading.',
            readings=...,
        ),
        ("certify", "reading-with-a-fault-of-its-form"): refused(
            "bad-reading",
            'The reading of the reader "b1" has a fault of its form. Call report for its '
            "findings, and send the reading again with reading_put.",
            readings=damaged,
        ),
        ("certify", "no-reader"): refused(
            "bad-request", 'The request has no field "reader".', reader=...
        ),
        ("certify", "field-of-another-subcommand"): refused(
            "bad-request",
            'The request has the unknown field "tiers". The fields of this subcommand are: '
            '"doc", "lexicon", "syntax", "readings", "reader", "proofs", "profiles", '
            '"source", "blocks".',
            tiers=["T4"],
        ),
    }


def reader_state(  # noqa: PLR0913 - the fields of a request
    draft: Draft,
    lexicon: Json,
    stored: Json,
    profile: Json,
    at: str,
    *,
    annotations: Mapping[str, Mapping[str, str]] | None = None,
    ids: Sequence[str] = (),
) -> Json:
    """Return the response of `reader_state` for a version of a draft.

    `stored` is the record of the reading of the reader, `profile` is the
    document of the profile, and `at` names a unit of the reading. The
    response has the state of the reader after this unit, what the unit added
    to the state, and what it removed from the state. Each commitment says
    whether the profile accepts its ground. `annotations` are the syntax
    annotations of the version, and `ids` are the ids of its paragraphs if it
    is not a first version.
    """
    _, bare = layers(draft.source, draft.paras, draft.splits, ids)
    records, _ = parsed(bare, draft.paras, annotations or {})
    places = {
        record["para"]: (record, text) for record, text in zip(records, draft.paras, strict=True)
    }
    shape = reading.Text(
        [record["para"] for record in records],
        {record["para"]: len(record["words"]) for record in records},
    )
    stamps = {record["para"]: str(record["sha"]) for record in records}
    obligations, _ = obligations_of(records, draft.paras, lexicon)
    current, _ = reading.current(stored, stamps.get)

    def place_text(place: reading.Place) -> str:
        para, start, stop = place
        return f'{para} [{start}, {stop}) "{short_quote(*places[para], start, stop)}"'

    steps = rstate.trace(shape, obligations, current)
    number = [name for name, _ in steps].index(at)
    after = steps[number][1]
    before = steps[number - 1][1] if number else rstate.empty()
    added, removed = rstate.difference(after, before), rstate.difference(before, after)
    accepts: list[str] = profile["accepts"]
    view = rstate.View(current, {item["id"]: item for item in obligations}, place_text, accepts)
    (unit,) = [item for item in current["units"] if item["id"] == at]
    grounds = f"accepts: {', '.join(accepts)}" if accepts else "accepts no ground"
    head = (
        f"State after the unit {at} of the reading of {current['reader']['id']}: "
        f"{place_text(reading.place_of(unit))} ({unit['force']}, {unit['holder']})."
    )
    lines = [
        head,
        f"Profile: {profile['name']} ({grounds}).",
        *rstate.change_lines("Added by the unit", view, added),
        *rstate.change_lines("Removed by the unit", view, removed),
        *rstate.state_lines(view, after),
    ]
    return {
        "schema": SCHEMA,
        "reader": current["reader"]["id"],
        "profile": profile["name"],
        "at": at,
        "para": unit["para"],
        "span": unit["span"],
        "quote": quote_of(*places[unit["para"]], *unit["span"]),
        "state": rstate.with_verdicts(after, accepts),
        "added": rstate.with_verdicts(added, accepts),
        "removed": rstate.with_verdicts(removed, accepts),
        "text": "\n".join(lines),
    }


def flagged(read: Sequence[Json], findings: Sequence[Json]) -> list[Json]:
    """Return the findings of the readings of a version, each with the flags of its readers.

    `read` has the record of the reader of each reading. A finding that rests
    only on readings with the independence `shared` is not independent. A
    finding that rests only on fresh readings is corroborated if another such
    finding has the same check at the same words, and no reader of the one is
    a reader of the other.
    """
    independence = {layer["reader"]["id"]: layer["reader"]["independence"] for layer in read}

    def rests_only(kind: str, item: Json) -> bool:
        found = [independence[name] for name in item["readers"] if name in independence]
        return bool(found) and all(value == kind for value in found)

    def is_backed(item: Json) -> bool:
        return (
            "para" in item
            and rests_only("fresh", item)
            and any(
                other["check"] == item["check"]
                and (other.get("para"), other.get("span")) == (item["para"], item["span"])
                and rests_only("fresh", other)
                and not set(other["readers"]) & set(item["readers"])
                for other in findings
            )
        )

    return [
        item
        | {
            "flags": [
                *item["flags"],
                *(["not-independent"] if rests_only("shared", item) else []),
                *(["corroborated"] if is_backed(item) else []),
            ]
        }
        for item in findings
    ]


def comparison_layer(
    records: Sequence[Json],
    texts: Sequence[str],
    lexicon: Json,
    stored: Mapping[str, Json],
    sheet: Json | None,
) -> tuple[list[Json], list[Json]]:
    """Return the findings of the live alternatives and of the comparisons of a version.

    `stored` has the record of the reading of each reader, and `sheet` is the
    record of the intent sheet. A reading that is not well-formed has no live
    alternative and takes no part in a comparison. The second result has the
    comparisons of the version: the intent sheet with each reading, and each
    two readings.
    """
    places = {record["para"]: (record, text) for record, text in zip(records, texts, strict=True)}
    shape = reading.Text(
        [record["para"] for record in records],
        {record["para"]: len(record["words"]) for record in records},
    )
    stamps = {record["para"]: str(record["sha"]) for record in records}
    obligations, _ = obligations_of(records, texts, lexicon)

    def place_text(place: reading.Place) -> str:
        para, start, stop = place
        return f'{para} [{start}, {stop}) "{short_quote(*places[para], start, stop)}"'

    sound = sound_readings(records, stored)
    author = None if sheet is None else intent.current(sheet, stamps.get)[0]
    comparisons = compare.comparisons_of(shape, place_text, obligations, author, sound)
    faults = [
        fault for source in sound for fault in compare.live_faults(place_text, obligations, source)
    ]
    faults += [fault for comparison in comparisons for fault in compare.faults(comparison)]
    return fault_findings(faults, places, None), comparisons


def reading_layer(
    records: Sequence[Json], texts: Sequence[str], lexicon: Json, stored: Mapping[str, Json]
) -> list[Json]:
    """Return what the checks know of each stored reading of a version.

    `records` are the records of the words with the syntax layer, `texts` are
    the texts of the paragraphs, and `stored` has the record of the reading of
    each reader. The result has an item for each reader, in the order of the
    names: the record of the reader, the paragraphs that are stale for the
    reading, the paragraphs that it reads in text order, the numbers and the
    number of the open obligations of these paragraphs, the state of the
    reading for each paragraph with a word, and the findings of the reading.
    """
    places = {record["para"]: (record, text) for record, text in zip(records, texts, strict=True)}
    shape = reading.Text(
        [record["para"] for record in records],
        {record["para"]: len(record["words"]) for record in records},
    )
    stamps = {record["para"]: str(record["sha"]) for record in records}
    obligations, _ = obligations_of(records, texts, lexicon)
    plain = without_layer(records)
    before = {item["id"] for item in obligations_of(plain, texts, lexicon)[0]}
    annotators = {record["para"]: record["reader"] for record in records if "reader" in record}
    by_syntax = {
        item["id"]: annotators[item["para"]] for item in obligations if item["id"] not in before
    }
    views = [
        (view_of(record, text), view_of(bare, text), record.get("reader"))
        for record, bare, text in zip(records, plain, texts, strict=True)
    ]
    found: list[Json] = []
    for name in sorted(stored):
        current, stale = reading.current(stored[name], stamps.get)
        scope = [para for para in shape.order if para in reading.scope_of(current)]
        asked = [item for item in obligations if item["para"] in scope]
        unanswered = [item for item in asked if reading.state_of(current, item) == "open"]
        faults = reading.reading_faults(shape, views, obligations, by_syntax, current)
        found.append(
            {
                "reader": current["reader"],
                "stale": stale,
                "scope": scope,
                "tally": reading.tally(asked, current),
                "open": len(unanswered),
                "states": {
                    para: "stale"
                    if para in stale
                    else "absent"
                    if para not in scope
                    else "open"
                    if any(item["para"] == para for item in unanswered)
                    else "current"
                    for para in shape.order
                    if shape.sizes[para]
                },
                "findings": fault_findings(faults, places, name),
            }
        )
    return found


def reading_request(  # noqa: PLR0913 - the fields of a request
    draft: Draft,
    lexicon: Json | None,
    sections: Json,
    *,
    stored: Json | None = None,
    annotations: Mapping[str, Mapping[str, str]] | None = None,
    log: Sequence[Json] | None = None,
) -> Json:
    """Return a request of `reading_put` for the first version of a draft.

    `sections` has the record of the reader, the sections of the call and the
    ids to remove. `stored` is the record of the stored reading of the reader.
    """
    record, _ = layers(draft.source, draft.paras, draft.splits)
    request: Json = {"schema": SCHEMA, "source": draft.source, "blocks": record, **sections}
    if lexicon is not None:
        request["lexicon"] = lexicon
    if stored is not None:
        request["reading"] = stored
    if annotations is not None:
        request["syntax"] = annotations
    return request if log is None else request | {"log": list(log)}


def with_kinds(numbers: Sequence[tuple[str, int]]) -> str:
    """Return a number with its parts by kind, as in `3 (REF 1, CONN 2)`, or `0`."""
    total = sum(number for _, number in numbers)
    named = ", ".join(f"{kind} {number}" for kind, number in numbers if number)
    return f"{total} ({named})" if total else "0"


def size_text(merged: Json) -> str:
    """Return the numbers of the items of a reading, as text.

    A reading with a map has the numbers of its propositions, of its steps and
    of its attacks too, and a reading with layer L6 has the number of its
    forms.
    """
    own = reading.map_of(merged)
    size = (
        f"{plural(len(merged['chains']), 'chain')}, {plural(len(merged['units']), 'unit')}, "
        f"{plural(len(merged['answers']), 'answer')}"
    )
    if "map" in merged:
        size += (
            f", a map with {plural(len(own['props']), 'proposition')}, "
            f"{plural(len(own['steps']), 'step')} and {plural(len(own['attacks']), 'attack')}"
        )
    if "forms" in merged:
        size += f", the forms of {plural(len(merged['forms']['props']), 'proposition')}"
        bridges = sum(len(texts) for texts in merged["forms"].get("bridges", {}).values())
        size += f" and {plural(bridges, 'bridge premise')}" if bridges else ""
    size += ", a gist" if "gist" in merged else ""
    reviews = sum(len(found) for found in merged.get("reviews", {}).values())
    return size + (
        f", {plural(reviews, 'review')} of the forms of other readers" if reviews else ""
    )


def reading_put(  # noqa: PLR0913 - the fields of a request
    draft: Draft,
    lexicon: Json,
    sections: Json,
    *,
    stored: Json | None = None,
    annotations: Mapping[str, Mapping[str, str]] | None = None,
    log: Sequence[Json] = (),
) -> Json:
    """Return the response of `reading_put` for the first version of a draft.

    A reading with an error of its form, with units that overlap or with an
    antecedent after its word is rejected: the findings have no id. For an
    accepted reading the response has the record for the workspace, the
    numbers of the obligations, the first open obligations, and the warnings
    with their ids from the log.
    """
    _, bare = layers(draft.source, draft.paras, draft.splits)
    records, _ = parsed(bare, draft.paras, annotations or {})
    places = {
        record["para"]: (record, text) for record, text in zip(records, draft.paras, strict=True)
    }
    shape = reading.Text(
        [record["para"] for record in records],
        {record["para"]: len(record["words"]) for record in records},
    )

    def stamp_of(para: str) -> str | None:
        return str(places[para][0]["sha"]) if para in places else None

    kept, stale = reading.current(stored, stamp_of) if stored else (None, [])
    merged = reading.merged(kept, sections, sections.get("remove") or [])
    reader = merged["reader"]["id"]
    named = f"the reading of the reader {reader}"
    obligations, _ = obligations_of(records, draft.paras, lexicon)
    faults = reading.form_faults(shape, merged) or (
        reading.overlap_faults(merged)
        + reading.ante_faults(shape, obligations, merged)
        + reading.order_faults(obligations, merged)
        + reading.sense_faults(obligations, merged)
    )
    if faults:
        items = fault_findings(faults, places, reader)
        lines = [
            (
                f"Rejected {named}: {plural(len(items), 'error')}. Correct the sections and "
                "send them again."
            ),
            *(finding_text(item, places) for item in items[:FINDING_LIMIT]),
        ]
        if len(items) > FINDING_LIMIT:
            lines.append(f"... and {plural(len(items) - FINDING_LIMIT, 'more error')}.")
        return {
            "schema": SCHEMA,
            "reader": reader,
            "accepted": False,
            "findings": items[:FINDING_LIMIT],
            "findings_total": len(items),
            "append": [],
            "text": "\n".join(lines),
        }
    record = reading.stamped(merged, stamp_of, SCHEMA)
    scope = [para for para in shape.order if para in reading.scope_of(merged)]
    asked = [item for item in obligations if item["para"] in scope]
    numbers = reading.tally(asked, merged)
    still = [item for item in asked if reading.state_of(merged, item) == "open"]
    read = scope_line(scope, sum(1 for size in shape.sizes.values() if size))
    warnings = fault_findings(reading.unknown_faults(shape, obligations, merged), places, reader)
    current, new = recorded(warnings, list(log))
    undecided = sum(1 for item in current if item["status"] == "open")
    own = reading.map_of(merged)
    size = size_text(merged)
    lines = [f"Accepted {named}{'' if record != stored else ', with no change'}: {size}."]
    if stale:
        these = "this paragraph" if len(stale) == 1 else "these paragraphs"
        lines.append(
            f"Removed the stored items for {', '.join(stale)}: the text of {these} is another "
            "text now."
        )
    lines.append(read)
    counted = f"Obligations: {with_kinds([(item['kind'], item['total']) for item in numbers])}. "
    counted += f"Open: {with_kinds([(item['kind'], item['open']) for item in numbers])}."
    if any(item["na"] for item in numbers):
        reasons = with_kinds([(item["kind"], item["na"]) for item in numbers])
        counted += f" Reasons for no answer: {reasons}."
    lines += [counted, *(oblig.line(item) for item in still[:FINDING_LIMIT])]
    if len(still) > FINDING_LIMIT:
        lines.append(f"... and {plural(len(still) - FINDING_LIMIT, 'more open obligation')}.")
    lines.append(
        f"Reading: {plural(len(current), 'finding')}"
        + ("." if undecided == len(current) else f"; {undecided} open.")
    )
    return {
        "schema": SCHEMA,
        "reader": reader,
        "accepted": True,
        "changed": record != stored,
        "reading": record,
        "stale": stale,
        "scope": scope,
        "counts": {
            "chains": len(merged["chains"]),
            "units": len(merged["units"]),
            "answers": len(merged["answers"]),
            "props": len(own["props"]),
            "steps": len(own["steps"]),
            "attacks": len(own["attacks"]),
            "thesis": "thesis" in own,
            "forms": len(reading.forms_of(merged)["props"]),
            "bridges": sum(
                len(texts) for texts in reading.forms_of(merged).get("bridges", {}).values()
            ),
            "gist": "gist" in merged,
            "reviews": sum(len(found) for found in merged.get("reviews", {}).values()),
        },
        "obligations": numbers,
        "open": still[:FINDING_LIMIT],
        "open_total": len(still),
        "findings": current[:FINDING_LIMIT],
        "findings_total": len(current),
        "append": new,
        "text": "\n".join([*lines, *finding_lines(current, places)]),
    }


def bad_conllu(conllu: str, field: str = "conllu") -> Json:
    """Return the response to a text that is not correct CoNLL-U text, in the field `field`."""
    _, faults = syntax.read_conllu(conllu)
    lines = [f'The field "{field}" is not correct CoNLL-U text. Lines with a fault: {len(faults)}.']
    lines += [f"Line {line}: {message}" for line, message in faults[:LINE_FAULT_LIMIT]]
    if len(faults) > LINE_FAULT_LIMIT:
        rest = plural(len(faults) - LINE_FAULT_LIMIT, "more line")
        lines.append(f"... and {rest} with a fault.")
    return rejected("bad-conllu", "\n".join(lines))


# ---------------------------------------------------------------- the cases

WORKED_EXAMPLE = (
    "Every event has a cause. So there is something that caused every event. "
    "If something caused every event, it existed before anything else. "
    "Therefore something existed before anything else."
)
TWO = ["It doesn't follow.", "Naïve café — 3.14!"]
TWO_SOURCE = f"{TWO[0]}\n\n{TWO[1]}\n"
TWO_SPLITS: Splits = {"p01": {1: ("does", "n't")}}
TWO_BLOCKS = layers(TWO_SOURCE, TWO, TWO_SPLITS)[0]
QUIET = lexicon_of(stock=["delve"])
LOUD = lexicon_of(stock=["follow", "café"])
MANY = " ".join(["delve"] * 31)
# The local lexicon drops two members of the base lexicon, and gives a register to a word.
DROPPING: Json = {
    "base": {"schema": SCHEMA, "cls": {"stock": ["follow", "café", ["it", "does"], "naïve"]}},
    "house": None,
    "local": {
        "schema": SCHEMA,
        "cls": {"stock": ["café"]},
        "register": {"café": "plain"},
        "drop": {"stock": ["café", ["it", "does"]]},
    },
}
# A lexicon where three documents give registers to words of the two-paragraph document.
# A reader decided two of them, and the house document then replaced one of these.
DECIDING: Json = {
    "base": {
        "schema": SCHEMA,
        "cls": {},
        "register": {"follow": "plain", "caf\u00e9": "rare", "kant": "proper"},
        "decided": {"follow": "b1", "caf\u00e9": "b1"},
    },
    "house": {"schema": SCHEMA, "cls": {}, "register": {"caf\u00e9": "plain"}},
    "local": {
        "schema": SCHEMA,
        "cls": {},
        "register": {"na\u00efve": "technical"},
        "decided": {"na\u00efve": "owner"},
    },
}
# The log of the two-paragraph document after `doc_open` with the lexicon LOUD and a waiver.
LOUD_FOUND: list[Json] = doc_open(TWO_SOURCE, None, TWO, LOUD, TWO_SPLITS)["append"]
"""The first records of the findings log: the findings of the two-paragraph document."""


def stock_id(quote: str) -> str:
    """Return the id of the finding of stock vocabulary about a word of the document."""
    (found,) = [
        item["id"] for item in LOUD_FOUND if item["check"] == "STY-W02" and item["quote"] == quote
    ]
    return str(found)


FOLLOW = stock_id("follow")
CAFE = stock_id("café")
LAST_ID = str(LOUD_FOUND[-1]["id"])
LOUD_LOG: list[Json] = [
    *LOUD_FOUND,
    {"finding": CAFE, "status": "waived", "blame": "text", "reason": "A French word."},
]
LOUDER = lexicon_of(stock=["follow", "café", "naïve"])
# A lexicon where several rules give hits in the two-paragraph document, some at one word.
SEVERAL: Json = {
    "base": {
        "schema": SCHEMA,
        "cls": {
            "stock": ["follow", ["naïve", "café"]],
            "grand-noun": ["café", "naïve"],
            "sincerity": ["naïve"],
            "intensifier": ["it", "does"],
            "em-dash": ["—"],
        },
    }
}
# The house lexicon makes stock vocabulary a note with a budget of 1; the local lexicon turns
# the intensifier rule off, changes the budget of the em dash rule, and makes each finding of
# short sentences a note.
SETTINGS: Json = {
    "base": {"schema": SCHEMA, "cls": {"stock": ["follow", "café", "naïve"]}},
    "house": {
        "schema": SCHEMA,
        "cls": {},
        "rules": {"STY-W02": {"severity": "note", "budget": {"limit": 1}}},
    },
    "local": {
        "schema": SCHEMA,
        "cls": {},
        "rules": {
            "STY-W08": {"off": True},
            "STY-F01": {"budget": {"limit": 1, "per": 500}, "severity": "warn"},
            "STY-P01": {"severity": "note"},
        },
    },
}
# A lexicon with a multiword member, which matches `It does n't`, and two members with a part
# of speech, which do not apply.
MIXED: Json = {
    "base": {
        "schema": SCHEMA,
        "cls": {"stock": [["it", "does", "n't"], "leverage/VERB", "naïve"], "hype": ["robust/ADJ"]},
    }
}
# A lexicon with triggers in three documents. The house document makes a trigger of the base
# document narrow, and the document of the starting triggers adds two kinds.
TRIGGERED: Json = {
    "base": {"schema": SCHEMA, "cls": {}, "trigger": {"REF": {"it": {}, "she": {}}}},
    "triggers": {
        "schema": SCHEMA,
        "cls": {},
        "trigger": {
            "CONN": {
                "only if": {"types": ["condition"]},
                "for": {"types": ["inference", "explanation"], "narrow": ["SCONJ", "CCONJ"]},
            },
            "ATTR": {"on * 's account": {}},
        },
    },
    "house": {"schema": SCHEMA, "cls": {}, "trigger": {"REF": {"it": {"narrow": ["PRON"]}}}},
}


def with_trigger(trigger: Json) -> Json:
    """Return a request of `lexicon` for the operation `get`, with triggers in the base document."""
    base = {"schema": SCHEMA, "cls": {}, "trigger": trigger}
    return {"schema": SCHEMA, "op": "get", "lexicon": {"base": base}}


# A draft with a negation that is a clitic, and with an apostrophe that is no ASCII character.
# The tokenizer makes the word `n\u2019t` of the clitic, and its key is the form `n't` of the
# lexicon. The word `cannot` is the two words `can` and `not`.
CLITICS = ["Every reply doesn\u2019t work. No one cannot see a reason."]
CLITICS_DRAFT = Draft(
    CLITICS[0] + "\n", CLITICS, {"p01": {2: ("does", "n\u2019t"), 7: ("can", "not")}}
)

# Forms of the kinds that a sentence raises: a weak form and a form of two words of the kind
# `SCOPE`, a quantifier, and a negation and a correction form of the kind `NEGC`.
BEARING: Json = {
    "SCOPE": {"a": {"weak": True}, "no one": {}},
    "QUANT": {"no": {}},
    "NEGC": {"not": {}, "but": {"correction": True}},
}

# A text with a hit of each rule that reads a pattern of words, and with the words of each
# pattern in places where they give no hit.
PATTERNS = (
    "Clearly, the premise does a lot of work. It serves as a key factor in a broader trend. "
    "The reply doesn\u2019t work, and the key is a factor."
)
PATTERNS_SPLITS: Splits = {"p01": {23: ("does", "n\u2019t")}}
PATTERNS_LEXICON: Json = {
    "base": {
        "schema": SCHEMA,
        "cls": {
            "do": ["do", "does", "did", "doing", "done"],
            "not": ["not", "n't"],
            "copula-substitute": [["serves", "as"]],
            "obvious": ["clearly"],
            "significance": ["key"],
            "vague": ["factor"],
            "scope": ["broader"],
            "trend": ["trend"],
        },
    }
}
NO_CLASS = lexicon_of()
# The owner turns on the rule about headings, which is off by default.
HEADINGS_ON: Json = {
    "base": {"schema": SCHEMA, "cls": {}},
    "house": {"schema": SCHEMA, "cls": {}, "rules": {"STY-F05": {"off": False}}},
}
# A source with a block of each kind. `MARKDOWN` states its structure.
BLOCKS = [
    "# A title",
    "We dig into the ground with a spade and with care.",
    "- one point",
    "- another point,\n  with a second line",
    "> A quotation of some words\n> in two lines.",
    "[^1]: A note at the foot.",
]
BLOCKS_CODE = "```lean\ndef x := 1\n```"
BLOCKS_TABLE = "| a | b |\n|---|---|"
BLOCKS_SOURCE = (
    f"{BLOCKS[0]}\n\n{BLOCKS[1]}\n\n{BLOCKS[2]}\n{BLOCKS[3]}\n\n{BLOCKS[4]}\n\n{BLOCKS[5]}\n\n"
    f"{BLOCKS_CODE}\n\n<!-- a comment -->\n\n{BLOCKS_TABLE}\n\n---\n"
)
with_markdown(
    BLOCKS_SOURCE,
    BLOCKS,
    Shape(
        kinds={"p01": "heading", "p03": "item", "p04": "item", "p05": "quote", "p06": "footnote"},
        levels={"p01": 1},
        spans={
            "p01": [marker(0, 1)],
            "p03": [marker(0, 1)],
            "p04": [marker(0, 1)],
            "p05": [marker(0, 1), marker(28, 29)],
            "p06": [marker(0, 5)],
        },
        others=[
            ("code", BLOCKS_CODE, ""),
            ("comment", "<!-- a comment -->", ""),
            ("unsupported", BLOCKS_TABLE, "a table"),
            ("unsupported", "---", "a thematic break or a setext heading"),
        ],
    ),
)
BLOCKS_DRAFT = Draft(BLOCKS_SOURCE, BLOCKS, {})
BLOCKS_HANDLE = f"doc-{sha(BLOCKS_SOURCE)[:4]}@v001"
BLOCKS_RECORD = layers(BLOCKS_SOURCE, BLOCKS, {})[0]
# A source where the checks do not read the text after a comment, and the lines after a
# comment with no end.
OPEN = [
    "The first paragraph of the text has nine words here.",
    "After it comes another paragraph, which is plain and short too.",
]
OPEN_FOLLOWED = "<!-- a note --> The checks do not read this text."
OPEN_COMMENT = "<!-- a note with no end\n\nThe checks do not read this paragraph.\n\n# No heading"
OPEN_SOURCE = f"{OPEN[0]}\n\n{OPEN_FOLLOWED}\n\n{OPEN[1]}\n\n{OPEN_COMMENT}\n"
with_markdown(
    OPEN_SOURCE,
    OPEN,
    Shape(
        kinds={},
        levels={},
        spans={},
        others=[
            ("unsupported", OPEN_FOLLOWED, "an HTML comment with text after its end"),
            ("unsupported", OPEN_COMMENT, 'an HTML comment that no "-->" closes'),
        ],
    ),
)
# A source that ends with a code block that no fence closes.
OPEN_CODE = "```lean\ndef x := 1\n\nThe checks do not read this paragraph."
OPEN_CODE_SOURCE = f"{OPEN[0]}\n\n{OPEN_CODE}\n"
with_markdown(
    OPEN_CODE_SOURCE,
    OPEN[:1],
    Shape(
        kinds={},
        levels={},
        spans={},
        others=[("unsupported", OPEN_CODE, "a code block that no fence closes")],
    ),
)
# The record of the same source where the heading is a paragraph.
BLOCKS_WRONG: Json = BLOCKS_RECORD | {
    "blocks": [
        {"kind": "para", "id": "p01", "start": 0, "end": 9, "spans": []},
        *BLOCKS_RECORD["blocks"][1:],
    ]
}
# A paragraph with an inline span of each kind, and a block quotation with emphasis that goes
# across its two lines.
SPANS = [
    "A *b* **c** `d` [e](u) [@k] f[^1] $x$ <!-- g --> h, and so the text goes on for more words.",
    "> It is *not\n> so* at all.",
]
SPANS_SOURCE = "\n\n".join(SPANS) + "\n"
with_markdown(
    SPANS_SOURCE,
    SPANS,
    Shape(
        kinds={"p02": "quote"},
        levels={},
        spans={
            "p01": [
                inline("emph", 2, 5),
                inline("strong", 6, 11),
                inline("code", 12, 15),
                link(16, 22, 18),
                inline("cite", 23, 27),
                inline("note", 29, 33),
                inline("math", 34, 37),
                inline("comment", 38, 48),
            ],
            "p02": [marker(0, 1), inline("emph", 8, 18), marker(13, 14)],
        },
        others=[],
    ),
)
# A paragraph where three sentences start with a code span, and one where a sentence starts
# with a citation key. The words after each span are in lower case.
STAND_INS = [
    (
        "The tool has three parts, and each part has one task of its own. `parse` reads the "
        "draft and cuts it into blocks of text. `check` reads the blocks and gives the findings "
        "of each rule. `report` reads the findings and gives the text of the report."
    ),
    (
        "The first part is the oldest part of them. @smith2020 says that it has more tests "
        "than the others [@jones2021, p. 4]. the last words follow a citation in brackets."
    ),
]
STAND_INS_SOURCE = "\n\n".join(STAND_INS) + "\n"


def span_of(kind: str, text: str, part: str) -> Json:
    """Return the inline span of a kind for the first place of `part` in the text of a block."""
    start = len(text[: text.index(part)].encode())
    return inline(kind, start, start + len(part.encode()))


with_markdown(
    STAND_INS_SOURCE,
    STAND_INS,
    Shape(
        kinds={},
        levels={},
        spans={
            "p01": [
                span_of("code", STAND_INS[0], part) for part in ("`parse`", "`check`", "`report`")
            ],
            "p02": [
                span_of("cite", STAND_INS[1], "@smith2020"),
                span_of("cite", STAND_INS[1], "[@jones2021, p. 4]"),
            ],
        },
        others=[],
    ),
)
# Quotations with citations. The first and the last have no locator.
CITED = [
    (
        'Smith says that "the result is robust" [@smith2020]. Jones says that "the result '
        'is weak" [@jones2021, p. 12], and @lee2019 [ch. 3] says that "no result is safe".'
    ),
    "> The tool reads each draft with care. It gives no answer of its own. [@smith2020]",
    'It is an old view [@jones2021]. @lee2019 calls it "a view of the past" in a late paper.',
]
CITED_SOURCE = "\n\n".join(CITED) + "\n"
with_markdown(
    CITED_SOURCE,
    CITED,
    Shape(
        kinds={"p02": "quote"},
        levels={},
        spans={
            "p01": [
                span_of("cite", CITED[0], "[@smith2020]"),
                span_of("cite", CITED[0], "[@jones2021, p. 12]"),
                span_of("cite", CITED[0], "@lee2019"),
            ],
            "p02": [marker(0, 1), span_of("cite", CITED[1], "[@smith2020]")],
            "p03": [
                span_of("cite", CITED[2], "[@jones2021]"),
                span_of("cite", CITED[2], "@lee2019"),
            ],
        },
        others=[],
    ),
)
# Three versions of a text. In the second version, two paragraphs change places, one
# paragraph is new, one is removed, and the last paragraph has other words at its end. In
# the third version, a paragraph is new again, and its id is not the id of the removed one.
REVISED = [
    "We delve into the question of the first part of this small text.",
    "The second paragraph says a thing that no reader of it needs.",
    "A third paragraph is robust as it is in each version of the text.",
    "The last paragraph has some words that the author changes later.",
]
REVISED_SOURCE = "\n\n".join(REVISED) + "\n"
REVISED_HANDLE = f"doc-{sha(REVISED_SOURCE)[:4]}@v001"
REVISED_LEXICON = lexicon_of(stock=["delve", "robust"])
REVISED_RECORD = layers(REVISED_SOURCE, REVISED, {})[0]
FIRST_VERSION = Version(REVISED_HANDLE, REVISED_RECORD, REVISED)
REVISED_LOG: list[Json] = doc_open(REVISED_SOURCE, None, REVISED, REVISED_LEXICON)["append"]
DECIDED_LOG: list[Json] = [
    *REVISED_LOG,
    finding_set(REVISED_LOG[0]["id"], "fixed", "text", "")["record"],
    finding_set(REVISED_LOG[1]["id"], "waived", "text", "A term.")["record"],
]
SECOND = [
    REVISED[2],
    REVISED[0],
    "A new paragraph comes into the text with words of its own here.",
    "The last paragraph has some words that the author changed today.",
]
SECOND_SOURCE = "\n\n".join(SECOND) + "\n"
SECOND_HANDLE = REVISED_HANDLE.replace("@v001", "@v002")
SECOND_RESPONSE = doc_revise(FIRST_VERSION, SECOND_SOURCE, SECOND, REVISED_LEXICON, REVISED_LOG)
SECOND_RECORD: Json = SECOND_RESPONSE["records"]["blocks"]
SECOND_VERSION = Version(SECOND_HANDLE, SECOND_RECORD, SECOND)
THIRD = [SECOND[1], "One more paragraph ends the text of the third version here.", SECOND[3]]
THIRD_SOURCE = "\n\n".join(THIRD) + "\n"
# Two texts that are not in Unicode NFC. The Greek word has an omicron with the accent oxia,
# which is not in NFC. The letter `e` with a combining acute accent is possibly not in it.
OXIA = (
    "Aristotle uses the word \u03bb\u1f79\u03b3\u03bf\u03c2 in this part of the book for a reason."
)
DECOMPOSED = "The cafe\u0301 on the corner of the street is open for most of the day."
# Blocks that start with emphasis, and blocks that do not.
STARTS = [
    "- **Speed:** the tool reads a draft of this size in one second.",
    "- The second item of the list has *no* emphasis at its start.",
    "**In short.** The first paragraph starts with some words in strong emphasis here.",
    "*Note:* the next paragraph starts with a label in emphasis, and then it goes on.",
    "The last paragraph has *emphasis* after its start, and that is no fault of it.",
]
STARTS_SOURCE = f"{STARTS[0]}\n{STARTS[1]}\n\n{STARTS[2]}\n\n{STARTS[3]}\n\n{STARTS[4]}\n"
with_markdown(
    STARTS_SOURCE,
    STARTS,
    Shape(
        kinds={"p01": "item", "p02": "item"},
        levels={},
        spans={
            "p01": [marker(0, 1), inline("strong", 2, 12)],
            "p02": [marker(0, 1), inline("emph", 34, 38)],
            "p03": [inline("strong", 0, 13)],
            "p04": [inline("emph", 0, 7)],
            "p05": [inline("emph", 23, 33)],
        },
        others=[],
    ),
)
# Three blocks with words of the lexicon inside quotations and outside them.
QUOTED = [
    'The author says that "we delve into the tapestry" in his book, and we delve into it too.',
    "> We delve here.",
    "He calls it \u201crobust \u2192 work\u201d in a note of nine words or more.",
]
QUOTED_SOURCE = "\n\n".join(QUOTED) + "\n"
QUOTED_LEXICON: Json = {
    "base": {
        "schema": SCHEMA,
        "cls": {
            "stock": ["delve", "robust"],
            "grand-noun": ["tapestry"],
            "decor": ["\u2192", "\u201c", "\u201d"],
        },
    }
}
with_markdown(
    QUOTED_SOURCE,
    QUOTED,
    Shape(kinds={"p02": "quote"}, levels={}, spans={"p02": [marker(0, 1)]}, others=[]),
)
# A source with waivers. The first two waivers leave out a hit of a rule and three hits of a
# rule with a budget of 2, so that the two dashes of the second paragraph are in the budget.
# One waiver leaves out no hit, and four comments for the checker waive nothing.
WAIVER_INLINE = "<!-- baroco: allow STY-W02 because the comment is in the block -->"
WAIVED = [
    "We delve \u2014 in a title \u2014 into the question of the first part \u2014 and we go on.",
    "We delve into the question of the second part \u2014 and then \u2014 we stop.",
    f"A third paragraph {WAIVER_INLINE} with no fault of the rules of this lexicon here.",
]
WAIVER_COMMENTS = [
    "<!-- baroco: allow STY-W02 because the word is in a title -->",
    "<!-- baroco: allow STY-F01 because the dashes are in a title -->",
    "<!-- baroco: allow STY-F03\n     because no such character is here -->",
    "<!-- baroco: allow STY-X99 because no rule has this id -->",
    "<!-- baroco: allow -->",
    "<!-- baroco: allow STY-W02 because nothing follows -->",
]
WAIVED_SOURCE = (
    f"{WAIVER_COMMENTS[0]}\n{WAIVER_COMMENTS[1]}\n{WAIVED[0]}\n\n{WAIVED[1]}\n\n"
    f"{WAIVER_COMMENTS[2]}\n{WAIVER_COMMENTS[3]}\n{WAIVER_COMMENTS[4]}\n{WAIVED[2]}\n\n"
    f"{WAIVER_COMMENTS[5]}\n"
)
WAIVER_AT = len("A third paragraph ")
with_markdown(
    WAIVED_SOURCE,
    WAIVED,
    Shape(
        kinds={},
        levels={},
        spans={"p03": [inline("comment", WAIVER_AT, WAIVER_AT + len(WAIVER_INLINE))]},
        others=[("comment", text, "") for text in WAIVER_COMMENTS],
    ),
)
WAIVED_LEXICON: Json = {
    "base": {"schema": SCHEMA, "cls": {"stock": ["delve"], "em-dash": ["\u2014"]}}
}
WAIVED_DRAFT = Draft(WAIVED_SOURCE, WAIVED, {})
WAIVED_HANDLE = f"doc-{sha(WAIVED_SOURCE)[:4]}@v001"
WAIVED_RECORD = layers(WAIVED_SOURCE, WAIVED, {})[0]
# A text of more than 8 words with decorative characters, alone and inside a word.
DECOR = "\u201cYes\u201d \u2192 the reply doesn\u2019t \u2022 follow from the premise, at last."
DECOR_SPLITS: Splits = {"p01": {6: ("does", "n\u2019t")}}
DECOR_LEXICON = lexicon_of(decor=["\u2192", "\u201c", "\u201d", "\u2019", "\u2022"])
# A paragraph with a hit of each rule of the pack `estimative`.
ESTIMATES = (
    "Rain is likely tomorrow, and we judge this with high confidence. Snow is probable in the "
    "north, and it may fall early. It is almost certain that the roads close, but nothing "
    "here is certain."
)
ESTIMATES_LEXICON: Json = {
    "base": {
        "schema": SCHEMA,
        "cls": {
            "estimative-first": ["likely", ["very", "likely"], ["almost", "certain"]],
            "estimative-second": ["probable", ["nearly", "certain"]],
            "confidence": [["high", "confidence"], ["low", "confidence"]],
            "certainty": ["certain", "definitely"],
            "likelihood-vague": ["may", "might"],
        },
    }
}
# The second paragraph is nearly a copy of the first paragraph. The fourth paragraph has 13
# words of the third paragraph.
COPIES = [
    "The first premise states a general claim about every event.",
    "The first premise states a general claim about every cause.",
    (
        "A critic of the argument can grant its form and still deny its force, because the "
        "conclusion follows only if each premise is true in the same sense, and the writer has "
        "not shown this for the second premise at all."
    ),
    (
        "Later in the essay the writer returns to the point with a new example about causes "
        "and says again that the conclusion follows only if each premise is true in the same "
        "sense, which the example about causes does not settle."
    ),
]
COPIES_SOURCE = "\n\n".join(COPIES) + "\n"
# Two paragraphs with 12 sentences of 7 to 9 words: the rhythm is flat.
FLAT = [
    (
        "The first premise states a general claim. The second premise names a single case. "
        "The conclusion joins the two with care. Each step keeps the terms as given. "
        "No term changes its sense on the way. The form of the argument is valid."
    ),
    (
        "A critic can still doubt the first premise. Such a doubt needs a reason of its own. "
        "The reply must then defend the general claim. That defence is a separate piece of work. "
        "It does not touch the form at all. So the two questions stay apart in the end."
    ),
]
FLAT_SOURCE = "\n\n".join(FLAT) + "\n"
FLAT_HANDLE = f"doc-{sha(FLAT_SOURCE)[:4]}@v001"
# Three paragraphs with a hit of each rule that reads sentences.
SENTENCES = [
    "Not a bug. Not a feature. A design flaw. Why does this matter? Because it does.",
    "We need time. We need money. We need luck. We came; we saw; we left.",
    "First, we plan. Second, we build. Third, we test.",
]
SENTENCES_SOURCE = "\n\n".join(SENTENCES) + "\n"
SENTENCES_LEXICON: Json = {
    "base": {
        "schema": SCHEMA,
        "cls": {"denial": ["no", "not"], "ordinal": ["first", "second", "third"]},
    }
}
# STY-T09 reads the class `hype` before the class `filler`. In the two-paragraph document,
# the hit of the class `filler` is first, so a budget of 1 permits it.
ORDERED: Json = {
    "base": {
        "schema": SCHEMA,
        "cls": {"hype": ["naïve"], "filler": [["it", "does"]]},
        "rules": {"STY-T09": {"budget": {"limit": 1}}},
    }
}
TWO_DRAFT = Draft(TWO_SOURCE, TWO, TWO_SPLITS)
TWO_WORDS: Json = {
    f"{record['para']}.words": record for record in layers(TWO_SOURCE, TWO, TWO_SPLITS)[1]
}
# The record of the first paragraph is the record of another text, and the second paragraph
# has no record.
TWO_DAMAGED: Json = {"p01.words": words_record("p01", "It does follow.", {})}
WORKED_DRAFT = Draft(WORKED_EXAMPLE + "\n", [WORKED_EXAMPLE], {})
WORKED_HANDLE = f"doc-{sha(WORKED_EXAMPLE + chr(10))[:4]}@v001"
WORKED_BLOCKS, WORKED_RECORDS = layers(WORKED_EXAMPLE + "\n", [WORKED_EXAMPLE], {})
WORKED_WORDS: Json = {"p01.words": WORKED_RECORDS[0]}
# The words of the two-paragraph document, as the list of common words of a request.
TWO_COMMON = ["it", "does", "follow", "na\u00efve", "caf\u00e9"]
# A text with words that nobody classified, and with each kind of word that needs no
# decision: a common word, a word with a register, a member of a class, a compound of such
# words, a number and a word of one character.
AUDITED = [
    "Hume reads the well-known book of Zeno, and Hume is right in 1739.",
    "The supervenience-claim of x does delve into a non-book of 53 and Anselm.",
]
AUDITED_SOURCE = "\n\n".join(AUDITED) + "\n"
AUDITED_DRAFT = Draft(AUDITED_SOURCE, AUDITED, {})
AUDITED_HANDLE = f"doc-{sha(AUDITED_SOURCE)[:4]}@v001"
AUDITED_BLOCKS = layers(AUDITED_SOURCE, AUDITED, {})[0]
AUDITED_COMMON = [
    "a",
    "and",
    "book",
    "claim",
    "does",
    "in",
    "into",
    "is",
    "known",
    "of",
    "reads",
    "right",
    "the",
    "well",
]
AUDITED_LEXICON: Json = {
    "base": {"schema": SCHEMA, "cls": {"stock": ["delve", "non/ADJ"]}},
    "local": {"schema": SCHEMA, "cls": {}, "register": {"supervenience": "technical"}},
}
# A text for the audit with lemmas. The first paragraph has an annotation in the cases: the
# audit then reads `Zenos` as `zeno` and `delved` as `delve`, and it lists the verb `read`
# and the nouns `payment` and `leverage`. The verb `leveraged` and the noun `government`
# have a decision.
LEMMAS_AUDITED = [
    "Zenos read and delved. The payments leveraged the leverage of the government.",
    "We read the superveniences.",
]
LEMMAS_AUDITED_SOURCE = "\n\n".join(LEMMAS_AUDITED) + "\n"
LEMMAS_AUDITED_DRAFT = Draft(LEMMAS_AUDITED_SOURCE, LEMMAS_AUDITED, {})
LEMMAS_AUDITED_HANDLE = f"doc-{sha(LEMMAS_AUDITED_SOURCE)[:4]}@v001"
LEMMAS_AUDITED_COMMON = ["and", "the", "of", "we", "read", "government", "leverage", "leveraged"]
LEMMAS_AUDITED_LEXICON: Json = {
    "base": {"schema": SCHEMA, "cls": {"stock": ["delve", "leverage/VERB"]}},
    "local": {
        "schema": SCHEMA,
        "cls": {},
        "register": {"supervenience": "technical", "government": "plain"},
    },
}
# A text with one finding, and a log where this finding has a waiver.
QUIET_TEXT = "We delve into the question of what the argument shows in this part."
QUIET_SOURCE = QUIET_TEXT + "\n"
QUIET_DRAFT = Draft(QUIET_SOURCE, [QUIET_TEXT], {})
QUIET_HANDLE = f"doc-{sha(QUIET_SOURCE)[:4]}@v001"
QUIET_BLOCKS, QUIET_RECORDS = layers(QUIET_SOURCE, [QUIET_TEXT], {})
QUIET_WORDS: Json = {"p01.words": QUIET_RECORDS[0]}
QUIET_FOUND: list[Json] = doc_open(QUIET_SOURCE, None, [QUIET_TEXT], QUIET)["append"]
QUIET_DECIDED: list[Json] = [
    *QUIET_FOUND,
    finding_set(QUIET_FOUND[0]["id"], "waived", "text", "A term of the field.")["record"],
]
# A text with the right single quotation mark, the non-breaking hyphen and a capital letter
# outside ASCII. The lexicon writes its members as keys, so the first two match.
KEYED = "Here\u2019s the thing: a cutting\u2011edge ÉCOLE."
KEYED_SPLITS: Splits = {"p01": {0: ("Here", "\u2019s")}}
KEYED_LEXICON: Json = {
    "base": {
        "schema": SCHEMA,
        "cls": {
            "suspense": [["here", "'s", "the", "thing"]],
            "hype": ["cutting-edge"],
            "stock": ["école"],
        },
    }
}
TWO_HANDLE = "doc-56f3@v001"

# A draft for the annotations of the syntax layer. The second paragraph has a token of two
# words.
SYNTAX = ["It follows. So what?", "It doesn't follow."]
SYNTAX_DRAFT = Draft("\n\n".join(SYNTAX) + "\n", SYNTAX, {"p02": {1: ("does", "n't")}})
SYNTAX_LEXICON = lexicon_of(stock=["follows"])
SYNTAX_LOG: list[Json] = doc_open(
    SYNTAX_DRAFT.source, None, SYNTAX, SYNTAX_LEXICON, SYNTAX_DRAFT.splits
)["append"]
FINITE = "Mood=Ind|Tense=Pres|VerbForm=Fin"
MANY_DRAFT = Draft(MANY, [MANY], {})
# The second block of text is one code span: it has no word.
NO_WORDS = ["It follows.", "`x`"]
NO_WORDS_DRAFT = Draft("\n\n".join(NO_WORDS) + "\n", NO_WORDS, {})
with_markdown(
    NO_WORDS_DRAFT.source,
    NO_WORDS,
    Shape(kinds={}, levels={}, spans={"p02": [inline("code", 0, 3)]}, others=[]),
)


def row(  # noqa: PLR0913 - the columns of a row
    number: int,
    form: str,
    upos: str,
    head: int,
    deprel: str,
    *,
    lemma: str | None = None,
    feats: str = "_",
    misc: str = "_",
) -> str:
    """Return a row of a CoNLL-U text: the columns with a tab between each two of them.

    With no lemma, the lemma is the form in lower case.
    """
    columns = [str(number), form, lemma or form.lower(), upos, "_", feats, str(head), deprel]
    return "\t".join([*columns, "_", misc])


def conllu(*sentences: Sequence[str]) -> str:
    """Return a CoNLL-U text: the lines of each sentence, and a blank line between two sentences."""
    return "\n".join("".join(line + "\n" for line in sentence) for sentence in sentences)


FIRST_SENTENCE = [
    row(1, "It", "PRON", 2, "nsubj"),
    row(2, "follows", "VERB", 0, "root", lemma="follow", feats=FINITE),
    row(3, ".", "PUNCT", 2, "punct"),
]
SECOND_SENTENCE = [
    row(1, "So", "ADV", 2, "advmod"),
    row(2, "what", "PRON", 0, "root"),
    row(3, "?", "PUNCT", 2, "punct"),
]
ANNOTATED = conllu(FIRST_SENTENCE, SECOND_SENTENCE)
# The annotation of the second paragraph as a tool on another system writes it: with a
# comment, with a range line for the token of two words, with a carriage return before each
# line feed, and with blank lines at the end.
RANGED = (
    conllu(
        [
            "# text = It doesn't follow.",
            row(1, "It", "PRON", 4, "nsubj"),
            "2-3\tdoesn't\t_\t_\t_\t_\t_\t_\t_\t_",
            row(2, "does", "AUX", 4, "aux", lemma="do", feats=FINITE),
            row(3, "n't", "PART", 4, "advmod", lemma="not"),
            row(4, "follow", "VERB", 0, "root", feats="VerbForm=Inf"),
            row(5, ".", "PUNCT", 4, "punct"),
        ]
    ).replace("\n", "\r\n")
    + "\r\n\r\n"
)
# A verb with no feature, a word with the tag X, and a subtype that is not in the list.
REMARKED = conllu(
    [
        row(1, "It", "PRON", 2, "nsubj"),
        row(2, "follows", "VERB", 0, "root", lemma="follow"),
        row(3, ".", "PUNCT", 2, "punct"),
    ],
    [
        row(1, "So", "X", 2, "advmod"),
        row(2, "what", "PRON", 0, "root"),
        row(3, "?", "PUNCT", 2, "punct:end"),
    ],
)
REMARKED_FOUND: list[Json] = syntax_put(SYNTAX_DRAFT, "p01", "s1", REMARKED, SYNTAX_LOG)["append"]
REMARKED_LOG: list[Json] = [
    *SYNTAX_LOG,
    *REMARKED_FOUND,
    {
        "finding": next(item["id"] for item in REMARKED_FOUND if item["check"] == "SYN-FEAT"),
        "status": "waived",
        "blame": "text",
        "reason": "The features of this verb are not necessary.",
    },
]
# The token of two words has one row.
UNSPLIT = conllu(
    [
        row(1, "It", "PRON", 3, "nsubj"),
        row(2, "doesn't", "AUX", 3, "aux", lemma="do", feats=FINITE),
        row(3, "follow", "VERB", 0, "root", feats="VerbForm=Inf"),
        row(4, ".", "PUNCT", 3, "punct"),
    ]
)
# The first sentence has no root, and its verb has the relation of a root. In the second
# sentence, a head is no row, a tag is of the Penn Treebank, and a relation is of version 1
# of Universal Dependencies. An alternative has the word itself as its head.
NO_TREE = conllu(
    [
        row(1, "It", "PRON", 2, "nsubj"),
        row(2, "follows", "VERB", 1, "root", lemma="follow", feats=FINITE),
        row(3, ".", "PUNCT", 2, "punct"),
    ],
    [
        row(1, "So", "RB", 5, "advmod"),
        row(2, "what", "PRON", 0, "root", misc="Alt=2:obj:remote"),
        row(3, "?", "PUNCT", 2, "dobj"),
    ],
)
# The first version of the draft, with its annotations: the two paragraphs by the reader
# `s1`, and the second paragraph by the reader `parser`.
SYNTAX_VERSION = Version(
    f"doc-{sha(SYNTAX_DRAFT.source)[:4]}@v001",
    layers(SYNTAX_DRAFT.source, SYNTAX, SYNTAX_DRAFT.splits)[0],
    SYNTAX,
)
SYNTAX_STORED = {
    "s1": {"p01": ANNOTATED, "p02": syntax.conllu_file(RANGED)},
    "parser": {"p02": syntax.conllu_file(RANGED)},
}
# The next version: the first paragraph has new markup and the same words, the second
# paragraph has two more words, and a third paragraph is new.
SYNTAX_SECOND = ["It *follows*. So what?", "It doesn't follow at all.", "One more paragraph here."]
SYNTAX_SECOND_SOURCE = "\n\n".join(SYNTAX_SECOND) + "\n"
with_markdown(
    SYNTAX_SECOND_SOURCE,
    SYNTAX_SECOND,
    Shape(kinds={}, levels={}, spans={"p01": [inline("emph", 3, 12)]}, others=[]),
)
# The next version with the second paragraph only.
SYNTAX_SHORTER_SOURCE = SYNTAX[1] + "\n"


def revision(text: str, annotations: Json | None = None) -> Json:
    """Return a request of `doc_revise` for the first version of the draft of the syntax cases."""
    request: Json = {
        "schema": SCHEMA,
        "doc": SYNTAX_VERSION.handle,
        "source": SYNTAX_DRAFT.source,
        "blocks": SYNTAX_VERSION.record,
        "log": SYNTAX_LOG,
        "text": text,
        "lexicon": SYNTAX_LEXICON,
    }
    return request if annotations is None else request | {"syntax": annotations}


# An annotation of the first paragraph as one sentence, where the verb has no feature.
JOINED = conllu(
    [
        row(1, "It", "PRON", 2, "nsubj"),
        row(2, "follows", "VERB", 0, "root", lemma="follow"),
        row(3, ".", "PUNCT", 2, "punct"),
        row(4, "So", "ADV", 5, "advmod"),
        row(5, "what", "PRON", 2, "parataxis"),
        row(6, "?", "PUNCT", 2, "punct"),
    ]
)


# A lexicon for the members that need a lemma: the form `follow`, which is the lemma of
# `follows`, and the auxiliary `do`.
LEMMAS = lexicon_of(stock=["follow", "do/AUX"])


def layered(annotations: Json | None, **fields: Any) -> Json:  # noqa: ANN401
    """Return a request about the first version of the draft of the syntax cases.

    The request has the findings log of the version and the fields `fields`.
    With annotations, it has them in the field `syntax`.
    """
    request: Json = {
        "schema": SCHEMA,
        "source": SYNTAX_DRAFT.source,
        "blocks": SYNTAX_VERSION.record,
        "lexicon": SYNTAX_LEXICON,
        "log": SYNTAX_LOG,
        **fields,
    }
    return request if annotations is None else request | {"syntax": annotations}


# A draft for the rules that read the tree of an annotation, with an annotation of each
# paragraph. The first paragraph has "doing work" with a subject that is no person, a copula
# verb, and an adverb in -ly. The second one has "doing work" with a person as the subject,
# and three adverbs in -ly.
TREES = [
    "The distinction does a lot of work here. This result clearly represents a major advance.",
    "We do the hard work quickly, firmly and gladly.",
]
TREES_DRAFT = Draft("\n\n".join(TREES) + "\n", TREES, {})
TREES_STORED = {
    "s1": {
        "p01": conllu(
            [
                row(1, "The", "DET", 2, "det"),
                row(2, "distinction", "NOUN", 3, "nsubj"),
                row(3, "does", "VERB", 0, "root", lemma="do", feats=FINITE),
                row(4, "a", "DET", 5, "det"),
                row(5, "lot", "NOUN", 3, "obj"),
                row(6, "of", "ADP", 7, "case"),
                row(7, "work", "NOUN", 5, "nmod"),
                row(8, "here", "ADV", 3, "advmod"),
                row(9, ".", "PUNCT", 3, "punct"),
            ],
            [
                row(1, "This", "DET", 2, "det"),
                row(2, "result", "NOUN", 4, "nsubj"),
                row(3, "clearly", "ADV", 4, "advmod"),
                row(4, "represents", "VERB", 0, "root", lemma="represent", feats=FINITE),
                row(5, "a", "DET", 7, "det"),
                row(6, "major", "ADJ", 7, "amod"),
                row(7, "advance", "NOUN", 4, "obj"),
                row(8, ".", "PUNCT", 4, "punct"),
            ],
        ),
        "p02": conllu(
            [
                row(1, "We", "PRON", 2, "nsubj"),
                row(2, "do", "VERB", 0, "root", feats=FINITE),
                row(3, "the", "DET", 5, "det"),
                row(4, "hard", "ADJ", 5, "amod"),
                row(5, "work", "NOUN", 2, "obj"),
                row(6, "quickly", "ADV", 2, "advmod"),
                row(7, ",", "PUNCT", 8, "punct"),
                row(8, "firmly", "ADV", 6, "conj"),
                row(9, "and", "CCONJ", 10, "cc"),
                row(10, "gladly", "ADV", 6, "conj"),
                row(11, ".", "PUNCT", 2, "punct"),
            ]
        ),
    }
}
TREES_LEXICON = lexicon_of(
    **{
        "do": ["do", "does"],
        "not": ["not"],
        "person": ["we"],
        "copula-verb": ["mark", "represent"],
        "plain-ly": ["only"],
    }
)


# A paragraph of four sentences for the rules of triads, of trailing participles and of
# gerund fragments: two triads, a participle clause at the end of a sentence, and a fragment.
SHAPES_TEXT = (
    "The plan is fast, cheap and reliable. The team is small, young and keen. "
    "It ended, highlighting the key role of the rule. Leaving the question open."
)
SHAPES = [SHAPES_TEXT]
SHAPES_DRAFT = Draft(SHAPES_TEXT + "\n", SHAPES, {})


def triad_rows(subject: str, first: str, second: str, third: str) -> list[str]:
    """Return the rows of a sentence of the form `The plan is fast, cheap and reliable`."""
    return [
        row(1, "The", "DET", 2, "det"),
        row(2, subject, "NOUN", 4, "nsubj"),
        row(3, "is", "AUX", 4, "cop", lemma="be", feats=FINITE),
        row(4, first, "ADJ", 0, "root"),
        row(5, ",", "PUNCT", 6, "punct"),
        row(6, second, "ADJ", 4, "conj"),
        row(7, "and", "CCONJ", 8, "cc"),
        row(8, third, "ADJ", 4, "conj"),
        row(9, ".", "PUNCT", 4, "punct"),
    ]


PAST = "Mood=Ind|Tense=Past|VerbForm=Fin"
SHAPES_STORED = {
    "s1": {
        "p01": conllu(
            triad_rows("plan", "fast", "cheap", "reliable"),
            triad_rows("team", "small", "young", "keen"),
            [
                row(1, "It", "PRON", 2, "nsubj"),
                row(2, "ended", "VERB", 0, "root", lemma="end", feats=PAST),
                row(3, ",", "PUNCT", 4, "punct"),
                row(4, "highlighting", "VERB", 2, "advcl", lemma="highlight", feats="VerbForm=Ger"),
                row(5, "the", "DET", 7, "det"),
                row(6, "key", "ADJ", 7, "amod"),
                row(7, "role", "NOUN", 4, "obj"),
                row(8, "of", "ADP", 10, "case"),
                row(9, "the", "DET", 10, "det"),
                row(10, "rule", "NOUN", 7, "nmod"),
                row(11, ".", "PUNCT", 2, "punct"),
            ],
            [
                row(1, "Leaving", "VERB", 0, "root", lemma="leave", feats="VerbForm=Ger"),
                row(2, "the", "DET", 3, "det"),
                row(3, "question", "NOUN", 1, "obj"),
                row(4, "open", "ADJ", 1, "xcomp"),
                row(5, ".", "PUNCT", 1, "punct"),
            ],
        )
    }
}
SHAPES_LEXICON = lexicon_of(
    **{"significance-verb": ["highlighting"], "significance": ["key"], "vague": ["role"]}
)


def shapes(annotations: Json | None) -> Json:
    """Return a request of `style_check` for the draft of the rules of sentence shapes."""
    record, _ = layers(SHAPES_DRAFT.source, SHAPES, {})
    request: Json = {
        "schema": SCHEMA,
        "source": SHAPES_DRAFT.source,
        "blocks": record,
        "lexicon": SHAPES_LEXICON,
    }
    return request if annotations is None else request | {"syntax": annotations}


# A paragraph of four sentences for the first rules of the pack `clarity`: two passive
# clauses with no agent, an action noun as the subject of a light verb, and a late subject.
# No sentence of the draft has 35 words: the rule fixtures have such sentences.
CLEAR_TEXT = (
    "The first plan was approved. The long report was written. "
    "An investigation of the fire took place. "
    "After the long and hard debate on the reform of the tax, the court agreed."
)
# A second paragraph for the rules of noun stacks, of the dash and of the colon. The word
# `supervenience` is a declared term, so the first three nouns are no stack.
MARKS_TEXT = (
    "The mind supervenience base claim was clear \u2014 the tax reform plan failed. "
    "He had one goal: he wanted more."
)
CLEAR = [CLEAR_TEXT, MARKS_TEXT]
CLEAR_DRAFT = Draft("\n\n".join(CLEAR) + "\n", CLEAR, {})
PASSIVE_PART = "Tense=Past|VerbForm=Part|Voice=Pass"


def passive_rows(adjective: str, noun: str, verb: str, lemma: str) -> list[str]:
    """Return the rows of a sentence of the form `The first plan was approved`."""
    return [
        row(1, "The", "DET", 3, "det"),
        row(2, adjective, "ADJ", 3, "amod"),
        row(3, noun, "NOUN", 5, "nsubj:pass"),
        row(4, "was", "AUX", 5, "aux:pass", lemma="be", feats=PAST),
        row(5, verb, "VERB", 0, "root", lemma=lemma, feats=PASSIVE_PART),
        row(6, ".", "PUNCT", 5, "punct"),
    ]


CLEAR_STORED = {
    "s1": {
        "p01": conllu(
            passive_rows("first", "plan", "approved", "approve"),
            passive_rows("long", "report", "written", "write"),
            [
                row(1, "An", "DET", 2, "det", lemma="a"),
                row(2, "investigation", "NOUN", 6, "nsubj"),
                row(3, "of", "ADP", 5, "case"),
                row(4, "the", "DET", 5, "det"),
                row(5, "fire", "NOUN", 2, "nmod"),
                row(6, "took", "VERB", 0, "root", lemma="take", feats=PAST),
                row(7, "place", "NOUN", 6, "obj"),
                row(8, ".", "PUNCT", 6, "punct"),
            ],
            [
                row(1, "After", "ADP", 6, "case"),
                row(2, "the", "DET", 6, "det"),
                row(3, "long", "ADJ", 6, "amod"),
                row(4, "and", "CCONJ", 5, "cc"),
                row(5, "hard", "ADJ", 3, "conj"),
                row(6, "debate", "NOUN", 16, "obl"),
                row(7, "on", "ADP", 9, "case"),
                row(8, "the", "DET", 9, "det"),
                row(9, "reform", "NOUN", 6, "nmod"),
                row(10, "of", "ADP", 12, "case"),
                row(11, "the", "DET", 12, "det"),
                row(12, "tax", "NOUN", 9, "nmod"),
                row(13, ",", "PUNCT", 6, "punct"),
                row(14, "the", "DET", 15, "det"),
                row(15, "court", "NOUN", 16, "nsubj"),
                row(16, "agreed", "VERB", 0, "root", lemma="agree", feats=PAST),
                row(17, ".", "PUNCT", 16, "punct"),
            ],
        ),
        "p02": conllu(
            [
                row(1, "The", "DET", 5, "det"),
                row(2, "mind", "NOUN", 5, "compound"),
                row(3, "supervenience", "NOUN", 5, "compound"),
                row(4, "base", "NOUN", 5, "compound"),
                row(5, "claim", "NOUN", 7, "nsubj"),
                row(6, "was", "AUX", 7, "cop", lemma="be", feats=PAST),
                row(7, "clear", "ADJ", 0, "root"),
                row(8, "\u2014", "PUNCT", 13, "punct"),
                row(9, "the", "DET", 12, "det"),
                row(10, "tax", "NOUN", 12, "compound"),
                row(11, "reform", "NOUN", 12, "compound"),
                row(12, "plan", "NOUN", 13, "nsubj"),
                row(13, "failed", "VERB", 7, "parataxis", lemma="fail", feats=PAST),
                row(14, ".", "PUNCT", 7, "punct"),
            ],
            [
                row(1, "He", "PRON", 2, "nsubj"),
                row(2, "had", "VERB", 0, "root", lemma="have", feats=PAST),
                row(3, "one", "NUM", 4, "nummod"),
                row(4, "goal", "NOUN", 2, "obj"),
                row(5, ":", "PUNCT", 7, "punct"),
                row(6, "he", "PRON", 7, "nsubj"),
                row(7, "wanted", "VERB", 2, "parataxis", lemma="want", feats=PAST),
                row(8, "more", "ADJ", 7, "obj"),
                row(9, ".", "PUNCT", 2, "punct"),
            ],
        ),
    }
}
CLEAR_LEXICON: Json = {
    "base": {
        "schema": SCHEMA,
        "cls": {"nominal": ["investigation"], "light": ["take"], "be": ["was"]},
        "register": {"supervenience": "technical"},
    }
}
# The owner permits 1 passive clause for each 2 clauses, permits no action noun, and gives the
# rule of the late subject a budget in words.
CLEAR_SETTINGS: Json = CLEAR_LEXICON | {
    "house": {
        "schema": SCHEMA,
        "cls": {},
        "rules": {
            "STY-S10": {"budget": {"limit": 1, "per": 2, "unit": "clauses"}},
            "STY-S11": {"budget": {"limit": 0, "per": 10, "unit": "clauses"}},
            "STY-S13": {"budget": {"limit": 1, "per": 100, "unit": "words"}},
        },
    }
}


def clear(annotations: Json | None, lexicon: Json = CLEAR_LEXICON) -> Json:
    """Return a request of `style_check` for the draft of the first rules of clarity."""
    record, _ = layers(CLEAR_DRAFT.source, CLEAR, {})
    request: Json = {
        "schema": SCHEMA,
        "source": CLEAR_DRAFT.source,
        "blocks": record,
        "lexicon": lexicon,
    }
    return request if annotations is None else request | {"syntax": annotations}


# A paragraph of three sentences for the rules of clefts, of bare relative clauses and of
# short claims.
FRAMES_TEXT = "It is clear that the plan failed. The code that people write fails. This is crucial."
FRAMES = [FRAMES_TEXT]
FRAMES_DRAFT = Draft(FRAMES_TEXT + "\n", FRAMES, {})
FRAMES_STORED = {
    "s1": {
        "p01": conllu(
            [
                row(1, "It", "PRON", 3, "expl"),
                row(2, "is", "AUX", 3, "cop", lemma="be", feats=FINITE),
                row(3, "clear", "ADJ", 0, "root"),
                row(4, "that", "SCONJ", 7, "mark"),
                row(5, "the", "DET", 6, "det"),
                row(6, "plan", "NOUN", 7, "nsubj"),
                row(7, "failed", "VERB", 3, "csubj", lemma="fail", feats=PAST),
                row(8, ".", "PUNCT", 3, "punct"),
            ],
            [
                row(1, "The", "DET", 2, "det"),
                row(2, "code", "NOUN", 6, "nsubj"),
                row(3, "that", "PRON", 5, "obj"),
                row(4, "people", "NOUN", 5, "nsubj"),
                row(5, "write", "VERB", 2, "acl:relcl", feats=FINITE),
                row(6, "fails", "VERB", 0, "root", lemma="fail", feats=FINITE),
                row(7, ".", "PUNCT", 6, "punct"),
            ],
            [
                row(1, "This", "PRON", 3, "nsubj"),
                row(2, "is", "AUX", 3, "cop", lemma="be", feats=FINITE),
                row(3, "crucial", "ADJ", 0, "root"),
                row(4, ".", "PUNCT", 3, "punct"),
            ],
        )
    }
}
FRAMES_LEXICON = lexicon_of(significance=["crucial"], be=["is"])


def frames(annotations: Json | None) -> Json:
    """Return a request of `style_check` for the draft of the clefts and the short claims."""
    record, _ = layers(FRAMES_DRAFT.source, FRAMES, {})
    request: Json = {
        "schema": SCHEMA,
        "source": FRAMES_DRAFT.source,
        "blocks": record,
        "lexicon": FRAMES_LEXICON,
    }
    return request if annotations is None else request | {"syntax": annotations}


# Two paragraphs for the rules of inflated stakes and of vague attribution. The first
# sentence has a citation, so its passive is no vague attribution. The second paragraph has
# no annotation in the case: the rule of inflated stakes reads its words.
SOURCES = [
    (
        "The plan is widely seen as a crucial and lasting moment [@smith2020]. "
        "Experts say it plays a key role."
    ),
    "It plays a key role.",
]
SOURCES_DRAFT = Draft("\n\n".join(SOURCES) + "\n", SOURCES, {})
SOURCES_CITE = SOURCES[0].index("[@smith2020]")
with_markdown(
    SOURCES_DRAFT.source,
    SOURCES,
    Shape(
        kinds={},
        levels={},
        spans={"p01": [inline("cite", SOURCES_CITE, SOURCES_CITE + len("[@smith2020]"))]},
        others=[],
    ),
)
SOURCES_STORED = {
    "s1": {
        "p01": conllu(
            [
                row(1, "The", "DET", 2, "det"),
                row(2, "plan", "NOUN", 5, "nsubj:pass"),
                row(3, "is", "AUX", 5, "aux:pass", lemma="be", feats=FINITE),
                row(4, "widely", "ADV", 5, "advmod"),
                row(5, "seen", "VERB", 0, "root", lemma="see", feats=PASSIVE_PART),
                row(6, "as", "ADP", 11, "case"),
                row(7, "a", "DET", 11, "det"),
                row(8, "crucial", "ADJ", 11, "amod"),
                row(9, "and", "CCONJ", 10, "cc"),
                row(10, "lasting", "ADJ", 8, "conj"),
                row(11, "moment", "NOUN", 5, "obl"),
                row(12, ".", "PUNCT", 5, "punct"),
            ],
            [
                row(1, "Experts", "NOUN", 2, "nsubj", lemma="expert"),
                row(2, "say", "VERB", 0, "root", feats=FINITE),
                row(3, "it", "PRON", 4, "nsubj"),
                row(4, "plays", "VERB", 2, "ccomp", lemma="play", feats=FINITE),
                row(5, "a", "DET", 7, "det"),
                row(6, "key", "ADJ", 7, "amod"),
                row(7, "role", "NOUN", 4, "obj"),
                row(8, ".", "PUNCT", 2, "punct"),
            ],
        )
    }
}
SOURCES_LEXICON: Json = {
    "base": {
        "schema": SCHEMA,
        "cls": {
            "significance": ["crucial", "key"],
            "vague": ["role", "moment"],
            "weasel": [["experts", "say"]],
            "attribution": ["see"],
        },
    }
}


def sources(annotations: Json | None) -> Json:
    """Return a request of `style_check` for the draft of the stakes and the attributions."""
    record, _ = layers(SOURCES_DRAFT.source, SOURCES, {})
    request: Json = {
        "schema": SCHEMA,
        "source": SOURCES_DRAFT.source,
        "blocks": record,
        "lexicon": SOURCES_LEXICON,
    }
    return request if annotations is None else request | {"syntax": annotations}


# A sentence whose relative clause is bare with the head `fails` for the word `daily`. With
# the live alternative, the word is in the clause: the hit depends on the analysis.
DAILY = ["The code that people write daily fails."]
DAILY_DRAFT = Draft(DAILY[0] + "\n", DAILY, {})


def daily_rows(misc: str) -> str:
    """Return the annotation of the draft, with the column MISC of the word `daily`."""
    return conllu(
        [
            row(1, "The", "DET", 2, "det"),
            row(2, "code", "NOUN", 7, "nsubj"),
            row(3, "that", "PRON", 5, "obj"),
            row(4, "people", "NOUN", 5, "nsubj"),
            row(5, "write", "VERB", 2, "acl:relcl", feats=FINITE),
            row(6, "daily", "ADV", 7, "advmod", misc=misc),
            row(7, "fails", "VERB", 0, "root", lemma="fail", feats=FINITE),
            row(8, ".", "PUNCT", 7, "punct"),
        ]
    )


DAILY_LEXICON = lexicon_of()
# The alternatives of this annotation give no tree: the first makes a second root, the second
# has its head below its word, and the third gives the root a head.
NO_TREE_ALTS = conllu(
    [
        row(1, "The", "DET", 2, "det", misc="Alt=0:root:live"),
        row(2, "code", "NOUN", 7, "nsubj", misc="Alt=5:obj:remote"),
        row(3, "that", "PRON", 5, "obj"),
        row(4, "people", "NOUN", 5, "nsubj"),
        row(5, "write", "VERB", 2, "acl:relcl", feats=FINITE),
        row(6, "daily", "ADV", 7, "advmod"),
        row(7, "fails", "VERB", 0, "root", lemma="fail", feats=FINITE, misc="Alt=2:dep:live"),
        row(8, ".", "PUNCT", 7, "punct"),
    ]
)


def daily(annotation: str) -> Json:
    """Return a request of `style_check` for the draft with an annotation of its paragraph."""
    record, _ = layers(DAILY_DRAFT.source, DAILY, {})
    return {
        "schema": SCHEMA,
        "source": DAILY_DRAFT.source,
        "blocks": record,
        "lexicon": DAILY_LEXICON,
        "syntax": {"s1": {"p01": annotation}},
    }


LEMMAS_AUDITED_STORED = {
    "s1": {
        "p01": conllu(
            [
                row(1, "Zenos", "PROPN", 2, "nsubj", lemma="Zeno"),
                row(2, "read", "VERB", 0, "root", feats=PAST),
                row(3, "and", "CCONJ", 4, "cc"),
                row(4, "delved", "VERB", 2, "conj", lemma="delve", feats=PAST),
                row(5, ".", "PUNCT", 2, "punct"),
            ],
            [
                row(1, "The", "DET", 2, "det"),
                row(2, "payments", "NOUN", 3, "nsubj", lemma="payment"),
                row(3, "leveraged", "VERB", 0, "root", lemma="leverage", feats=PAST),
                row(4, "the", "DET", 5, "det"),
                row(5, "leverage", "NOUN", 3, "obj"),
                row(6, "of", "ADP", 8, "case"),
                row(7, "the", "DET", 8, "det"),
                row(8, "government", "NOUN", 5, "nmod"),
                row(9, ".", "PUNCT", 3, "punct"),
            ],
        )
    }
}


def lemmas_audit(annotations: Json | None) -> Json:
    """Return a request of `lexicon` for an audit of the draft for the audit with lemmas."""
    request: Json = {
        "schema": SCHEMA,
        "op": "audit",
        "doc": LEMMAS_AUDITED_HANDLE,
        "common": LEMMAS_AUDITED_COMMON,
        "lexicon": LEMMAS_AUDITED_LEXICON,
        "source": LEMMAS_AUDITED_SOURCE,
        "blocks": layers(LEMMAS_AUDITED_SOURCE, LEMMAS_AUDITED, {})[0],
    }
    return request if annotations is None else request | {"syntax": annotations}


def trees(annotations: Json | None) -> Json:
    """Return a request of `style_check` for the draft of the rules that read the tree."""
    record, _ = layers(TREES_DRAFT.source, TREES, {})
    request: Json = {
        "schema": SCHEMA,
        "source": TREES_DRAFT.source,
        "blocks": record,
        "lexicon": TREES_LEXICON,
    }
    return request if annotations is None else request | {"syntax": annotations}


# The annotations of two readers: `s1` gave a correct annotation of the first paragraph and
# an annotation of other words for the second one, and `parser` gave the second paragraph.
SYNTAX_PARTIAL = {
    "s1": {"p01": ANNOTATED, "p02": UNSPLIT},
    "parser": {"p02": syntax.conllu_file(RANGED)},
}


# The lexicon of the syntax cases with a member that a reader added to a class, and the same
# lexicon with a decision for the verb of the draft: the register of its lemma.
SYNTAX_ADDED: Json = SYNTAX_LEXICON | {
    "local": {
        "schema": SCHEMA,
        "cls": {"animate": ["argue", "lead/VERB"]},
        "added": {"animate": {"argue": "b1", "lead/VERB": "owner"}},
    }
}
SYNTAX_DECIDED: Json = SYNTAX_LEXICON | {
    "local": {"schema": SCHEMA, "cls": {}, "register": {"follow": "plain"}}
}


def status_request(annotations: Json | None = None) -> Json:
    """Return a request of `doc_status` for the first version of the draft of the syntax cases."""
    _, records = layers(SYNTAX_DRAFT.source, SYNTAX, SYNTAX_DRAFT.splits)
    request: Json = {
        "schema": SCHEMA,
        "doc": SYNTAX_VERSION.handle,
        "source": SYNTAX_DRAFT.source,
        "blocks": SYNTAX_VERSION.record,
        "lexicon": SYNTAX_LEXICON,
        "log": SYNTAX_LOG,
        "records": {f"{record['para']}.words": record for record in records},
    }
    return request if annotations is None else request | {"syntax": annotations}


# Spaces in the place of tabs, a head that is no number, an id that is no number, a range
# with no row for its last id, and features with no value.
NOT_CONLLU = conllu(
    [
        "1 It it PRON _ _ 2 nsubj _ _",
        "2\tfollows\tfollow\tVERB\t_\t_\troot\t0\t_\t_",
        "x\t.\t.\tPUNCT\t_\t_\t2\tpunct\t_\t_",
    ],
    [
        "1-2\tSo what\t_\t_\t_\t_\t_\t_\t_\t_",
        "1\tSo\tso\tADV\t_\tDegree\t0\troot\t_\t_",
    ],
)
SPACED = "\n".join(["1 It it PRON _ _ 0 root _ _"] * 12)


# The lexicon of the cases of `obligations`: no class, and the triggers document of the
# repository, which has the starting triggers of the specification, appendix B.
STARTING: Json = lexicon_of() | {
    "triggers": json.loads(
        (GOLDEN.parents[1] / "lexicon" / "triggers.json").read_text(encoding="utf-8")
    )
}
# A draft with a trigger of each kind, with triggers of more than one form, and with narrow
# forms.
UPTAKE = [
    (
        "Smith argues that the mind is a machine. On Smith's account, it follows that thought "
        "is computation."
    ),
    (
        "Of course, this view has critics. I will argue below that they are right, as noted "
        "above. Is that so?"
    ),
]
UPTAKE_DRAFT = Draft("\n\n".join(UPTAKE) + "\n", UPTAKE, {"p01": {10: ("Smith", "'s")}})
# A draft for the obligations that rest on a syntax annotation: the heads of five clauses,
# and the narrow forms `that`, `one` and `before`.
CLAUSES = ["We know that it holds. Recall that one fails before it ends."]
CLAUSES_DRAFT = Draft(CLAUSES[0] + "\n", CLAUSES, {})
IMPERATIVE = "Mood=Imp|VerbForm=Fin"


def clause_rows(first_that: str) -> str:
    """Return the annotation of the draft of the clauses, with a tag for its first `that`."""
    return conllu(
        [
            row(1, "We", "PRON", 2, "nsubj"),
            row(2, "know", "VERB", 0, "root", feats=FINITE),
            row(3, "that", first_that, 5, "mark" if first_that == "SCONJ" else "nsubj"),
            row(4, "it", "PRON", 5, "nsubj" if first_that == "SCONJ" else "obj"),
            row(5, "holds", "VERB", 2, "ccomp", lemma="hold", feats=FINITE),
            row(6, ".", "PUNCT", 2, "punct"),
        ],
        [
            row(1, "Recall", "VERB", 0, "root", feats=IMPERATIVE),
            row(2, "that", "SCONJ", 4, "mark"),
            row(3, "one", "PRON", 4, "nsubj"),
            row(4, "fails", "VERB", 1, "ccomp", lemma="fail", feats=FINITE),
            row(5, "before", "SCONJ", 7, "mark"),
            row(6, "it", "PRON", 7, "nsubj"),
            row(7, "ends", "VERB", 4, "advcl", lemma="end", feats=FINITE),
            row(8, ".", "PUNCT", 1, "punct"),
        ],
    )


CLAUSES_CHANGED_DRAFT = Draft(
    CLAUSES[0].replace("ends", "stops") + "\n", [CLAUSES[0].replace("ends", "stops")], {}
)
QUOTED_DRAFT = Draft(QUOTED_SOURCE, QUOTED, {})
# The readers and the readings of the cases of `reading_put`.
B1: Json = {"id": "b1", "role": "blind", "independence": "fresh", "saw": ["text", "words"]}
FORCE_NAMES = (
    '"assert", "suppose", "define", "stipulate", "question", "direct", "promise", "recall", '
    '"concede", "deny", "report", "exemplify", "quote", "meta" or "aside"'
)


def place_at(start: int, stop: int, para: str = "p01") -> Json:
    """Return a place: some words of a paragraph."""
    return {"para": para, "span": [start, stop]}


def unit_at(name: str, start: int, stop: int, para: str = "p01", **more: Any) -> Json:  # noqa: ANN401
    """Return a unit that the author asserts in the root context, with the fields `more`."""
    unit = {"id": name, "para": para, "span": [start, stop], "force": "assert"}
    return unit | {"holder": "author", "ctx": "root"} | more


# A draft with modal words and quantifiers, some of them of two words. The reader `b1` takes
# `must` as a duty, and the reader `b2` takes it as a conclusion from what is known. The four
# of them in the first sentence are scope-bearing items: the reader `b1` gives them the order
# of the text, and for the reader `b2` the word `must` has the widest scope.
MODAL = ["A few rules must change, and almost all of us have to agree. Few do."]
MODAL_DRAFT = Draft(MODAL[0] + "\n", MODAL, {})
MODAL_READING: Json = {
    "reader": {"id": "b1", "role": "blind", "independence": "fresh", "saw": ["text", "words"]},
    "units": [
        {"id": "u1", "para": "p01", "span": [0, 5], "force": "assert", "holder": "author"}
        | {"ctx": "root"},
        {"id": "u2", "para": "p01", "span": [7, 14], "force": "assert", "holder": "author"}
        | {"ctx": "root"},
        {"id": "u3", "para": "p01", "span": [15, 17], "force": "assert", "holder": "author"}
        | {"ctx": "root"},
    ],
    "answers": {
        "O:p01:SCOPE:0": {"order": [0, 3, 7, 11]},
        "O:p01:QUANT:0": {"force": "some", "domain": " rules "},
        "O:p01:MODAL:3": {"modality": "deontic"},
        "O:p01:QUANT:7": {
            "force": "most",
            "domain": "the people of the group",
            "alts": [{"force": "all", "domain": "the people of the group", "status": "remote"}],
        },
        "O:p01:MODAL:11": {"modality": "deontic"},
        "O:p01:QUANT:15": {"na": "other-sense"},
    },
}
MODAL_SECOND: Json = MODAL_READING | {
    "reader": MODAL_READING["reader"] | {"id": "b2"},
    "answers": MODAL_READING["answers"]
    | {
        "O:p01:SCOPE:0": {"order": [3, 0, 7, 11]},
        "O:p01:MODAL:3": {"modality": "epistemic"},
        "O:p01:QUANT:0": {"force": "all", "domain": "laws"},
    },
}


# A draft with denials. In the first paragraph, three negations have a correction form after
# them: `but` and a dash in their sentences, and `Rather` at the start of the next sentence.
# The second paragraph has correction forms with no negation before them, and a negation with
# no correction form after it. The reader `b1` finds the denied claim of the first denial in
# the first sentence, and no unit that puts forward the claim of the second one.
DENIALS = [
    (
        "Critics say that the mind is a machine. It is not a machine, but a process. It "
        "doesn\u2019t compute \u2014 it grows. The claim is not new. Rather, it is old."
    ),
    "Instead, we ask what is so; the answer is never short.",
]
DENIALS_DRAFT = Draft("\n\n".join(DENIALS) + "\n", DENIALS, {"p01": {20: ("does", "n\u2019t")}})
DENIALS_HANDLE = f"doc-{sha(DENIALS_DRAFT.source)[:4]}@v001"
DENIALS_READING: Json = {
    "reader": {"id": "b1", "role": "blind", "independence": "fresh", "saw": ["text", "words"]},
    "units": [
        unit_at("u1", 0, 8, force="report", holder="critics", endorse="no"),
        unit_at("u2", 9, 18),
        unit_at("u3", 19, 26),
    ],
    "answers": {
        "O:p01:NEGC:11": {"claim": "u1"},
        "O:p01:NEGC:21": {"claim": None, "alts": [{"claim": "u1", "status": "live"}]},
        "O:p01:NEGC:30": {"na": "other-sense"},
    },
}


# A draft with two technical terms. The term `supervenience` is in the first paragraph and in
# the third one. The term `premise` is in the second paragraph as the form `premises`, which
# is no word of the lexicon: only the lemma of a syntax annotation names the term there. The
# reader `b1` finds the definition of the first term in the first sentence, and takes the
# second term as background or, as a live alternative, as defined in the second paragraph.
TERMS = [
    "Supervenience is a relation.",
    "The premises are two.",
    "So supervenience holds, and each premise is true.",
]
TERMS_DRAFT = Draft("\n\n".join(TERMS) + "\n", TERMS, {})
TERMS_HANDLE = f"doc-{sha(TERMS_DRAFT.source)[:4]}@v001"
TERMS_LEXICON: Json = STARTING | {
    "local": {
        "schema": SCHEMA,
        "cls": {},
        "register": {"supervenience": "technical", "premise": "technical", "smith": "proper"},
    }
}
TERMS_ROWS = conllu(
    [
        row(1, "The", "DET", 2, "det", lemma="the"),
        row(2, "premises", "NOUN", 4, "nsubj", lemma="premise", feats="Number=Plur"),
        row(3, "are", "AUX", 4, "cop", lemma="be", feats=FINITE),
        row(4, "two", "NUM", 0, "root"),
        row(5, ".", "PUNCT", 4, "punct"),
    ]
)
# The lexicon of that draft with two senses of the term `supervenience`: each use of the
# term then raises a question. The reader `b1` gives a sense to each use.
SENSES_LEXICON: Json = TERMS_LEXICON | {
    "local": TERMS_LEXICON["local"] | {"sense": {"supervenience": ["strong", "weak"]}}
}
SENSES_READING: Json = {
    "reader": {"id": "b1", "role": "blind", "independence": "fresh", "saw": ["text", "words"]},
    "units": [unit_at("u1", 0, 4, force="define"), unit_at("u3", 1, 3, "p03")],
    "answers": {
        "O:p01:TERM:0": {
            "type": "sense",
            "sense": "strong",
            "alts": [{"type": "defined", "unit": "u1", "status": "remote"}],
        },
        "O:p03:TERM:1": {"type": "sense", "sense": "weak"},
        "O:p03:TERM:6": {"type": "background"},
    },
}
TERMS_READING: Json = {
    "reader": {"id": "b1", "role": "blind", "independence": "fresh", "saw": ["text", "words"]},
    "units": [
        unit_at("u1", 0, 4, force="define"),
        unit_at("u2", 0, 4, "p02"),
        unit_at("u3", 1, 3, "p03"),
        unit_at("u4", 5, 9, "p03"),
    ],
    "answers": {
        "O:p01:TERM:0": {"type": "defined", "unit": "u1"},
        "O:p03:TERM:6": {
            "type": "background",
            "alts": [{"type": "defined", "unit": "u2", "status": "live"}],
        },
    },
}


# A draft with plural subjects. The first one is bare, the second one has a determiner, and
# the third one has a quantifier.
PLURALS = ["Critics doubt this. The critics are wrong, and few readers agree."]
PLURALS_DRAFT = Draft(PLURALS[0] + "\n", PLURALS, {})
PLURAL = "Number=Plur"
PLURALS_ROWS = conllu(
    [
        row(1, "Critics", "NOUN", 2, "nsubj", lemma="critic", feats=PLURAL),
        row(2, "doubt", "VERB", 0, "root", feats=FINITE),
        row(3, "this", "PRON", 2, "obj"),
        row(4, ".", "PUNCT", 2, "punct"),
    ],
    [
        row(1, "The", "DET", 2, "det", lemma="the"),
        row(2, "critics", "NOUN", 4, "nsubj", lemma="critic", feats=PLURAL),
        row(3, "are", "AUX", 4, "cop", lemma="be", feats=FINITE),
        row(4, "wrong", "ADJ", 0, "root"),
        row(5, ",", "PUNCT", 9, "punct"),
        row(6, "and", "CCONJ", 9, "cc"),
        row(7, "few", "ADJ", 8, "amod"),
        row(8, "readers", "NOUN", 9, "nsubj", lemma="reader", feats=PLURAL),
        row(9, "agree", "VERB", 4, "conj", feats=FINITE),
        row(10, ".", "PUNCT", 4, "punct"),
    ],
)


# The reading of the worked example by the reader `b1`: the layers L3 and L4 of appendix C.
WORKED_UNITS = [
    unit_at("u1", 0, 5),
    unit_at("u2", 7, 14),
    unit_at("u3", 15, 26),
    unit_at("u4", 28, 33),
]
WORKED_CHAINS: list[Json] = [
    {
        "id": "e1",
        "label": "the first cause",
        "kind": "abstract",
        "mentions": [place_at(16, 17), place_at(21, 22)],
    }
]
# The orders of scope are those of the specification, appendix C: in the first sentence the
# reader gives the order of the words, and the other order as a live alternative.
WORKED_ANSWERS: Json = {
    "O:p01:SCOPE:0": {
        "order": [0, 3],
        "alts": [
            {"order": [3, 0], "status": "live", "why": "the next sentence needs this reading"}
        ],
    },
    "O:p01:QUANT:0": {"force": "all", "domain": "events"},
    "O:p01:CONN:6": {"type": "inference", "from": ["u1"], "to": "u2", "mode": "deductive"},
    "O:p01:SCOPE:6": {"order": [9, 12], "alts": [{"order": [12, 9], "status": "remote"}]},
    "O:p01:QUANT:12": {"force": "all", "domain": "events"},
    "O:p01:CONN:15": {
        "type": "condition",
        "from": [place_at(16, 20)],
        "to": place_at(21, 26),
    },
    "O:p01:SCOPE:15": {"order": [15, 16, 18, 24]},
    "O:p01:QUANT:18": {"force": "all", "domain": "events"},
    "O:p01:REF:21": {"type": "bound", "ante": place_at(16, 17)},
    "O:p01:CONN:27": {
        "type": "inference",
        "from": ["u2", "u3"],
        "to": "u4",
        "mode": "deductive",
    },
    "O:p01:SCOPE:27": {"order": [28, 31]},
}
WORKED_GIST: Json = {"thesis": "u4", "supports": ["u1", "u3"], "unargued": ["u1", "u3"]}
# The argument map of the worked example (the specification, appendix C): the connective `So`
# signals the first step, and the connective `Therefore` signals the second one. The first
# proposition has no kind in the call.
WORKED_MAP: Json = {
    "props": {
        "P1": {"gloss": "Each event has some cause."},
        "C1": {"gloss": "One thing caused each event.", "kind": "claim"},
        "P2": {
            "gloss": " The thing that caused each event was before each other thing. ",
            "kind": "claim",
        },
        "C2": {"gloss": "One thing was before each other thing.", "kind": "claim"},
    },
    "steps": [
        {
            "id": "s2",
            "prems": ["C1", "P2"],
            "concl": "C2",
            "mode": "deductive",
            "marker": "O:p01:CONN:27",
            "ctx": "root",
        },
        {
            "id": "s1",
            "prems": ["P1"],
            "concl": "C1",
            "mode": "deductive",
            "marker": "O:p01:CONN:6",
            "ctx": "root",
        },
    ],
    "attacks": [],
    "thesis": "C2",
}
# The units of the worked example, each with the proposition that it expresses.
WORKED_MAP_UNITS: list[Json] = [
    unit | {"props": [prop]}
    for unit, prop in zip(WORKED_UNITS, ["P1", "C1", "P2", "C2"], strict=True)
]
# A second part of the map: a definition, a step that the text does not signal, and an attack
# of this step on a premise of the second step. No step argues for this premise.
WORKED_MAP_MORE: Json = {
    "props": {"D1": {"gloss": "An event is a change.", "kind": "definition"}},
    "steps": [
        {
            "id": "s3",
            "prems": ["D1"],
            "concl": "P1",
            "mode": "defeasible",
            "marker": None,
            "ctx": "root",
        }
    ],
    "attacks": [{"id": "a1", "src": "s3", "tgt": "s2", "how": "undermine", "on": "P2"}],
}
# The forms of the worked example (the specification, appendix C). The first proposition has
# a second form that is live. The lexical map of each form has its words in the unit that
# expresses the proposition.
WORKED_SIGNATURE: Json = {
    "preds": {
        "Event": {"arity": 1, "say": "{0} is an event"},
        "Causes": {"arity": 2, "say": " {0} caused {1} "},
        "Before": {"arity": 2, "say": "{0} existed before {1}"},
    },
    "consts": {},
}
# Two modalities: what the author knows, with the frame condition `S5`, and what can be so,
# with no frame condition. A template has spaces around it, which a stored reading does not
# keep.
MODALS: Json = {
    "know": {
        "frame": "S5",
        "box": "the author knows that {0}",
        "dia": " for all that the author knows, {0} ",
    },
    "may": {"frame": "K", "box": "it must be that {0}", "dia": "it may be that {0}"},
}
WORKED_FORMS: Json = {
    "sig": WORKED_SIGNATURE,
    "props": {
        "P1": {
            "form": " all e. Event(e) -> ex c. Causes(c, e) ",
            "alts": [
                {
                    "form": "ex c. all e. Event(e) -> Causes(c, e)",
                    "status": "live",
                    "why": "the next sentence needs this reading",
                }
            ],
            "liberties": ["tense-dropped"],
            "lex": [
                {"sym": "Event", "para": "p01", "span": [1, 2]},
                {"sym": "Causes", "para": "p01", "span": [2, 5]},
            ],
        },
        "C1": {
            "form": "ex c. all e. Event(e) -> Causes(c, e)",
            "liberties": ["tense-dropped"],
            "lex": [
                {"sym": "Causes", "para": "p01", "span": [11, 12]},
                {"sym": "Event", "para": "p01", "span": [13, 14]},
            ],
        },
        "P2": {
            "form": "all c. (all e. Event(e) -> Causes(c, e)) -> all y. y != c -> Before(c, y)",
            "liberties": ["tense-dropped", "donkey-as-universal", "conditional-as-material"],
            "lex": [
                {"sym": "Causes", "para": "p01", "span": [17, 18]},
                {"sym": "Event", "para": "p01", "span": [19, 20]},
                {"sym": "Before", "para": "p01", "span": [22, 24]},
            ],
        },
        "C2": {
            "form": "ex x. all y. y != x -> Before(x, y)",
            "liberties": ["tense-dropped"],
            "lex": [{"sym": "Before", "para": "p01", "span": [29, 31]}],
        },
    },
}
WORKED_READING: Json = {
    "reader": B1,
    "chains": WORKED_CHAINS,
    "units": WORKED_UNITS,
    "answers": WORKED_ANSWERS,
    "gist": WORKED_GIST,
}
# The same reading with values that mean "absent": the record has none of them.
WORKED_WITH_ABSENT: Json = {
    "reader": B1,
    "chains": None,
    "units": [unit | {"endorse": None} for unit in WORKED_UNITS],
    "answers": WORKED_ANSWERS
    | {
        "O:p01:REF:21": {
            "type": "bound",
            "ante": place_at(16, 17),
            "cataphoric": False,
            "alts": [],
        },
        "O:p01:CONN:6": {
            "type": "inference",
            "from": ["u1"],
            "to": "u2",
            "mode": "deductive",
            "alts": [
                {"type": "explanation", "from": ["u1"], "to": "u2", "status": "remote", "why": None}
            ],
        },
    },
    "gist": None,
    "remove": None,
}
# A reading of the draft with a trigger of each kind: an answer of each form.
UPTAKE_READING: Json = {
    "reader": {
        "id": "a1",
        "role": "author",
        "independence": "shared",
        "saw": ["text", "words", "intent"],
    },
    "chains": [
        {
            "id": "v1",
            "label": "the view of Smith",
            "kind": "claim",
            "mentions": [place_at(3, 8), place_at(3, 5, "p02")],
        },
        {"id": "k1", "label": "the critics", "kind": "group", "mentions": [place_at(6, 7, "p02")]},
    ],
    "units": [
        unit_at("a1", 0, 8, force="report", holder="smith", endorse="neutral"),
        unit_at("a2", 9, 20, force="report", holder="smith", endorse="neutral"),
        unit_at("c1", 0, 7, "p02"),
        unit_at("c2", 8, 20, "p02", force="promise"),
        unit_at("c3", 21, 24, "p02", force="question"),
    ],
    "answers": {
        "O:p01:ATTR:1": {"holder": "smith", "extent": place_at(2, 8), "endorse": "neutral"},
        "O:p01:ATTR:9": {"holder": "smith", "extent": place_at(14, 20), "endorse": "neutral"},
        "O:p01:REF:14": {"type": "expletive"},
        "O:p01:CONN:14": {"type": "inference", "from": ["a1"], "to": "a2", "mode": "deductive"},
        "O:p02:STANCE:0": {"support": []},
        "O:p02:REF:3": {
            "type": "chain",
            "chain": "v1",
            "alts": [
                {
                    "type": "discourse",
                    "range": place_at(9, 20),
                    "status": "live",
                    "why": "the sentence before",
                }
            ],
        },
        "O:p02:PROM:8": {"gloss": "an argument that the critics are right", "delivered": "outside"},
        "O:p02:PROM:11": {"gloss": "the same argument", "delivered": None},
        "O:p02:REF:13": {"type": "chain", "chain": "k1"},
        "O:p02:BACK:17": {"target": "c1"},
        "O:p02:BACK:19": {"target": place_at(0, 8)},
        "O:p02:QUEST:21": {"type": "open", "answer": None},
        "O:p02:CONN:23": {"type": "none"},
    },
    "gist": {"thesis": "c2", "supports": [], "unargued": ["c1"]},
}
# A map for the reading of that draft by the author. The connective of the first paragraph
# signals the first step, and the text does not signal the second step.
UPTAKE_MAP: Json = {
    "props": {
        "S1": {"gloss": "The mind is a machine."},
        "S2": {"gloss": "Thought is computation."},
        "T1": {"gloss": "The critics are right.", "kind": "value"},
    },
    "steps": [
        {
            "id": "s1",
            "prems": ["S1"],
            "concl": "S2",
            "mode": "deductive",
            "marker": "O:p01:CONN:14",
            "ctx": "root",
        },
        {
            "id": "s2",
            "prems": ["S2"],
            "concl": "T1",
            "mode": "defeasible",
            "marker": None,
            "ctx": "root",
        },
    ],
    "attacks": [{"id": "k9", "src": "s2", "tgt": "s1", "how": "rebut"}],
    "thesis": "T1",
}
# The first version of the draft with a trigger of each kind, and two revisions of it: one
# with another text of the second paragraph, and one without the first paragraph.
UPTAKE_SPLITS: Splits = {"p01": {10: ("Smith", "'s")}}
UPTAKE_VERSION = Version(
    f"doc-{sha(UPTAKE_DRAFT.source)[:4]}@v001",
    layers(UPTAKE_DRAFT.source, UPTAKE, UPTAKE_SPLITS)[0],
    UPTAKE,
)
# The source of that draft with a waiver of the rule `STY-S03` for its second paragraph.
UPTAKE_WAIVER = "<!-- baroco: allow STY-S03 because the question is a quotation -->"
UPTAKE_WAIVED_SOURCE = f"{UPTAKE[0]}\n\n{UPTAKE_WAIVER}\n{UPTAKE[1]}\n"
with_markdown(
    UPTAKE_WAIVED_SOURCE,
    UPTAKE,
    Shape(kinds={}, levels={}, spans={}, others=[("comment", UPTAKE_WAIVER, "")]),
)
UPTAKE_WAIVED_DRAFT = Draft(UPTAKE_WAIVED_SOURCE, UPTAKE, UPTAKE_SPLITS)
UPTAKE_CHANGED = [UPTAKE[0], UPTAKE[1].replace("has critics", "has few critics")]
UPTAKE_SHORTER = [UPTAKE[1]]


def uptake_revision(paras: Sequence[str], readings: Json) -> Json:
    """Return a request of `doc_revise` for the first version of that draft, with readings."""
    return {
        "schema": SCHEMA,
        "doc": UPTAKE_VERSION.handle,
        "source": UPTAKE_DRAFT.source,
        "blocks": UPTAKE_VERSION.record,
        "text": "\n\n".join(paras) + "\n",
        "lexicon": STARTING,
        "readings": readings,
    }


# The reading of that draft by a blind reader. It does not agree with the reading of the author
# in each place: the second sentence is a claim of the author, the author endorses the view of
# Smith, the word `this` is the second sentence, and the question is rhetorical.
UPTAKE_BLIND: Json = {
    "reader": B1,
    "chains": [
        {"id": "k1", "label": "the critics", "kind": "group", "mentions": [place_at(6, 7, "p02")]}
    ],
    "units": [
        unit_at("u1", 0, 8, force="report", holder="smith", endorse="yes"),
        unit_at("u2", 9, 20),
        unit_at("u3", 0, 7, "p02"),
        unit_at("u4", 8, 20, "p02", force="promise"),
        unit_at("u5", 21, 24, "p02", force="question"),
    ],
    "answers": {
        "O:p01:ATTR:1": {"holder": "smith", "extent": place_at(2, 8), "endorse": "yes"},
        "O:p01:ATTR:9": {"holder": "smith", "extent": place_at(14, 17), "endorse": "neutral"},
        "O:p01:REF:14": {"type": "expletive"},
        "O:p01:CONN:14": {"type": "inference", "from": ["u1"], "to": "u2", "mode": "defeasible"},
        "O:p02:STANCE:0": {"support": ["u2"]},
        "O:p02:REF:3": {"type": "discourse", "range": place_at(9, 20)},
        "O:p02:PROM:8": {"gloss": "an argument for the critics", "delivered": None},
        "O:p02:PROM:11": {"gloss": "the same argument", "delivered": None},
        "O:p02:REF:13": {"type": "chain", "chain": "k1"},
        "O:p02:BACK:17": {"target": "u3"},
        "O:p02:BACK:19": {"target": None},
        "O:p02:QUEST:21": {"type": "rhetorical", "asserts": "u4"},
        "O:p02:CONN:23": {"type": "none"},
    },
    "gist": {"thesis": "u2", "supports": ["u1"], "unargued": []},
}
# The intent sheet of the author of that draft: places in the two paragraphs, a referent with
# its antecedent in the other paragraph, and an opponent.
UPTAKE_SHEET: Json = {
    "thesis": {
        "gloss": "The critics of the view of Smith are right.",
        "at": place_at(8, 16, "p02"),
    },
    "claims": [
        {"id": "s1", "gloss": "For Smith, the mind is a machine.", "at": place_at(0, 8)},
        {"gloss": "For Smith, thought is computation.", "supported_by": ["s1"]},
    ],
    "referents": {"O:p02:REF:13": place_at(6, 7, "p02"), "O:p02:REF:3": place_at(3, 8)},
    "opponents": [{"id": "smith", "paras": ["p01"]}],
    "terms": {"machine": "a thing that computes"},
}


def uptake_request(readings: Json, **fields: Any) -> Json:  # noqa: ANN401
    """Return a request about the first version of that draft, with readings.

    The request has the record of the words of each paragraph, and the fields `fields`.
    """
    _, records = layers(UPTAKE_DRAFT.source, UPTAKE, UPTAKE_SPLITS)
    return {
        "schema": SCHEMA,
        "doc": UPTAKE_VERSION.handle,
        "source": UPTAKE_DRAFT.source,
        "blocks": UPTAKE_VERSION.record,
        "lexicon": STARTING,
        "readings": readings,
        **fields,
    } | (
        {"records": {f"{record['para']}.words": record for record in records}} if not fields else {}
    )


CLAUSES_VERSION = Version(
    f"doc-{sha(CLAUSES_DRAFT.source)[:4]}@v001",
    layers(CLAUSES_DRAFT.source, CLAUSES, {})[0],
    CLAUSES,
)


# A draft for the blind packet: a heading, a paragraph with triggers, a paragraph with a
# comment of the author between the two words of a trigger, and a list item.
PACKET_COMMENT = "<!-- the author means the first argument -->"
PACKET = [
    "# The first cause",
    "It follows. So what?",
    f"The claim holds, as {PACKET_COMMENT} noted above. Of course it does.",
    "- One more point.",
]
PACKET_SOURCE = "\n\n".join(PACKET) + "\n"
with_markdown(
    PACKET_SOURCE,
    PACKET,
    Shape(
        kinds={"p01": "heading", "p04": "item"},
        levels={"p01": 1},
        spans={
            "p01": [marker(0, 1)],
            "p03": [
                inline(
                    "comment",
                    len("The claim holds, as "),
                    len("The claim holds, as ") + len(PACKET_COMMENT),
                )
            ],
            "p04": [marker(0, 1)],
        },
        others=[],
    ),
)
PACKET_DRAFT = Draft(PACKET_SOURCE, PACKET, {})
# The annotations of the draft: the second block by two readers. The annotation of the reader
# `s1` has a comment, a column that the checks do not read, and an alternative.
PACKET_ROWS = conllu(
    [
        "# the reader thinks that the author means the proof",
        row(1, "It", "PRON", 2, "nsubj", misc="SpaceAfter=No"),
        row(2, "follows", "VERB", 0, "root", lemma="follow", feats=FINITE).replace(
            "\t_\tMood", "\tVBZ\tMood"
        ),
        row(3, ".", "PUNCT", 2, "punct"),
    ],
    [
        row(1, "So", "ADV", 2, "advmod", misc="Alt=0:root:remote|Note=x"),
        row(2, "what", "PRON", 0, "root"),
        row(3, "?", "PUNCT", 2, "punct"),
    ],
)
PACKET_LAYER = {"s1": {"p02": PACKET_ROWS}, "t9": {"p02": ANNOTATED}}
# The records of the readers of a version: the drafting session and a blind reader.
A1: Json = {"id": "a1", "role": "author", "independence": "shared", "saw": ["intent", "text"]}
PACKET_READERS: Json = {"a1": A1, "b1": B1}
# A draft of four paragraphs of 200 words each, for a packet that has a part of a document.
LONG_PARAS = [" ".join(["word"] * 199) + f" end{number}." for number in range(1, 5)]
LONG_PARAS_DRAFT = Draft("\n\n".join(LONG_PARAS) + "\n", LONG_PARAS, {})


# The intent sheet of the author of the worked example.
WORKED_SHEET: Json = {
    "thesis": {"gloss": "Something existed before each other thing.", "at": place_at(28, 33)},
    "claims": [
        {"id": "c1", "gloss": "Each event has a cause.", "at": place_at(0, 5)},
        {
            "id": "c2",
            "gloss": "One thing caused each event.",
            "at": place_at(7, 14),
            "supported_by": ["c1"],
        },
        {"gloss": "A cause is before its effect.", "at": None},
    ],
    "referents": {"O:p01:REF:21": place_at(16, 17)},
    "opponents": [{"id": "humean", "paras": ["p01"]}],
    "terms": {"first cause": "the thing that caused each event", "event": "a change"},
}
# A sheet with a fault of each check: two claims and two opponents with one id, supports that
# are no claims, a paragraph and an obligation that the document does not have, and places
# that are no places of the document.
FAULTY_SHEET: Json = {
    "thesis": {"gloss": "A thesis.", "at": place_at(30, 40)},
    "claims": [
        {"id": "c1", "gloss": "One.", "at": place_at(0, 5), "supported_by": ["c9", "c1", "c9"]},
        {"id": "c1", "gloss": "Two.", "at": place_at(3, 3)},
        {"gloss": "Three.", "at": place_at(0, 2, "p09"), "supported_by": ["c7"]},
    ],
    "referents": {
        "O:p01:REF:21": place_at(2, 5, "p02"),
        "O:p01:REF:10": place_at(9, 10),
        "O:p04:REF:0": place_at(0, 1),
    },
    "opponents": [
        {"id": "humean", "paras": ["p01", "p07", "p07"]},
        {"id": "humean", "paras": ["p01"]},
    ],
}
# A sheet with more errors than a response lists.
MANY_FAULTS_SHEET: Json = {
    "claims": [{"gloss": f"Claim {number}.", "supported_by": ["c0"]} for number in range(32)]
}


# A text with tokens of letters and digits, with joiners, and with runs of `-` and of `.`.
MIXED_TOKENS = "The v1.2 build of 3rd-party code--or part_2 of it... costs 1,000.50 at 9-5."


# A draft with more open obligations than a response lists.
OPEN_MANY = " ".join(["It holds."] * 35)
OPEN_MANY_DRAFT = Draft(OPEN_MANY + "\n", [OPEN_MANY], {})


def version(lexicon: Json | None = None, **changes: Any) -> Json:  # noqa: ANN401
    """Return a request about the two-paragraph document, with the fields `changes`."""
    request: Json = {"schema": SCHEMA, "source": TWO_SOURCE, "blocks": TWO_BLOCKS}
    if lexicon is not None:
        request["lexicon"] = lexicon
    return request | changes


# A draft for the state of a reader. The first paragraph has a claim with an example, a
# supposition, a claim in its context, and the conditional that the supposition supports. The
# second paragraph has a question, the view of an opponent, a promise, a definition, and the
# conclusion that answers the question, keeps the promise and replies to the opponent.
STATE = [
    (
        "Every machine follows rules. For example, a clock follows rules. Suppose that the "
        "mind is a machine. Then the mind follows rules. So if the mind is a machine, it "
        "follows rules."
    ),
    (
        "Is the mind a machine? Critics say that it is one. I will argue below that they are "
        "wrong. A machine is a device that someone made. Nobody made the mind. So the mind "
        "is not a machine."
    ),
]
STATE_DRAFT = Draft("\n\n".join(STATE) + "\n", STATE, {})
STATE_HANDLE = f"doc-{sha(STATE_DRAFT.source)[:4]}@v001"
# The same paragraphs in the other order, as a later version of the document has them.
STATE_SWAPPED = Draft(f"{STATE[1]}\n\n{STATE[0]}\n", [STATE[1], STATE[0]], {})
STATE_LEXICON: Json = STARTING | {
    "local": {"schema": SCHEMA, "cls": {}, "register": {"machine": "technical"}}
}
# The reading of that draft by the reader `b1`. The reader finds the definition of the term
# `machine` after its first use, a delivery for the first promise and none for the second
# one. In the map, the step `o1` is the position of the critics: it has no premise. It
# attacks the last step of the author, and that step attacks it.
STATE_READING: Json = {
    "reader": B1,
    "chains": [
        {
            "id": "m1",
            "label": "the mind",
            "kind": "abstract",
            "mentions": [
                place_at(15, 17),
                place_at(22, 24),
                place_at(29, 31),
                place_at(35, 36),
                place_at(1, 3, "p02"),
                place_at(9, 10, "p02"),
                place_at(33, 35, "p02"),
                place_at(37, 39, "p02"),
            ],
        },
        {
            "id": "k1",
            "label": "the critics",
            "kind": "group",
            "mentions": [place_at(6, 7, "p02"), place_at(18, 19, "p02")],
        },
    ],
    "units": [
        unit_at("u1", 0, 4, props=["R"]),
        unit_at("u2", 5, 12, force="exemplify", props=["K"]),
        unit_at("s3", 13, 20, force="suppose", props=["M"]),
        unit_at("u4", 21, 26, ctx="s3", props=["F"]),
        unit_at("u5", 27, 38, props=["C"]),
        unit_at("q6", 0, 6, "p02", force="question"),
        unit_at("u7", 6, 12, "p02", force="report", holder="critics", endorse="no", props=["M"]),
        unit_at("p8", 13, 21, "p02", force="promise"),
        unit_at("d9", 22, 30, "p02", force="define", props=["D"]),
        unit_at("u10", 31, 35, "p02", props=["B"]),
        unit_at("u11", 36, 43, "p02", props=["N"]),
    ],
    "answers": {
        "O:p01:TERM:1": {"type": "defined", "unit": "d9"},
        "O:p01:CONN:5": {"type": "instance", "from": ["u2"], "to": "u1"},
        "O:p01:CONN:21": {
            "type": "inference",
            "from": ["u1", "s3"],
            "to": "u4",
            "mode": "deductive",
        },
        "O:p01:CONN:27": {"type": "inference", "from": ["u4"], "to": "u5", "mode": "deductive"},
        "O:p01:REF:35": {"type": "chain", "chain": "m1"},
        "O:p02:QUEST:0": {"type": "open", "answer": "u11"},
        "O:p02:REF:9": {"type": "chain", "chain": "m1"},
        "O:p02:PROM:13": {"gloss": "an argument that the critics are wrong", "delivered": "u11"},
        "O:p02:PROM:16": {"gloss": "", "delivered": None},
        "O:p02:REF:18": {"type": "chain", "chain": "k1"},
        "O:p02:CONN:36": {
            "type": "inference",
            "from": ["d9", "u10"],
            "to": "u11",
            "mode": "deductive",
        },
    },
    "map": {
        "props": {
            "R": {"gloss": "Each machine follows rules."},
            "K": {"gloss": "A clock follows rules.", "kind": "observation"},
            "M": {"gloss": "The mind is a machine."},
            "F": {"gloss": "The mind follows rules."},
            "C": {"gloss": "If the mind is a machine, the mind follows rules."},
            "D": {"gloss": "A machine is a device that someone made.", "kind": "definition"},
            "B": {"gloss": "Nobody made the mind."},
            "N": {"gloss": "The mind is not a machine."},
        },
        "steps": [
            {"id": "s1", "prems": ["R", "M"], "concl": "F", "mode": "deductive"}
            | {"marker": "O:p01:CONN:21", "ctx": "s3"},
            {"id": "s2", "prems": ["F"], "concl": "C", "mode": "deductive"}
            | {"marker": "O:p01:CONN:27", "ctx": "root"},
            {"id": "s4", "prems": ["D", "B"], "concl": "N", "mode": "deductive"}
            | {"marker": "O:p02:CONN:36", "ctx": "root"},
            {"id": "o1", "prems": [], "concl": "M", "mode": "defeasible"}
            | {"marker": None, "ctx": "root"},
        ],
        "attacks": [
            {"id": "a1", "src": "o1", "tgt": "s4", "how": "rebut"},
            {"id": "a2", "src": "s4", "tgt": "o1", "how": "rebut"},
        ],
        "thesis": "N",
    },
}
# The same reading with an answer to each obligation of the draft.
STATE_COMPLETE: Json = STATE_READING | {
    "answers": STATE_READING["answers"]
    | {
        "O:p01:QUANT:0": {"force": "all", "domain": "machines"},
        "O:p01:EX:5": {"general": "u1"},
        "O:p01:SCOPE:27": {"order": [28, 32]},
        "O:p01:CONN:28": {
            "type": "condition",
            "from": [place_at(29, 34)],
            "to": place_at(35, 38),
        },
        "O:p02:SCOPE:22": {"order": [22, 25, 28]},
        "O:p02:SCOPE:36": {"order": [40, 41]},
    }
}
# A draft for the checks of the technical terms. In the first paragraph, two definitions use
# the term of each other. In the second paragraph, the text defines the term `motive` two
# times, and it uses the term `faculty` with no definition. The lexicon gives two senses to
# the term `motive`, so each of its uses has a question.
CIRCLE = [
    "A cause is what produces an effect. An effect is what a cause produces.",
    "A motive is a cause. A motive is a goal. The mind has a faculty.",
]
CIRCLE_DRAFT = Draft("\n\n".join(CIRCLE) + "\n", CIRCLE, {})
CIRCLE_HANDLE = f"doc-{sha(CIRCLE_DRAFT.source)[:4]}@v001"
CIRCLE_LEXICON: Json = STARTING | {
    "local": {
        "schema": SCHEMA,
        "cls": {},
        "register": dict.fromkeys(("cause", "effect", "motive", "faculty"), "technical"),
        "sense": {"motive": ["reason", "aim"]},
    }
}
CIRCLE_READING: Json = {
    "reader": B1,
    "units": [
        unit_at("d1", 0, 7, force="define"),
        unit_at("d2", 8, 15, force="define"),
        unit_at("d3", 0, 5, "p02", force="define"),
        unit_at("d4", 6, 11, "p02", force="define"),
        unit_at("u5", 12, 17, "p02"),
    ],
    "answers": {
        "O:p01:TERM:1": {"type": "defined", "unit": "d1"},
        "O:p01:TERM:6": {"type": "defined", "unit": "d2"},
        "O:p02:TERM:1": {"type": "defined", "unit": "d3"},
        "O:p02:TERM:7": {"type": "defined", "unit": "d4"},
        "O:p02:TERM:16": {"type": "background"},
    },
}
# A draft with more technical terms than a response lists findings, and a reading that takes
# each of them as known.
TERM_LIST = [f"t{number:02d}" for number in range(1, 33)]
TERM_LIST_DRAFT = Draft(
    f"The {' '.join(TERM_LIST)} hold.\n", [f"The {' '.join(TERM_LIST)} hold."], {}
)
TERM_LIST_LEXICON: Json = STARTING | {
    "local": {"schema": SCHEMA, "cls": {}, "register": dict.fromkeys(TERM_LIST, "technical")}
}
TERM_LIST_READING: Json = {
    "reader": B1,
    "units": [unit_at("u1", 0, 34)],
    "answers": {f"O:p01:TERM:{number}": {"type": "background"} for number in range(1, 33)},
}
# A draft for the schemes of the steps: an argument from what an expert said, an argument
# from a similar case, and the position of the critics. In the reading of the reader `b1`,
# the first step and the step of the critics have a scheme, and each of their premises
# fills a slot of it.
SCHEMED = [
    (
        "Kripke is a logician. Kripke says that names are rigid. So names are rigid. "
        "A clock follows rules, and a mind is like a clock. So a mind follows rules."
    ),
    "Critics say that names are no terms. So names are not rigid.",
]
SCHEMED_DRAFT = Draft("\n\n".join(SCHEMED) + "\n", SCHEMED, {})
SCHEMED_STEPS: list[Json] = [
    {"id": "s1", "prems": ["E", "S"], "concl": "C", "mode": "defeasible"}
    | {"marker": "O:p01:CONN:12", "ctx": "root", "scheme": "expert"}
    | {"slots": {"E": "expert", "S": "said"}},
    {"id": "s2", "prems": ["K", "L"], "concl": "M", "mode": "defeasible"}
    | {"marker": "O:p01:CONN:30", "ctx": "root"},
    {"id": "o1", "prems": ["T"], "concl": "N", "mode": "defeasible"}
    | {"marker": "O:p02:CONN:8", "ctx": "root", "scheme": "sign", "slots": {"T": "sign"}},
]
SCHEMED_READING: Json = {
    "reader": B1,
    "units": [
        unit_at("u1", 0, 4, props=["E"]),
        unit_at("u2", 5, 11, props=["S"]),
        unit_at("u3", 13, 16, props=["C"]),
        unit_at("u4", 17, 21, props=["K"]),
        unit_at("u5", 23, 29, props=["L"]),
        unit_at("u6", 31, 35, props=["M"]),
        unit_at("u7", 0, 7, "p02", force="report", holder="critics", endorse="no", props=["T"]),
        unit_at("u8", 9, 13, "p02", holder="critics", props=["N"]),
    ],
    "answers": {
        "O:p01:CONN:12": {
            "type": "inference",
            "from": ["u1", "u2"],
            "to": "u3",
            "mode": "defeasible",
        },
        "O:p01:CONN:30": {
            "type": "inference",
            "from": ["u4", "u5"],
            "to": "u6",
            "mode": "defeasible",
        },
        "O:p02:QUANT:5": {"force": "all", "domain": "names"},
        "O:p02:CONN:8": {"type": "inference", "from": ["u7"], "to": "u8", "mode": "defeasible"},
    },
    "map": {
        "props": {
            "E": {"gloss": "Kripke is a logician."},
            "S": {"gloss": "Kripke says that names are rigid."},
            "C": {"gloss": "Names are rigid."},
            "K": {"gloss": "A clock follows rules."},
            "L": {"gloss": "A mind is like a clock."},
            "M": {"gloss": "A mind follows rules."},
            "T": {"gloss": "Names are no terms."},
            "N": {"gloss": "Names are not rigid."},
        },
        "steps": SCHEMED_STEPS,
        "thesis": "C",
    },
}
# The profiles of the cases: a reader that accepts four sorts of ground only, and a reader
# that accepts an example and the word of the author too.
SCEPTIC: Json = {
    "schema": SCHEMA,
    "name": "sceptic",
    "background": [],
    "accepts": ["background", "defined", "argued", "sourced"],
}
SPECIALIST: Json = SCEPTIC | {
    "name": "specialist",
    "accepts": [*SCEPTIC["accepts"], "exemplified", "bare"],
}


def without(request: Json, field: str) -> Json:
    """Return a request without one of its fields."""
    return {name: value for name, value in request.items() if name != field}


def map_cases(whole: Json) -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the argument map of a reading.

    `whole` is the response for the reading of the worked example with no map.
    """
    # The reading of the worked example with its map, in one call and in two calls, and the
    # readings of the draft with a trigger of each kind by the author with a map.
    with_map = reading_put(
        WORKED_DRAFT, STARTING, WORKED_READING | {"units": WORKED_MAP_UNITS, "map": WORKED_MAP}
    )
    more_map = reading_put(
        WORKED_DRAFT, STARTING, {"reader": B1, "map": WORKED_MAP_MORE}, stored=with_map["reading"]
    )
    naming_nothing: Json = {
        "reader": B1,
        "units": [WORKED_MAP_UNITS[0] | {"props": ["P1", "P9"]}],
        "map": {
            "steps": [
                {
                    "id": "s3",
                    "prems": ["P7", "P1"],
                    "concl": "C9",
                    "mode": "defeasible",
                    "marker": "O:p01:CONN:15",
                    "ctx": "u9",
                },
                {
                    "id": "s4",
                    "prems": ["P1"],
                    "concl": "C1",
                    "mode": "defeasible",
                    "marker": None,
                    "ctx": "u2",
                },
            ],
            "attacks": [{"id": "a2", "src": "s9", "tgt": "s1", "how": "undermine", "on": "P8"}],
            "thesis": "C7",
        },
    }
    mapped_readings: Json = {
        "a1": reading_put(UPTAKE_DRAFT, STARTING, UPTAKE_READING | {"map": UPTAKE_MAP})["reading"]
    }
    # The readings of the worked example by two readers, each with a map. For the reader `b2`,
    # the last step has one premise only, and the first step has a premise more that no unit
    # expresses: its ids of propositions and of steps are not those of the reader `b1`.
    second_map: Json = {
        "props": {
            "A": {"gloss": "Each event has a cause."},
            "B": {"gloss": "Something caused each event."},
            "D": {"gloss": "Something was before each other thing."},
            "X": {"gloss": "The causes of the events are one thing."},
        },
        "steps": [
            {"id": "t1", "prems": ["A", "X"], "concl": "B", "mode": "defeasible"}
            | {"marker": "O:p01:CONN:6", "ctx": "root"},
            {"id": "t2", "prems": ["B"], "concl": "D", "mode": "deductive"}
            | {"marker": "O:p01:CONN:27", "ctx": "root"},
        ],
        "thesis": "D",
    }
    second_units = [
        unit | {"props": [prop]}
        for unit, prop in zip(WORKED_UNITS, ["A", "B", "C", "D"], strict=True)
    ]
    step_readings: Json = {
        "b1": with_map["reading"],
        "b2": reading_put(
            WORKED_DRAFT,
            STARTING,
            WORKED_READING
            | {
                "reader": B1 | {"id": "b2"},
                "units": second_units,
                "map": second_map | {"props": second_map["props"] | {"C": {"gloss": "x"}}},
            },
        )["reading"],
    }
    # The intent sheet of the worked example says that the first claim supports the second
    # one. A third reader has a map with a thesis only: no step is at the words of the claim.
    worked_sheet: Json = intent_put(WORKED_DRAFT, STARTING, WORKED_SHEET)["intent"]
    thesis_only: Json = step_readings | {
        "b3": reading_put(
            WORKED_DRAFT,
            STARTING,
            WORKED_READING
            | {
                "reader": B1 | {"id": "b3"},
                "map": {"props": {"T": {"gloss": "One thing was first."}}, "thesis": "T"},
            },
        )["reading"]
    }
    same_steps: Json = step_readings | {
        "b2": reading_put(
            WORKED_DRAFT,
            STARTING,
            WORKED_READING
            | {"reader": B1 | {"id": "b2"}, "units": WORKED_MAP_UNITS, "map": WORKED_MAP},
        )["reading"]
    }
    no_step_readings: Json = {
        "a1": reading_put(
            UPTAKE_DRAFT,
            STARTING,
            UPTAKE_READING
            | {"map": UPTAKE_MAP | {"steps": UPTAKE_MAP["steps"][1:], "attacks": []}},
        )["reading"]
    }
    return {
        ("reading_put", "map"): (
            reading_request(
                WORKED_DRAFT,
                STARTING,
                WORKED_READING | {"units": WORKED_MAP_UNITS, "map": WORKED_MAP},
            ),
            with_map,
        ),
        ("reading_put", "map-in-a-later-call"): (
            reading_request(
                WORKED_DRAFT,
                STARTING,
                {"reader": B1, "units": WORKED_MAP_UNITS, "map": WORKED_MAP},
                stored=whole["reading"],
            ),
            reading_put(
                WORKED_DRAFT,
                STARTING,
                {"reader": B1, "units": WORKED_MAP_UNITS, "map": WORKED_MAP},
                stored=whole["reading"],
            ),
        ),
        ("reading_put", "more-of-a-map"): (
            reading_request(
                WORKED_DRAFT,
                STARTING,
                {"reader": B1, "map": WORKED_MAP_MORE},
                stored=with_map["reading"],
            ),
            more_map,
        ),
        ("reading_put", "map-the-same-again"): (
            reading_request(
                WORKED_DRAFT,
                STARTING,
                {"reader": B1, "map": WORKED_MAP},
                stored=more_map["reading"],
            ),
            reading_put(
                WORKED_DRAFT,
                STARTING,
                {"reader": B1, "map": WORKED_MAP},
                stored=more_map["reading"],
            ),
        ),
        ("reading_put", "remove-items-of-a-map"): (
            reading_request(
                WORKED_DRAFT,
                STARTING,
                {"reader": B1, "remove": ["a1", "s3", "D1"]},
                stored=more_map["reading"],
            ),
            reading_put(
                WORKED_DRAFT,
                STARTING,
                {"reader": B1, "remove": ["a1", "s3", "D1"]},
                stored=more_map["reading"],
            ),
        ),
        ("reading_put", "remove-a-step-of-an-attack"): (
            reading_request(
                WORKED_DRAFT, STARTING, {"reader": B1, "remove": ["s3"]}, stored=more_map["reading"]
            ),
            reading_put(
                WORKED_DRAFT, STARTING, {"reader": B1, "remove": ["s3"]}, stored=more_map["reading"]
            ),
        ),
        ("reading_put", "remove-the-inference-of-a-step"): (
            reading_request(
                WORKED_DRAFT,
                STARTING,
                {"reader": B1, "remove": ["O:p01:CONN:6"]},
                stored=with_map["reading"],
            ),
            reading_put(
                WORKED_DRAFT,
                STARTING,
                {"reader": B1, "remove": ["O:p01:CONN:6"]},
                stored=with_map["reading"],
            ),
        ),
        ("reading_put", "map-that-names-nothing"): (
            reading_request(WORKED_DRAFT, STARTING, naming_nothing, stored=with_map["reading"]),
            reading_put(WORKED_DRAFT, STARTING, naming_nothing, stored=with_map["reading"]),
        ),
        ("reading_put", "proposition-with-the-id-of-a-unit"): (
            reading_request(
                WORKED_DRAFT,
                STARTING,
                {"reader": B1, "map": {"props": {"u1": {"gloss": "A unit is no proposition."}}}},
                stored=with_map["reading"],
            ),
            reading_put(
                WORKED_DRAFT,
                STARTING,
                {"reader": B1, "map": {"props": {"u1": {"gloss": "A unit is no proposition."}}}},
                stored=with_map["reading"],
            ),
        ),
        ("reading_put", "step-with-no-marker-field"): (
            reading_request(
                WORKED_DRAFT,
                STARTING,
                {
                    "reader": B1,
                    "map": {
                        "steps": [
                            {
                                "id": "s1",
                                "prems": [],
                                "concl": "P1",
                                "mode": "deductive",
                                "ctx": "root",
                            }
                        ]
                    },
                },
            ),
            rejected("bad-request", 'The value at "map.steps[0]" has no field "marker".'),
        ),
        ("reading_put", "marker-of-another-kind"): (
            reading_request(
                WORKED_DRAFT,
                STARTING,
                {
                    "reader": B1,
                    "map": {
                        "steps": [
                            {
                                "id": "s1",
                                "prems": [],
                                "concl": "P1",
                                "mode": "deductive",
                                "marker": "O:p01:REF:21",
                                "ctx": "root",
                            }
                        ]
                    },
                },
            ),
            rejected(
                "bad-request",
                'The field "map.steps[0].marker" must be the id of an obligation of the kind '
                'CONN, such as "O:p01:CONN:6", or null.',
            ),
        ),
        ("reading_put", "proposition-with-no-word"): (
            reading_request(
                WORKED_DRAFT, STARTING, {"reader": B1, "map": {"props": {"P1": {"gloss": " "}}}}
            ),
            rejected(
                "bad-request",
                'The field "map.props.P1.gloss" must say in some words what the proposition says.',
            ),
        ),
        ("reading_put", "attack-of-no-way"): (
            reading_request(
                WORKED_DRAFT,
                STARTING,
                {
                    "reader": B1,
                    "map": {"attacks": [{"id": "a1", "src": "s2", "tgt": "s1", "how": "defeat"}]},
                },
            ),
            rejected(
                "bad-request",
                'The field "map.attacks[0].how" must be "rebut", "undercut" or "undermine".',
            ),
        ),
        ("doc_revise", "reading-with-a-map"): (
            uptake_revision(UPTAKE_SHORTER, mapped_readings),
            doc_revise(
                UPTAKE_VERSION,
                UPTAKE_SHORTER[0] + "\n",
                UPTAKE_SHORTER,
                STARTING,
                readings=mapped_readings,
            ),
        ),
        ("diff", "steps"): (
            diff_request(WORKED_DRAFT, STARTING, step_readings, "b1", "b2"),
            diff(WORKED_DRAFT, STARTING, step_readings, ("b1", "b2")),
        ),
        ("diff", "steps-only"): (
            diff_request(WORKED_DRAFT, STARTING, step_readings, "b2", "b1", kinds=["STEP"]),
            diff(WORKED_DRAFT, STARTING, step_readings, ("b2", "b1"), kinds=["STEP"]),
        ),
        ("diff", "steps-that-agree"): (
            diff_request(WORKED_DRAFT, STARTING, same_steps, "b1", "b2", kinds=["STEP", "UNIT"]),
            diff(WORKED_DRAFT, STARTING, same_steps, ("b1", "b2"), kinds=["STEP", "UNIT"]),
        ),
        ("diff", "support-of-a-claim"): (
            diff_request(
                WORKED_DRAFT, STARTING, step_readings, "intent", "b1", intent=worked_sheet
            ),
            diff(WORKED_DRAFT, STARTING, step_readings, ("intent", "b1"), sheet=worked_sheet),
        ),
        ("diff", "support-with-a-premise-more"): (
            diff_request(
                WORKED_DRAFT,
                STARTING,
                step_readings,
                "b2",
                "intent",
                intent=worked_sheet,
                kinds=["STEP"],
            ),
            diff(
                WORKED_DRAFT,
                STARTING,
                step_readings,
                ("b2", "intent"),
                sheet=worked_sheet,
                kinds=["STEP"],
            ),
        ),
        ("diff", "support-with-no-step"): (
            diff_request(
                WORKED_DRAFT,
                STARTING,
                thesis_only,
                "intent",
                "b3",
                intent=worked_sheet,
                kinds=["STEP"],
            ),
            diff(
                WORKED_DRAFT,
                STARTING,
                thesis_only,
                ("intent", "b3"),
                sheet=worked_sheet,
                kinds=["STEP"],
            ),
        ),
        ("report", "support-of-a-claim"): (
            obligations_request(
                WORKED_DRAFT,
                STARTING,
                doc=WORKED_HANDLE,
                format="markdown",
                readings=step_readings,
                intent=worked_sheet,
            ),
            report(
                WORKED_HANDLE,
                WORKED_DRAFT,
                STARTING,
                [],
                "markdown",
                readings=step_readings,
                sheet=worked_sheet,
            ),
        ),
        ("report", "steps-of-two-readers"): (
            obligations_request(
                WORKED_DRAFT, STARTING, doc=WORKED_HANDLE, format="markdown", readings=step_readings
            ),
            report(WORKED_HANDLE, WORKED_DRAFT, STARTING, [], "markdown", readings=step_readings),
        ),
        ("report", "inference-with-no-step"): (
            uptake_request(no_step_readings, format="markdown"),
            report(
                UPTAKE_VERSION.handle,
                UPTAKE_DRAFT,
                STARTING,
                [],
                "markdown",
                readings=no_step_readings,
            ),
        ),
    }


def state_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the state of a reader."""
    stored: Json = reading_put(STATE_DRAFT, STATE_LEXICON, STATE_READING)["reading"]
    readings: Json = {"b1": stored}

    def asked(at: str, profile: Json = SCEPTIC) -> tuple[Json, Json]:
        """Return the case of the state after a unit of the reading of the state draft."""
        return (
            readers_request(
                STATE_DRAFT, STATE_LEXICON, readings, reader="b1", profile=profile, at=at
            ),
            reader_state(STATE_DRAFT, STATE_LEXICON, stored, profile, at),
        )

    def refused(code: str, message: str, **fields: object) -> tuple[Json, Json]:
        """Return the case of a request that the executable rejects.

        The request is that of the state after the unit `u5`, with the
        fields `fields`. A field with the value `...` is no field of the
        request.
        """
        request = readers_request(
            STATE_DRAFT, STATE_LEXICON, readings, reader="b1", profile=SCEPTIC, at="u5"
        )
        changed = {name: value for name, value in (request | fields).items() if value is not ...}
        return changed, rejected(code, message)

    # The reading of the worked example with its map.
    worked: Json = reading_put(
        WORKED_DRAFT, STARTING, WORKED_READING | {"units": WORKED_MAP_UNITS, "map": WORKED_MAP}
    )["reading"]
    # The reading of the draft with a trigger of each kind: its units express no proposition.
    uptake: Json = reading_put(UPTAKE_DRAFT, STARTING, UPTAKE_READING)["reading"]
    # A reading of the draft with two technical terms. Only the lemma of a syntax annotation
    # names the second term in the second paragraph, so only a version with the annotation
    # has the obligation that the reader answers there.
    terms: Json = reading_put(
        TERMS_DRAFT,
        TERMS_LEXICON,
        TERMS_READING
        | {
            "answers": {
                "O:p01:TERM:0": {"type": "defined", "unit": "u1"},
                "O:p02:TERM:1": {"type": "defined", "unit": "u2"},
            }
        },
    )["reading"]
    annotations = {"s1": {"p02": TERMS_ROWS}}
    # A reading in which one unit expresses more propositions than a text lists.
    many_props = {f"X{number:02d}": {"gloss": f"Claim {number}."} for number in range(1, 33)}
    many: Json = reading_put(
        WORKED_DRAFT,
        STARTING,
        {
            "reader": B1,
            "units": [unit_at("u1", 0, 5, props=sorted(many_props))],
            "map": {"props": many_props},
        },
    )["reading"]
    # The record of the reading of the state draft after the text of the second paragraph
    # changed: the reading is stale for this paragraph.
    stale: Json = stored | {"paras": stored["paras"] | {"p02": sha("Another text.")}}
    # A reading with a chain and no unit.
    no_unit: Json = reading_put(WORKED_DRAFT, STARTING, {"reader": B1, "chains": WORKED_CHAINS})[
        "reading"
    ]
    # The file of the reading after a person changed it: a unit has words that the paragraph
    # does not have.
    damaged: Json = stored | {"units": [*stored["units"], unit_at("u99", 0, 99)]}
    swapped = readers_request(
        STATE_SWAPPED, STATE_LEXICON, readings, reader="b1", profile=SCEPTIC, at="u1"
    )
    swapped_record, _ = layers(STATE_SWAPPED.source, STATE_SWAPPED.paras, {}, ["p02", "p01"])
    id_rule = (
        "an id: a letter, and then letters, digits, hyphens and underscores, such as "
        '"u1". The words "root" and "outside" are no ids.'
    )
    # The reading of the draft with a trigger of each kind where the unit of the promise
    # starts after the first words of the promise.
    late_unit: Json = reading_put(
        UPTAKE_DRAFT,
        STARTING,
        UPTAKE_READING
        | {
            "units": [
                unit | {"span": [11, 20]} if unit["id"] == "c2" else unit
                for unit in UPTAKE_READING["units"]
            ],
            "answers": UPTAKE_READING["answers"]
            | {"O:p02:PROM:8": {"gloss": "an argument", "delivered": None}},
        },
    )["reading"]
    return {
        ("reader_state", "promise-before-its-unit"): (
            readers_request(
                UPTAKE_DRAFT, STARTING, {"a1": late_unit}, reader="a1", profile=SCEPTIC, at="c2"
            ),
            reader_state(UPTAKE_DRAFT, STARTING, late_unit, SCEPTIC, "c2"),
        ),
        ("reader_state", "claim-with-an-example"): asked("u1"),
        ("reader_state", "example"): asked("u2", SPECIALIST),
        ("reader_state", "supposition"): asked("s3"),
        ("reader_state", "unit-in-a-supposition"): asked("u4"),
        ("reader_state", "end-of-a-supposition"): asked("u5"),
        ("reader_state", "question"): asked("q6"),
        ("reader_state", "view-of-an-opponent"): asked("u7"),
        ("reader_state", "promises"): asked("p8"),
        ("reader_state", "definition-after-the-first-use"): asked("d9"),
        ("reader_state", "last-unit"): asked("u11"),
        ("reader_state", "last-unit-for-a-specialist"): asked("u11", SPECIALIST),
        ("reader_state", "profile-that-accepts-no-ground"): asked("u5", SCEPTIC | {"accepts": []}),
        ("reader_state", "worked-example"): (
            readers_request(
                WORKED_DRAFT, STARTING, {"b1": worked}, reader="b1", profile=SCEPTIC, at="u3"
            ),
            reader_state(WORKED_DRAFT, STARTING, worked, SCEPTIC, "u3"),
        ),
        ("reader_state", "reading-with-no-map"): (
            readers_request(
                UPTAKE_DRAFT, STARTING, {"a1": uptake}, reader="a1", profile=SPECIALIST, at="c3"
            ),
            reader_state(UPTAKE_DRAFT, STARTING, uptake, SPECIALIST, "c3"),
        ),
        ("reader_state", "term-of-a-syntax-annotation"): (
            readers_request(
                TERMS_DRAFT,
                TERMS_LEXICON,
                {"b1": terms},
                reader="b1",
                profile=SCEPTIC,
                at="u2",
                syntax=annotations,
            ),
            reader_state(TERMS_DRAFT, TERMS_LEXICON, terms, SCEPTIC, "u2", annotations=annotations),
        ),
        ("reader_state", "more-commitments-than-the-text-lists"): (
            readers_request(
                WORKED_DRAFT, STARTING, {"b1": many}, reader="b1", profile=SPECIALIST, at="u1"
            ),
            reader_state(WORKED_DRAFT, STARTING, many, SPECIALIST, "u1"),
        ),
        ("reader_state", "paragraphs-in-another-order"): (
            swapped | {"blocks": swapped_record},
            reader_state(STATE_SWAPPED, STATE_LEXICON, stored, SCEPTIC, "u1", ids=["p02", "p01"]),
        ),
        ("reader_state", "reading-with-a-stale-paragraph"): (
            readers_request(
                STATE_DRAFT, STATE_LEXICON, {"b1": stale}, reader="b1", profile=SCEPTIC, at="u5"
            ),
            reader_state(STATE_DRAFT, STATE_LEXICON, stale, SCEPTIC, "u5"),
        ),
        ("reader_state", "unit-of-a-stale-paragraph"): refused(
            "unknown-unit",
            'The reading of the reader "b1" has no unit "u11" in a paragraph for which it is '
            'current. It is stale for the paragraph p02. The last unit of the reading is "u5": '
            "give it for the state at the end of the text.",
            readings={"b1": stale},
            at="u11",
        ),
        ("reader_state", "unknown-unit"): refused(
            "unknown-unit",
            'The reading of the reader "b1" has no unit "u99". The last unit of the reading is '
            '"u11": give it for the state at the end of the text.',
            at="u99",
        ),
        ("reader_state", "reading-with-no-unit"): (
            readers_request(
                WORKED_DRAFT, STARTING, {"b1": no_unit}, reader="b1", profile=SCEPTIC, at="u1"
            ),
            rejected(
                "unknown-unit",
                'The reading of the reader "b1" has no unit "u1". The reading has no unit: send '
                "its units with reading_put.",
            ),
        ),
        ("reader_state", "unknown-reader"): refused(
            "unknown-reader",
            'There is no reading of the reader "b7". The readers with a reading are: b1.',
            reader="b7",
        ),
        ("reader_state", "version-with-no-reading"): refused(
            "unknown-reader",
            'There is no reading of the reader "b1". No reader has a reading.',
            readings=...,
        ),
        ("reader_state", "reading-with-a-fault-of-its-form"): refused(
            "bad-reading",
            'The reading of the reader "b1" has a fault of its form. Call report for its '
            "findings, and send the reading again with reading_put.",
            readings={"b1": damaged},
        ),
        ("reader_state", "no-profile"): refused(
            "bad-request", 'The request has no field "profile".', profile=...
        ),
        ("reader_state", "no-unit"): refused(
            "bad-request", 'The request has no field "at".', at=...
        ),
        ("reader_state", "no-reader"): refused(
            "bad-request", 'The request has no field "reader".', reader=...
        ),
        ("reader_state", "unit-that-is-no-id"): refused(
            "bad-request", f'The field "at" must be {id_rule}', at="root"
        ),
        ("reader_state", "reader-that-is-no-name"): refused(
            "bad-request",
            'The field "reader" must be the name of a reader: lower-case letters, digits and '
            'hyphens, with a letter first, such as "b1", and not the word "intent".',
            reader="intent",
        ),
        ("reader_state", "profile-with-a-ground-of-no-list"): refused(
            "bad-request",
            'The field "profile.accepts[0]" must be "background", "defined", "argued", '
            '"sourced", "exemplified", "bare" or "supposed".',
            profile=SCEPTIC | {"accepts": ["proved"]},
        ),
        ("reader_state", "profile-that-is-a-name"): refused(
            "bad-request", 'The field "profile" must be an object.', profile="sceptic"
        ),
    }


ASKED: Json = {"reader": "b1", "tiers": ["T3"], "profile": SCEPTIC}
"""The fields of a request of `check` for tier T3: the reader `b1` and the profile of a
sceptic."""


PROVED: Json = {
    "elaborated": True,
    "axioms": ["propext", "Classical.choice", "Quot.sound"],
    "stopped": False,
}
"""The record of a run of a proof file that Lean accepted, with the permitted axioms."""

FAILED: Json = {"elaborated": False, "axioms": ["sorryAx"], "stopped": False}
"""The record of a run of a proof file that Lean did not accept."""

TIMED_OUT: Json = {"elaborated": False, "axioms": [], "stopped": True}
"""The record of a run of a proof file that used its time."""


def worked_stored() -> Json:
    """Return the stored reading of the worked example with its map and its forms."""
    mapped: Json = WORKED_READING | {"units": WORKED_MAP_UNITS, "map": WORKED_MAP}
    stored: Json = reading_put(WORKED_DRAFT, STARTING, mapped | {"forms": WORKED_FORMS})["reading"]
    return stored


def worked_changed(sections: Json, record: Json) -> Json:
    """Return a stored reading of the worked example after a call with some sections."""
    changed: Json = reading_put(WORKED_DRAFT, STARTING, {"reader": B1} | sections, stored=record)[
        "reading"
    ]
    return changed


def worked_asked(
    readings: Json,
    tiers: Sequence[str] = ("T4",),
    proofs: Json | None = None,
    steps: Sequence[str] | None = None,
) -> tuple[Json, Json]:
    """Return a case of `check` on the reading of the reader `b1` of the worked example."""
    fields: Json = {"reader": "b1", "tiers": list(tiers), "profile": SCEPTIC}
    fields |= {} if proofs is None else {"proofs": proofs}
    fields |= {} if steps is None else {"steps": list(steps)}
    return (
        readers_request(WORKED_DRAFT, STARTING, readings, **fields),
        check(
            WORKED_DRAFT,
            STARTING,
            readings,
            "b1",
            SCEPTIC,
            tiers=tiers,
            proofs=proofs,
            steps=steps,
        ),
    )


def worked_awaited(readings: Json, proofs: Json | None = None) -> list[str]:
    """Return the ids of the proof files that a response of tier T4 asks for."""
    response = check(WORKED_DRAFT, STARTING, readings, "b1", SCEPTIC, tiers=["T4"], proofs=proofs)
    return [item["id"] for item in response["prove"]]


def worked_proved(readings: Json) -> Json:
    """Return the runs of a server that proves each file that the verdicts wait for."""
    proofs: Json = {}
    while files := worked_awaited(readings, proofs):
        proofs |= dict.fromkeys(files, PROVED)
    return proofs


def unmarked_step(name: str, prems: Sequence[str], concl: str) -> Json:
    """Return a step that the text presents as necessary and does not signal."""
    return {
        "id": name,
        "prems": list(prems),
        "concl": concl,
        "mode": "deductive",
        "marker": None,
        "ctx": "root",
    }


def validity_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of tier T4 in `check`: the verdicts of the steps of a reading.

    The reading is that of the worked example of the specification, appendix
    C, with its map and its forms. Its first step is not valid, and its second
    step needs a proof that Lean checks.
    """
    mapped: Json = WORKED_READING | {"units": WORKED_MAP_UNITS, "map": WORKED_MAP}
    with_map: Json = reading_put(WORKED_DRAFT, STARTING, mapped)["reading"]
    stored = worked_stored()

    def refused(message: str, proofs: object) -> tuple[Json, Json]:
        fields: Json = {"reader": "b1", "tiers": ["T4"], "profile": SCEPTIC, "proofs": proofs}
        request = readers_request(WORKED_DRAFT, STARTING, {"b1": stored}, **fields)
        return request, rejected("bad-request", message)

    def with_forms(change: Json, record: Json = stored) -> Json:
        """Return the stored reading with other forms of some propositions."""
        return worked_changed({"forms": {"props": change}}, record)

    (second,) = worked_awaited({"b1": stored})
    words: list[Json] = WORKED_FORMS["props"]["P2"]["lex"]
    # The second premise of the second step denies the first one: with the same text, and
    # in other words.
    denial = with_forms(
        {"P2": {"form": "~(ex c. all e. Event(e) -> Causes(c, e))", "lex": words[:2]}}
    )
    reworded = with_forms(
        {"P2": {"form": "all c. ex e. Event(e) & ~Causes(c, e)", "lex": words[:2]}}
    )
    # The response asks for two files: the premises of the second step are inconsistent, and
    # so are the commitments of the author, which have these premises.
    inconsistent, clashing = worked_awaited({"b1": reworded})
    modal = worked_changed(
        {
            "forms": {
                "sig": {"modals": MODALS},
                "props": {
                    "P1": {
                        "form": "box (all e. Event(e) -> ex c. Causes(c, e))",
                        "lex": WORKED_FORMS["props"]["P1"]["lex"],
                    }
                },
            }
        },
        stored,
    )
    other_form = with_forms(
        {
            "P1": {
                "form": WORKED_FORMS["props"]["P1"]["alts"][0]["form"],
                "lex": WORKED_FORMS["props"]["P1"]["lex"],
            }
        }
    )
    no_form = with_forms(
        {"C2": {"form": None, "reason": "The sentence is about what was first."}},
        reading_put(
            WORKED_DRAFT,
            STARTING,
            mapped
            | {
                "forms": WORKED_FORMS
                | {
                    "props": {
                        name: form for name, form in WORKED_FORMS["props"].items() if name != "P2"
                    }
                }
            },
        )["reading"],
    )
    probable = reading_put(
        WORKED_DRAFT,
        STARTING,
        {
            "reader": B1,
            "map": {"steps": [step | {"mode": "defeasible"} for step in WORKED_MAP["steps"]]},
        },
        stored=stored,
    )["reading"]
    # A step with no marker, from a proposition with no form: its finding is at the last
    # unit that expresses its conclusion.
    unmarked = reading_put(
        WORKED_DRAFT,
        STARTING,
        {
            "reader": B1,
            "map": {
                "props": {"D1": {"gloss": "An event is a change.", "kind": "definition"}},
                "steps": [
                    {
                        "id": "s3",
                        "prems": ["D1"],
                        "concl": "P1",
                        "mode": "deductive",
                        "marker": None,
                        "ctx": "root",
                    }
                ],
            },
        },
        stored=stored,
    )["reading"]
    # The reading with no answer to the reference of the word `it`: its paragraph is blocked.
    open_reading = reading_put(
        WORKED_DRAFT, STARTING, {"reader": B1, "remove": ["O:p01:REF:21"]}, stored=stored
    )["reading"]
    another = reading_put(
        WORKED_DRAFT,
        STARTING,
        mapped | {"reader": B1 | {"id": "b2"}, "forms": WORKED_FORMS},
    )["reading"]

    return {
        ("check", "verdicts-of-the-worked-example"): worked_asked({"b1": stored}),
        ("check", "verdicts-with-a-proof"): worked_asked({"b1": stored}, proofs={second: PROVED}),
        ("check", "verdicts-with-a-proof-that-lean-did-not-accept"): worked_asked(
            {"b1": stored}, proofs={second: FAILED}
        ),
        ("check", "verdicts-with-a-proof-that-used-its-time"): worked_asked(
            {"b1": stored}, proofs={second: TIMED_OUT}
        ),
        ("check", "verdicts-with-a-proof-with-another-axiom"): worked_asked(
            {"b1": stored}, proofs={second: PROVED | {"axioms": ["propext", "Lean.ofReduceBool"]}}
        ),
        ("check", "verdicts-with-the-run-of-another-file"): worked_asked(
            {"b1": stored}, proofs={inconsistent: PROVED}
        ),
        ("check", "verdicts-and-coherence"): worked_asked(
            {"b1": stored}, tiers=["T3", "T4"], proofs={second: PROVED}
        ),
        ("check", "verdicts-of-a-reading-with-no-forms"): worked_asked({"b1": with_map}),
        ("check", "verdicts-with-propositions-that-have-no-form"): worked_asked({"b1": no_form}),
        ("check", "verdicts-with-premises-that-the-truth-table-shows-inconsistent"): worked_asked(
            {"b1": denial}
        ),
        ("check", "verdicts-with-premises-that-need-a-proof-of-their-inconsistency"): worked_asked(
            {"b1": reworded}
        ),
        ("check", "verdicts-with-premises-that-a-proof-shows-inconsistent"): worked_asked(
            {"b1": reworded}, proofs={inconsistent: PROVED, clashing: PROVED}
        ),
        ("check", "verdicts-with-no-proof-that-the-premises-are-inconsistent"): worked_asked(
            {"b1": reworded}, proofs={inconsistent: FAILED, clashing: FAILED}
        ),
        ("check", "verdicts-with-a-modal-form"): worked_asked({"b1": modal}),
        ("check", "verdicts-with-the-other-form-of-a-premise"): worked_asked(
            {"b1": other_form}, proofs={second: PROVED}
        ),
        ("check", "verdicts-of-a-map-with-no-necessary-step"): worked_asked({"b1": probable}),
        ("check", "verdicts-of-a-step-with-no-marker"): worked_asked(
            {"b1": unmarked}, proofs={second: PROVED}
        ),
        ("check", "verdicts-in-a-blocked-paragraph"): worked_asked({"b1": open_reading}),
        ("check", "verdicts-of-two-fresh-readers"): worked_asked({"b1": stored, "b2": another}),
        ("check", "proofs-with-a-name-that-is-no-id"): refused(
            'The field "proofs" has the name "s2", which is not the id of a proof file: a '
            "SHA-256 of 64 hexadecimal digits in lower case.",
            {"s2": PROVED},
        ),
        ("check", "proof-with-no-field"): refused(
            f'The value at "proofs.{second}" has no field "stopped".',
            {second: {"elaborated": True, "axioms": []}},
        ),
        ("check", "proof-with-axioms-that-are-no-list"): refused(
            f'The field "proofs.{second}.axioms" must be a list.',
            {second: PROVED | {"axioms": "propext"}},
        ),
        ("check", "proof-with-an-unknown-field"): refused(
            f'The value at "proofs.{second}" has the unknown field "seconds". Its fields are: '
            '"elaborated", "axioms", "stopped".',
            {second: PROVED | {"seconds": 2.5}},
        ),
        ("check", "proofs-that-are-no-object"): refused(
            'The field "proofs" must be an object.', [PROVED]
        ),
    }


def premise_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of step 4 of tier T4: idle premises and circular steps."""
    stored = worked_stored()
    (second,) = worked_awaited({"b1": stored})

    def with_forms(change: Json) -> Json:
        return worked_changed({"forms": {"props": change}}, stored)

    def with_steps(steps: Sequence[Json], record: Json, remove: Sequence[str] = ()) -> Json:
        """Return a stored reading with more steps, and without the steps `remove`."""
        return worked_changed({"map": {"steps": list(steps)}, "remove": list(remove)}, record)

    implicit: list[Json] = [{"sym": name, "implicit": True} for name in ("Causes", "Event")]
    # A second conclusion that says less: the truth table shows it from the first premise.
    weaker = with_forms(
        {
            "C2": {
                "form": "(ex c. all e. Event(e) -> Causes(c, e)) | "
                "(ex x. all y. y != x -> Before(x, y))",
                "lex": [*WORKED_FORMS["props"]["C2"]["lex"], *implicit],
            }
        }
    )
    third = unmarked_step("s3", ["C1", "P2", "P1"], "C2")
    # A first conclusion that is true in each situation.
    tautology = with_forms(
        {
            "C1": {
                "form": "(all e. Event(e)) | ~(all e. Event(e))",
                "lex": WORKED_FORMS["props"]["C1"]["lex"][1:],
            }
        }
    )
    # Two forms that say one thing in two ways, and a step from each of them to the other.
    two_ways = with_forms(
        {
            "P1": {
                "form": "(all e. Event(e)) & (ex c. all e. Causes(c, e))",
                "lex": WORKED_FORMS["props"]["P1"]["lex"],
            },
            "C1": {
                "form": "(ex c. all e. Causes(c, e)) & (all e. Event(e))",
                "lex": WORKED_FORMS["props"]["C1"]["lex"],
            },
        }
    )
    circle = with_steps([unmarked_step("s5", ["C1"], "P1")], two_ways, remove=["s2"])
    with_third: Json = {"b1": with_steps([third], stored)}
    third_alone: Json = {"b1": with_steps([third], stored, remove=["s2"])}
    # The file of the step is the first one: the files of its alternatives come after it.
    third_file = worked_awaited(third_alone)[0]
    begged: Json = {"b1": with_steps([unmarked_step("s4", ["P1", "C1"], "C1")], stored)}

    return {
        ("check", "idle-premise-that-the-truth-table-shows"): worked_asked({"b1": weaker}),
        ("check", "idle-premise-that-a-proof-shows"): worked_asked(
            with_third, proofs=worked_proved(with_third)
        ),
        ("check", "idle-premise-that-waits-for-a-proof"): worked_asked(
            third_alone, proofs={third_file: PROVED}
        ),
        ("check", "idle-premise-with-no-proof"): worked_asked(
            third_alone, proofs={third_file: PROVED, second: FAILED}
        ),
        ("check", "two-idle-premises"): worked_asked({"b1": with_steps([third], weaker)}),
        ("check", "conclusion-that-needs-no-premise"): worked_asked({"b1": tautology}),
        ("check", "conclusion-that-is-a-premise"): worked_asked(begged, proofs={second: PROVED}),
        ("check", "steps-in-a-circle"): worked_asked({"b1": circle}),
    }


def bridge_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the bridge premises of a step that is not valid, in `check`."""
    stored = worked_stored()
    (second,) = worked_awaited({"b1": stored})

    def with_bridges(texts: Sequence[str], step: str = "s1") -> Json:
        """Return the readings of the worked example with bridge premises for a step."""
        return {"b1": worked_changed({"forms": {"bridges": {step: list(texts)}}}, stored)}

    # A bridge premise for each thing that a bridge premise can do to the gap of its step.
    each_sort = with_bridges(
        [
            "(ex c. all e. Event(e) -> Causes(c, e)) & (ex e. Event(e))",
            WORKED_FORMS["props"]["C1"]["form"],
            "(all e. Event(e) -> ex c. Causes(c, e)) -> ex c. all e. Event(e) -> Causes(c, e)",
            "ex e. Event(e)",
            "~(all e. Event(e) -> ex c. Causes(c, e))",
            SHARED_CAUSE,
        ]
    )
    one_bridge = with_bridges([SHARED_CAUSE])
    return {
        ("check", "bridge-premises"): worked_asked(each_sort, proofs={second: PROVED}),
        ("check", "bridge-premise-that-a-proof-shows"): worked_asked(
            one_bridge, proofs=worked_proved(one_bridge)
        ),
        ("check", "bridge-premise-with-no-proof"): worked_asked(
            one_bridge, proofs=dict.fromkeys(worked_awaited(one_bridge), FAILED)
        ),
        ("check", "bridge-premises-of-a-valid-step"): worked_asked(
            with_bridges(["true"], "s2"), proofs={second: PROVED}
        ),
    }


def strict_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the labels of the steps with the verdicts of the logic.

    The labelling of tier T3 reads the verdicts of tier T4: a valid step that
    the text presents as necessary is strict, and a step that is not valid is
    `out`. The tools `report` and `doc_status` read them too.
    """
    # The text presents the step from what an expert said as necessary. The critics rebut
    # it, and the reader raises the question about its inference.
    rebuttal: Json = {"id": "a1", "src": "o1", "tgt": "s1", "how": "rebut"}
    attacked = with_map(with_steps(s1={"mode": "deductive", "raised": [2]}), attacks=[rebuttal])
    preds: Json = {
        "Expert": {"arity": 0, "say": "Kripke is a logician"},
        "Said": {"arity": 0, "say": "Kripke says that names are rigid"},
        "Rigid": {"arity": 0, "say": "names are rigid"},
    }

    def formal(expert: str) -> Json:
        """Return the reading with forms of the propositions of the step."""
        texts = {"E": expert, "S": "Said", "C": "Rigid"}
        props: Json = {
            prop: {
                "form": text,
                "lex": [
                    {"sym": name, "implicit": True}
                    for name in logic.symbols_of(logic.parse({"preds": preds, "consts": {}}, text))
                ],
            }
            for prop, text in texts.items()
        }
        return attacked | {"forms": {"sig": {"preds": preds, "consts": {}}, "props": props}}

    stored = worked_stored()
    readings: Json = {"b1": stored}
    (second,) = worked_awaited(readings)
    proofs: Json = {second: PROVED}
    in_worked = readers_request(
        WORKED_DRAFT, STARTING, readings, doc=WORKED_HANDLE, profile=SCEPTIC, proofs=proofs
    )
    return {
        ("check", "attack-on-a-step-with-no-form"): checked(attacked),
        # With the form `Said -> Rigid` of its first premise, the truth table shows the step.
        ("check", "attack-on-a-strict-step"): checked(formal("Said -> Rigid")),
        ("check", "attack-on-a-step-that-is-not-valid"): checked(formal("Expert")),
        ("check", "labels-with-the-verdicts"): worked_asked(readings, ("T3",), proofs),
        ("check", "labels-with-no-run-of-a-proof"): worked_asked(readings, ("T3",)),
        ("report", "thesis-on-a-step-that-is-not-valid"): (
            in_worked | {"format": "markdown"},
            report(
                WORKED_HANDLE,
                WORKED_DRAFT,
                STARTING,
                [],
                "markdown",
                readings=readings,
                profile=SCEPTIC,
                proofs=proofs,
            ),
        ),
        ("report", "proofs-with-a-name-that-is-no-id"): (
            in_worked | {"format": "markdown", "proofs": {"s2": PROVED}},
            rejected(
                "bad-request",
                'The field "proofs" has the name "s2", which is not the id of a proof file: a '
                "SHA-256 of 64 hexadecimal digits in lower case.",
            ),
        ),
        ("doc_status", "thesis-on-a-step-that-is-not-valid"): (
            in_worked | {"records": WORKED_WORDS},
            doc_status(
                WORKED_HANDLE,
                WORKED_DRAFT,
                STARTING,
                [],
                readings=readings,
                profile=SCEPTIC,
                proofs=proofs,
            ),
        ),
        ("doc_status", "proofs-that-are-a-list"): (
            in_worked | {"records": WORKED_WORDS, "proofs": []},
            rejected("bad-request", 'The field "proofs" must be an object.'),
        ),
    }


def clash_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of commitments of the author that the logic refutes.

    The check `READ-COMMIT-CLASH` of tier T3 reads what tier T4 knows of the
    forms of the commitments: step 2 of the verdict procedure.
    """
    stored = worked_stored()
    words: list[Json] = WORKED_FORMS["props"]["P2"]["lex"]

    def second_premise(form: str, record: Json = stored) -> Json:
        """Return the readings with another form of the second premise of the second step."""
        change = {"P2": {"form": form, "lex": words[:2]}}
        return {"b1": worked_changed({"forms": {"props": change}}, record)}

    # The second premise is the denial of the first conclusion: with the same text, and in
    # other words.
    denial = second_premise("~(ex c. all e. Event(e) -> Causes(c, e))")
    reworded = second_premise("all c. ex e. Event(e) & ~Causes(c, e)")
    # The author denies the proposition of the third sentence, and this proposition has the
    # form of the first conclusion.
    units = [unit | ({"force": "deny"} if unit["id"] == "u3" else {}) for unit in WORKED_MAP_UNITS]
    denied = second_premise(
        WORKED_FORMS["props"]["C1"]["form"], worked_changed({"units": units}, stored)
    )
    both = ("T3", "T4")
    in_report = readers_request(
        WORKED_DRAFT, STARTING, denial, doc=WORKED_HANDLE, profile=SCEPTIC, format="markdown"
    )
    return {
        ("check", "commitments-that-the-truth-table-refutes"): worked_asked(denial, both),
        ("check", "commitments-that-a-proof-refutes"): worked_asked(
            reworded, both, worked_proved(reworded)
        ),
        ("check", "commitments-that-wait-for-a-proof"): worked_asked(reworded, both),
        ("check", "commitments-with-no-proof"): worked_asked(
            reworded, both, dict.fromkeys(worked_awaited(reworded), FAILED)
        ),
        ("check", "commitments-with-a-denial"): worked_asked(denied, ("T3",)),
        ("report", "commitments-that-the-logic-refutes"): (
            in_report,
            report(
                WORKED_HANDLE,
                WORKED_DRAFT,
                STARTING,
                [],
                "markdown",
                readings=denial,
                profile=SCEPTIC,
            ),
        ),
    }


def drift_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of two units that are held to say one thing (`LOG-DRIFT`)."""
    stored = worked_stored()
    forms: Json = WORKED_FORMS["props"]

    def restated(source: str, target: str, record: Json = stored) -> Json:
        """Return the readings where the answer to `If` gives a unit as a restatement."""
        answer = {"type": "restatement", "from": [source], "to": target}
        return {"b1": worked_changed({"answers": {"O:p01:CONN:15": answer}}, record)}

    # The second sentence as a restatement of the first one: it says more, and the tier needs
    # a proof for the direction from the second sentence to the first one.
    more = restated("u1", "u2")
    less = restated("u2", "u1")
    # The first premise with the form of the first conclusion: the two sentences say one
    # thing.
    one_form = worked_changed(
        {"forms": {"props": {"P1": {"form": forms["C1"]["form"], "lex": forms["P1"]["lex"]}}}},
        stored,
    )
    # Another reader gives one proposition to the first two sentences.
    units = [unit | ({"props": ["P1"]} if unit["id"] == "u2" else {}) for unit in WORKED_MAP_UNITS]
    lumped: Json = reading_put(
        WORKED_DRAFT,
        STARTING,
        WORKED_READING | {"reader": B1 | {"id": "b2"}, "units": units, "map": WORKED_MAP},
    )["reading"]
    two = {"b1": stored, "b2": lumped}
    return {
        ("check", "restatement-that-says-more"): worked_asked(more, proofs=worked_proved(more)),
        ("check", "restatement-that-waits-for-a-proof"): worked_asked(more),
        ("check", "restatement-that-says-less"): worked_asked(less, proofs=worked_proved(less)),
        ("check", "restatement-that-says-another-thing"): worked_asked(restated("u1", "u4")),
        ("check", "restatement-that-says-the-same"): worked_asked(
            restated("u1", "u2", one_form), proofs=worked_proved(restated("u1", "u2", one_form))
        ),
        ("check", "two-sentences-with-one-proposition-for-another-reader"): worked_asked(
            two, proofs=worked_proved(two)
        ),
    }


LETTERS: Json = {
    "Rain": {"arity": 0, "say": "it rains"},
    "Wet": {"arity": 0, "say": "the street is wet"},
}
"""Two predicates with no argument: the letters of the modal steps of the cases."""


def modal_reading(premise: str, conclusion: str, bridges: Sequence[str] = ()) -> Json:
    """Return the stored reading of the worked example with modal forms of its first step.

    The signature has the letters `Rain` and `Wet` and the modalities `know`
    and `may`. `premise` and `conclusion` are the texts of the forms of the
    premise and of the conclusion of the first step. The reading has no second
    step.
    """
    signature: Json = {"preds": LETTERS, "modals": MODALS}

    whole: Json = signature | {"preds": WORKED_SIGNATURE["preds"] | LETTERS, "consts": {}}

    def form(text: str) -> Json:
        names = logic.symbols_of(logic.parse(whole, text))
        return {"form": text, "lex": [{"sym": name, "implicit": True} for name in names]}

    forms: Json = {"sig": signature, "props": {"P1": form(premise), "C1": form(conclusion)}}
    forms |= {"bridges": {"s1": list(bridges)}} if bridges else {}
    return worked_changed({"forms": forms, "remove": ["s2"]}, worked_stored())


def lettered_reading(texts: Mapping[str, str], sections: Json | None = None) -> Json:
    """Return the stored reading of the worked example with letters in each of its forms.

    The signature has the letters `Rain` and `Wet` and the modalities `know`
    and `may`. `texts` has the text of the form of each of the four
    propositions, and `sections` has other sections of the call. The reading
    keeps its two steps.
    """
    signature: Json = {"preds": LETTERS, "modals": MODALS}
    whole: Json = signature | {"preds": WORKED_SIGNATURE["preds"] | LETTERS, "consts": {}}
    props: Json = {
        prop: {
            "form": text,
            "lex": [
                {"sym": name, "implicit": True}
                for name in logic.symbols_of(logic.parse(whole, text))
            ],
        }
        for prop, text in texts.items()
    }
    return worked_changed(
        {"forms": {"sig": signature, "props": props}} | (sections or {}), worked_stored()
    )


def modal_claim_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of modal forms outside the steps: commitments and restatements.

    The commitments of the author and the pairs of units that are held to say
    one thing are read for Kripke models, with the frame conditions of their
    modalities.
    """
    # What the author knows, and what is so: one Kripke model makes each commitment true.
    kept: Json = {
        "b1": lettered_reading({"P1": "box Rain", "C1": "Rain", "P2": "Wet", "C2": "Wet"})
    }
    # The author knows that it rains, and for all that the author knows it does not rain: no
    # Kripke model for the frame condition S5, by a proof.
    doubting: Json = {
        "b1": lettered_reading({"P1": "box Rain", "C1": "Wet", "P2": "dia ~Rain", "C2": "Wet"})
    }
    # A letter and its denial: the truth table shows the clash.
    denying: Json = {
        "b1": lettered_reading({"P1": "box Rain", "C1": "Rain", "P2": "~Rain", "C2": "Wet"})
    }
    # The second sentence as a restatement of the first one: what is so says less than what
    # the author knows.
    answer = {"type": "restatement", "from": ["u1"], "to": "u2"}
    restated: Json = {
        "b1": lettered_reading(
            {"P1": "box Rain", "C1": "Rain", "P2": "Wet", "C2": "Wet"},
            {"answers": {"O:p01:CONN:15": answer}},
        )
    }
    both = ["T3", "T4"]
    return {
        ("check", "modal-commitments-with-a-kripke-model"): worked_asked(
            kept, proofs=worked_proved(kept)
        ),
        ("check", "modal-commitments-that-wait-for-a-proof"): worked_asked(doubting),
        ("check", "modal-commitments-that-a-proof-refutes"): worked_asked(
            doubting, tiers=both, proofs=worked_proved(doubting)
        ),
        ("check", "modal-commitments-with-no-proof"): worked_asked(
            doubting, proofs=dict.fromkeys(worked_awaited(doubting), FAILED)
        ),
        ("check", "modal-commitments-that-the-truth-table-refutes"): worked_asked(
            denying, tiers=both
        ),
        ("check", "restatement-with-modal-forms"): worked_asked(
            restated, proofs=worked_proved(restated)
        ),
        ("check", "restatement-with-modal-forms-that-waits-for-a-proof"): worked_asked(restated),
        ("certify", "modal-commitments-that-the-truth-table-refutes"): (
            certify_request(WORKED_DRAFT, STARTING, denying, reader="b1"),
            certify(WORKED_DRAFT, STARTING, denying, "b1"),
        ),
        ("certify", "modal-commitments-that-a-proof-refutes"): (
            certify_request(
                WORKED_DRAFT, STARTING, doubting, reader="b1", proofs=worked_proved(doubting)
            ),
            certify(WORKED_DRAFT, STARTING, doubting, "b1", proofs=worked_proved(doubting)),
        ),
        ("report", "modal-commitments"): (
            readers_request(WORKED_DRAFT, STARTING, denying, doc=WORKED_HANDLE)
            | {"format": "markdown", "proofs": {}, "profile": SCEPTIC},
            report(
                WORKED_HANDLE,
                WORKED_DRAFT,
                STARTING,
                [],
                "markdown",
                readings=denying,
                profile=SCEPTIC,
                proofs={},
            ),
        ),
    }


def modal_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the modal steps: modalities in a signature, and their verdicts.

    A modal step goes to the verdict procedure as a first-order step, with the
    frame condition of each of its modalities as a premise (the specification,
    section 11.9).
    """
    stored = worked_stored()
    # What the author knows is so: valid for the frame condition S5, by a proof.
    known: Json = {"b1": modal_reading("box Rain", "Rain")}
    # What must be so, with no frame condition: a world with no possible world.
    must: Json = {"b1": modal_reading("box[may] Rain", "Rain")}
    # Two modalities, and a countermodel with two worlds.
    two: Json = {"b1": modal_reading("dia Rain & dia[may] Wet", "box Rain")}
    # The conclusion has the premise as a part: the truth table shows the step.
    table: Json = {"b1": modal_reading("box[may] Rain", "box[may] Rain | Wet")}
    # A thing that the author knows, and that is not so: no Kripke model for S5.
    clash: Json = {"b1": modal_reading("box Rain & ~Rain", "Wet")}
    # A modal operator around a quantifier, and a modal premise with a conclusion that has a
    # quantifier: this build has no check.
    quantified: Json = {"b1": modal_reading("box (all e. Event(e))", "Rain")}
    mixed: Json = {"b1": modal_reading("box Rain", "ex e. Event(e)")}
    # Bridge premises of a modal step: the step itself, a premise that needs a proof, and a
    # premise that does not close the gap.
    bridged: Json = {
        "b1": modal_reading(
            "box[may] Rain",
            "Rain",
            ["box[may] Rain -> Rain", "~box[may] Rain | Rain", "dia[may] Rain"],
        )
    }
    # A step with no modal operator in a reading with modalities is as it was.
    plain: Json = {"b1": modal_reading("Rain", "Rain | Wet")}

    def sent(forms: Json, record: Json | None = stored) -> Json:
        return reading_request(
            WORKED_DRAFT, STARTING, {"reader": B1, "forms": forms}, stored=record
        )

    def put(forms: Json) -> tuple[Json, Json]:
        return (
            sent(forms),
            reading_put(WORKED_DRAFT, STARTING, {"reader": B1, "forms": forms}, stored=stored),
        )

    def refused(modals: Json, message: str) -> tuple[Json, Json]:
        return sent({"sig": {"modals": modals}}), rejected("bad-request", message)

    know: Json = MODALS["know"]
    readings: Json = known
    # Another frame condition of a stored modality, and a form with the two modalities.
    other: Json = {
        "forms": {
            "sig": {"modals": {"know": know | {"frame": "KD45"}}},
            "props": {
                "P1": {
                    "form": "box[may] dia[know] Rain",
                    "lex": [{"sym": "Rain", "implicit": True}],
                }
            },
        }
    }
    asked = readers_request(WORKED_DRAFT, STARTING, two, doc=WORKED_HANDLE)
    return {
        ("reading_put", "modalities"): put({"sig": {"preds": LETTERS, "modals": MODALS}}),
        ("reading_put", "modal-forms"): (
            reading_request(WORKED_DRAFT, STARTING, {"reader": B1} | other, stored=known["b1"]),
            reading_put(WORKED_DRAFT, STARTING, {"reader": B1} | other, stored=known["b1"]),
        ),
        ("reading_put", "modalities-with-no-modality"): put({"sig": {"modals": None}}),
        ("reading_put", "modal-form-with-no-modality"): put(
            {"props": {"P1": {"form": "box (all e. Event(e))", "lex": []}}}
        ),
        ("reading_put", "modality-templates-with-faults"): put(
            {
                "sig": {
                    "modals": {
                        "know": know | {"box": "the author knows it"},
                        "may": MODALS["may"] | {"dia": "{0} may be so for {1}"},
                    }
                }
            }
        ),
        ("reading_put", "modality-with-another-frame"): refused(
            {"know": know | {"frame": "S3"}},
            'The field "forms.sig.modals.know.frame" must be "K", "T", "S4", "S5" or "KD45".',
        ),
        ("reading_put", "modality-with-no-frame"): refused(
            {"know": {"box": know["box"], "dia": know["dia"]}},
            'The value at "forms.sig.modals.know" has no field "frame".',
        ),
        ("reading_put", "modality-with-an-empty-template"): refused(
            {"know": know | {"dia": " "}},
            'The field "forms.sig.modals.know.dia" must say the symbol in some words.',
        ),
        ("reading_put", "modality-that-is-a-word-of-the-language"): refused(
            {"box": know},
            'The field "forms.sig.modals" has the name "box", which is not a letter of ASCII, '
            'and then letters of ASCII, digits and the character "_", and no word of the '
            "language of the forms.",
        ),
        ("check", "modal-step-that-waits-for-a-proof"): worked_asked(known),
        ("check", "modal-step-with-a-proof"): worked_asked(known, proofs=worked_proved(known)),
        ("check", "modal-step-with-a-proof-that-lean-did-not-accept"): worked_asked(
            known, proofs=dict.fromkeys(worked_awaited(known), FAILED)
        ),
        ("check", "modal-step-with-no-frame-condition"): worked_asked(must),
        ("check", "modal-step-with-two-modalities"): worked_asked(two),
        ("check", "modal-step-that-the-truth-table-shows"): worked_asked(table),
        ("check", "modal-step-with-premises-that-are-inconsistent"): worked_asked(
            clash, proofs=worked_proved(clash)
        ),
        ("check", "modal-step-with-a-quantifier"): worked_asked(quantified),
        ("check", "modal-step-with-a-conclusion-that-has-a-quantifier"): worked_asked(mixed),
        ("check", "modal-step-with-bridge-premises"): worked_asked(
            bridged, proofs=worked_proved(bridged)
        ),
        ("check", "step-with-no-modal-operator-and-modalities"): worked_asked(plain),
        ("check", "modal-step-and-coherence"): worked_asked(
            known, tiers=["T3", "T4"], proofs=worked_proved(known)
        ),
        ("report", "modal-steps"): (
            asked | {"format": "markdown", "proofs": {}},
            report(WORKED_HANDLE, WORKED_DRAFT, STARTING, [], "markdown", readings=two, proofs={}),
        ),
        ("report", "modal-steps-json"): (
            asked | {"format": "json", "proofs": {}},
            report(WORKED_HANDLE, WORKED_DRAFT, STARTING, [], "json", readings=two, proofs={}),
        ),
        ("doc_status", "modal-step-that-waits-for-a-proof"): (
            readers_request(WORKED_DRAFT, STARTING, readings, doc=WORKED_HANDLE)
            | {"records": WORKED_WORDS, "proofs": {}},
            doc_status(WORKED_HANDLE, WORKED_DRAFT, STARTING, [], readings=readings, proofs={}),
        ),
        ("certify", "modal-step-that-is-not-valid"): (
            certify_request(WORKED_DRAFT, STARTING, two, reader="b1"),
            certify(WORKED_DRAFT, STARTING, two, "b1"),
        ),
        ("certify", "modal-step-that-waits-for-a-proof"): (
            certify_request(WORKED_DRAFT, STARTING, known, reader="b1"),
            certify(WORKED_DRAFT, STARTING, known, "b1"),
        ),
        ("certify", "modal-step-with-premises-that-are-inconsistent"): (
            certify_request(
                WORKED_DRAFT, STARTING, clash, reader="b1", proofs=worked_proved(clash)
            ),
            certify(WORKED_DRAFT, STARTING, clash, "b1", proofs=worked_proved(clash)),
        ),
        ("certify", "modal-step"): (
            certify_request(
                WORKED_DRAFT, STARTING, known, reader="b1", proofs=worked_proved(known)
            ),
            certify(WORKED_DRAFT, STARTING, known, "b1", proofs=worked_proved(known)),
        ),
    }


def formal_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of tier T4 in `report` and in `doc_status`.

    The two tools have the findings of the tier, with the runs of proof files
    of the request. They run no proof file.
    """
    readings: Json = {"b1": worked_stored()}
    (second,) = worked_awaited(readings)
    proofs: Json = {second: PROVED}
    asked = readers_request(WORKED_DRAFT, STARTING, readings, doc=WORKED_HANDLE)

    def reported(form: str, runs: Json) -> tuple[Json, Json]:
        return (
            asked | {"format": form, "proofs": runs},
            report(WORKED_HANDLE, WORKED_DRAFT, STARTING, [], form, readings=readings, proofs=runs),
        )

    def status(runs: Json, profile: Json | None = None) -> tuple[Json, Json]:
        fields: Json = {"records": WORKED_WORDS, "proofs": runs}
        fields |= {"profile": profile} if profile else {}
        return (
            asked | fields,
            doc_status(
                WORKED_HANDLE,
                WORKED_DRAFT,
                STARTING,
                [],
                readings=readings,
                profile=profile,
                proofs=runs,
            ),
        )

    return {
        ("report", "validity"): reported("markdown", proofs),
        ("report", "validity-json"): reported("json", proofs),
        ("report", "validity-that-waits-for-a-proof"): reported("markdown", {}),
        ("doc_status", "validity"): status(proofs),
        ("doc_status", "validity-and-coherence"): status(proofs, SCEPTIC),
        ("doc_status", "proof-file-with-no-run"): status({}),
    }


def review_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the round-trip review: the section `reviews`, and `LOG-ROUNDTRIP`.

    A reviewer reads the words of the text and the forms of the reader `b1`
    in words, and gives an answer for each form in a reading of its own.
    """
    stored = worked_stored()
    (second,) = worked_awaited({"b1": stored})
    proofs: Json = {second: PROVED}
    shown: list[Json] = check(
        WORKED_DRAFT, STARTING, {"b1": stored}, "b1", SCEPTIC, tiers=["T4"], proofs=proofs
    )["renderings"]
    words = {item["prop"]: item["say"] for item in shown}
    reviewer: Json = {
        "id": "r1",
        "role": "formaliser",
        "independence": "shared",
        "saw": ["text", "readings"],
    }

    def reviews(answers: Mapping[str, str], note: str = "") -> Json:
        """Return the section of the reviews of some forms of the reader `b1`."""
        return {
            "b1": {
                prop: {"say": f" {words[prop]} ", "answer": answer}
                | ({"note": note} if note else {})
                for prop, answer in answers.items()
            }
        }

    def put(
        section: Json, record: Json | None = None, reader: Json = reviewer
    ) -> tuple[Json, Json]:
        sent = {"reader": reader, "reviews": section}
        return (
            reading_request(WORKED_DRAFT, STARTING, sent, stored=record),
            reading_put(WORKED_DRAFT, STARTING, sent, stored=record),
        )

    def refused(section: object, message: str) -> tuple[Json, Json]:
        sent = {"reader": reviewer, "reviews": section}
        return (
            reading_request(WORKED_DRAFT, STARTING, sent),
            rejected("bad-request", message),
        )

    def reviewed(section: Json, name: str = "r1") -> Json:
        """Return the stored reading of a reviewer with a section of reviews."""
        record: Json = reading_put(
            WORKED_DRAFT, STARTING, {"reader": reviewer | {"id": name}, "reviews": section}
        )["reading"]
        return record

    def asked(readings: Json) -> tuple[Json, Json]:
        return worked_asked({"b1": stored} | readings, proofs=proofs)

    note = "The sentence does not say that each event has one cause only."
    first = reviews({"P1": "more", "C1": "same"}, note)
    # The reviewer read another form of the second premise than the form that it has now.
    old_form: Json = {"b1": {"P2": {"say": "each thing has a cause", "answer": "less"}}}
    return {
        ("reading_put", "reviews"): put(first),
        ("reading_put", "review-in-the-place-of-a-stored-review"): put(
            reviews({"P1": "same", "C2": "different"}), reviewed(first)
        ),
        ("reading_put", "review-of-an-own-form"): put(reviews({"P1": "more"}), stored, B1),
        ("reading_put", "review-with-another-answer"): refused(
            {"b1": {"P1": {"say": "x", "answer": "equal"}}},
            'The field "reviews.b1.P1.answer" must be "same", "more", "less" or "different".',
        ),
        ("reading_put", "review-with-no-words"): refused(
            {"b1": {"P1": {"say": "  ", "answer": "same"}}},
            'The field "reviews.b1.P1.say" must have the form in words that the reviewer read.',
        ),
        ("reading_put", "reviews-that-are-a-list"): refused(
            [], 'The field "reviews" must be an object.'
        ),
        ("check", "form-that-says-more-for-a-reviewer"): asked({"r1": reviewed(first)}),
        ("check", "forms-that-say-what-their-words-say"): asked(
            {"r1": reviewed(reviews({"P1": "same", "C1": "same", "P2": "same", "C2": "same"}))}
        ),
        ("check", "review-of-another-form"): asked({"r1": reviewed(old_form)}),
        ("check", "reviews-of-two-readers"): asked(
            {
                "r1": reviewed(reviews({"P1": "less"})),
                "r2": reviewed(reviews({"P1": "different", "C2": "same"}), "r2"),
            }
        ),
    }


def chosen_step_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the field `steps` of `check`.

    The response asks only for the proof files of the steps that the request
    names. The reading has two steps that need a proof: with the other form of
    its first premise, the first step waits for the proof that its conclusion
    needs no premise more, and the second step waits for its own proof.
    """
    stored = worked_stored()
    third = unmarked_step("s3", ["C1", "P2", "P1"], "C2")
    more = {"b1": worked_changed({"map": {"steps": [third]}}, stored)}
    readings: Json = {"b1": stored}

    def refused(code: str, message: str, steps: object) -> tuple[Json, Json]:
        fields: Json = {"reader": "b1", "tiers": ["T4"], "profile": SCEPTIC, "steps": steps}
        return readers_request(WORKED_DRAFT, STARTING, readings, **fields), rejected(code, message)

    return {
        ("check", "proof-files-of-one-step"): worked_asked(more, steps=["s3"]),
        ("check", "proof-files-of-two-steps"): worked_asked(more, steps=["s2", "s3", "s2"]),
        ("check", "proof-files-of-no-step"): worked_asked(more, steps=[]),
        ("check", "proof-files-of-a-step-that-needs-none"): worked_asked(more, steps=["s1"]),
        ("check", "steps-in-a-request-of-tier-3"): worked_asked(more, ("T3",), steps=["s9"]),
        ("check", "step-that-the-reading-does-not-have"): refused(
            "unknown-step",
            'The reading of the reader "b1" has no step "s9" that the text presents as '
            "necessary. Such steps are: s1, s2.",
            ["s2", "s9"],
        ),
        ("check", "steps-that-are-a-name"): refused(
            "bad-request", 'The field "steps" must be a list.', "s1"
        ),
    }


def worked_annotation() -> str:
    """Return a syntax annotation of the paragraph of the worked example.

    The annotation has the four sentences of the paragraph, and no tree: each
    word depends on the first word of its sentence. The noun `cause` and the
    two forms of the verb `cause` have their lemma and their part of speech.
    Each other word has the part of speech `X`, which is no open class.
    """
    content = {4: "NOUN", 11: "VERB", 17: "VERB"}
    sentences: list[list[str]] = []
    for start, stop in ((0, 6), (6, 15), (15, 27), (27, 34)):
        rows: list[str] = []
        for number in range(start, stop):
            form: str = WORKED_RECORDS[0]["words"][number]["form"]
            local = number - start + 1
            if not LEXICAL.search(form):
                rows.append(row(local, form, "PUNCT", 1, "punct"))
            elif local == 1:
                rows.append(row(local, form, "X", 0, "root"))
            elif number in content:
                rows.append(row(local, form, content[number], 1, "dep", lemma="cause"))
            else:
                rows.append(row(local, form, "X", 1, "dep"))
        sentences.append(rows)
    return conllu(*sentences)


def sense_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of one word with two symbols, in `check` (`LOG-EQUIVOC`)."""
    stored = worked_stored()
    forms: Json = WORKED_FORMS["props"]
    one_cause: Json = {"form": forms["C1"]["form"], "lex": forms["P1"]["lex"]}
    occurs: Json = {"Occurs": {"arity": 1, "say": "{0} occurs"}}
    makes: Json = {"Makes": {"arity": 2, "say": "{0} made {1}"}}

    def sensed(preds: Json, premise: Json, conclusion: Json) -> Json:
        """Return the readings with other forms of the propositions of the first step."""
        sections = {
            "forms": {
                "sig": {"preds": preds, "consts": {}},
                "props": {"P1": premise, "C1": conclusion},
            }
        }
        return {"b1": worked_changed(sections, stored)}

    def asked(readings: Json, proofs: Json, annotations: Json | None = None) -> tuple[Json, Json]:
        fields: Json = {"reader": "b1", "tiers": ["T4"], "profile": SCEPTIC, "proofs": proofs}
        fields |= {"syntax": annotations} if annotations else {}
        return (
            readers_request(WORKED_DRAFT, STARTING, readings, **fields),
            check(
                WORKED_DRAFT,
                STARTING,
                readings,
                "b1",
                SCEPTIC,
                annotations=annotations,
                tiers=["T4"],
                proofs=proofs,
            ),
        )

    def proved(readings: Json, annotations: Json | None = None) -> Json:
        """Return the runs of a server that proves each file that the verdicts wait for."""
        proofs: Json = {}
        while files := asked(readings, proofs, annotations)[1]["prove"]:
            proofs |= dict.fromkeys([item["id"] for item in files], PROVED)
        return proofs

    # The word `event` has the symbol `Event` in the first premise, and the symbol `Occurs`
    # in the first conclusion.
    occurs_lex = [
        {"sym": "Causes", "para": "p01", "span": [11, 12]},
        {"sym": "Occurs", "para": "p01", "span": [13, 14]},
    ]
    conclusion: Json = {"form": "ex c. all e. Occurs(e) -> Causes(c, e)", "lex": occurs_lex}
    two_events = sensed(occurs, one_cause, conclusion)
    # With the first form of the premise, one symbol for the two does not make the step valid.
    no_help = sensed(occurs, {"form": forms["P1"]["form"], "lex": forms["P1"]["lex"]}, conclusion)
    # The words `has a cause` have the symbol `Causes`, and the word `caused` has the symbol
    # `Makes`.
    makes_lex = [
        {"sym": "Makes", "para": "p01", "span": [11, 12]},
        {"sym": "Event", "para": "p01", "span": [13, 14]},
    ]
    two_causes = sensed(
        makes, one_cause, {"form": "ex c. all e. Event(e) -> Makes(c, e)", "lex": makes_lex}
    )
    annotations: Json = {"s1": {"p01": worked_annotation()}}
    return {
        ("check", "one-word-with-two-symbols"): asked(two_events, {}),
        ("check", "one-word-with-two-symbols-and-a-proof"): asked(two_events, proved(two_events)),
        ("check", "one-word-with-two-symbols-and-no-proof"): asked(
            two_events, dict.fromkeys(worked_awaited(two_events), FAILED)
        ),
        ("check", "one-symbol-for-two-that-does-not-close-the-gap"): asked(no_help, {}),
        ("check", "two-forms-of-one-word"): asked(two_causes, proved(two_causes)),
        ("check", "two-forms-of-one-word-with-a-syntax-annotation"): asked(
            two_causes, proved(two_causes, annotations), annotations
        ),
    }


def alternative_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return more cases of the live alternatives of the forms, in `check` (`LOG-ALT`)."""
    stored = worked_stored()
    (second,) = worked_awaited({"b1": stored})
    forms: Json = WORKED_FORMS["props"]

    def with_premise(form: str, alts: Sequence[Json]) -> Json:
        premise = forms["P1"] | {"form": form, "alts": list(alts)}
        return {"b1": worked_changed({"forms": {"props": {"P1": premise}}}, stored)}

    # The two forms of the first premise change places: the step is valid with its first
    # form, and not valid with its alternative.
    other_first = with_premise(
        forms["C1"]["form"], [{"form": forms["P1"]["form"].strip(), "status": "live"}]
    )
    remote = with_premise(forms["P1"]["form"], [{"form": forms["C1"]["form"], "status": "remote"}])
    return {
        ("check", "alternative-that-makes-a-valid-step-not-valid"): worked_asked(
            other_first, proofs={second: PROVED}
        ),
        ("check", "remote-alternative"): worked_asked(remote, proofs={second: PROVED}),
    }


def check_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of `check`, and those of tier T3 in `report` and `doc_status`."""
    stored: Json = reading_put(CIRCLE_DRAFT, CIRCLE_LEXICON, CIRCLE_READING)["reading"]
    readings: Json = {"b1": stored}

    def refused(code: str, message: str, **fields: object) -> tuple[Json, Json]:
        """Return the case of a request that the executable rejects.

        The request is that of the checks on the reading of the draft with
        the circle, with the fields `fields`. A field with the value `...` is
        no field of the request.
        """
        request = readers_request(CIRCLE_DRAFT, CIRCLE_LEXICON, readings, **ASKED)
        changed = {name: value for name, value in (request | fields).items() if value is not ...}
        return changed, rejected(code, message)

    # The reading of the draft for the state of a reader: with open obligations in each
    # paragraph, with an answer to each obligation, and with open obligations in the second
    # paragraph only.
    partial: Json = {"b1": reading_put(STATE_DRAFT, STATE_LEXICON, STATE_READING)["reading"]}
    complete: Json = {"b1": reading_put(STATE_DRAFT, STATE_LEXICON, STATE_COMPLETE)["reading"]}
    first_only_answers = {
        key: answer
        for key, answer in STATE_COMPLETE["answers"].items()
        if key not in {"O:p02:SCOPE:22", "O:p02:SCOPE:36"}
    }
    first_only: Json = {
        "b1": reading_put(
            STATE_DRAFT, STATE_LEXICON, STATE_COMPLETE | {"answers": first_only_answers}
        )["reading"]
    }
    # The reading of the draft with the circle with no answer for the last term: the second
    # paragraph has findings that the response does not give.
    open_term: Json = {
        "b1": reading_put(
            CIRCLE_DRAFT,
            CIRCLE_LEXICON,
            CIRCLE_READING
            | {
                "answers": {
                    key: answer
                    for key, answer in CIRCLE_READING["answers"].items()
                    if key != "O:p02:TERM:16"
                }
            },
        )["reading"]
    }
    # The readings of the draft with the circle by two fresh readers and by the author.
    three: Json = readings | {
        "b2": stored | {"reader": B1 | {"id": "b2"}},
        "a1": stored | {"reader": A1},
    }
    # The findings log of the draft with the circle, with a decision about the first finding.
    first: Json = check(CIRCLE_DRAFT, CIRCLE_LEXICON, readings, "b1", SCEPTIC)
    decided = [
        *first["append"],
        {"finding": first["findings"][0]["id"], "status": "fixed", "blame": "text", "reason": ""},
    ]
    # A reading of the draft with two technical terms. Only the lemma of a syntax annotation
    # names the second term in the second paragraph.
    terms: Json = {
        "b1": reading_put(
            TERMS_DRAFT,
            TERMS_LEXICON,
            TERMS_READING
            | {
                "answers": {
                    "O:p01:TERM:0": {"type": "defined", "unit": "u1"},
                    "O:p02:TERM:1": {"type": "background"},
                }
            },
        )["reading"]
    }
    annotations = {"s1": {"p02": TERMS_ROWS}}
    many: Json = {
        "b1": reading_put(TERM_LIST_DRAFT, TERM_LIST_LEXICON, TERM_LIST_READING)["reading"]
    }
    no_unit: Json = {
        "b1": reading_put(WORKED_DRAFT, STARTING, {"reader": B1, "chains": WORKED_CHAINS})[
            "reading"
        ]
    }
    damaged: Json = {"b1": stored | {"units": [*stored["units"], unit_at("u99", 0, 99)]}}
    knowing: Json = SPECIALIST | {"background": ["machine"]}
    # The requests of `report` and of `doc_status` for the draft with the circle and for the
    # draft for the state of a reader, with a profile.
    circle_words = {
        f"{record['para']}.words": record
        for record in layers(CIRCLE_DRAFT.source, CIRCLE_DRAFT.paras, {})[1]
    }
    in_circle = readers_request(CIRCLE_DRAFT, CIRCLE_LEXICON, three, doc=CIRCLE_HANDLE)
    in_state = readers_request(STATE_DRAFT, STATE_LEXICON, partial, doc=STATE_HANDLE)
    return {
        ("report", "coherence"): (
            in_circle | {"format": "markdown", "profile": SCEPTIC},
            report(
                CIRCLE_HANDLE,
                CIRCLE_DRAFT,
                CIRCLE_LEXICON,
                [],
                "markdown",
                readings=three,
                profile=SCEPTIC,
            ),
        ),
        ("report", "coherence-json"): (
            in_circle | {"format": "json", "profile": SCEPTIC},
            report(
                CIRCLE_HANDLE,
                CIRCLE_DRAFT,
                CIRCLE_LEXICON,
                [],
                "json",
                readings=three,
                profile=SCEPTIC,
            ),
        ),
        ("report", "coherence-with-blocked-paragraphs"): (
            in_state | {"format": "markdown", "profile": SPECIALIST},
            report(
                STATE_HANDLE,
                STATE_DRAFT,
                STATE_LEXICON,
                [],
                "markdown",
                readings=partial,
                profile=SPECIALIST,
            ),
        ),
        ("report", "coherence-with-blocked-paragraphs-json"): (
            in_state | {"format": "json", "profile": SPECIALIST},
            report(
                STATE_HANDLE,
                STATE_DRAFT,
                STATE_LEXICON,
                [],
                "json",
                readings=partial,
                profile=SPECIALIST,
            ),
        ),
        ("report", "profile-and-no-reading"): (
            readers_request(
                CIRCLE_DRAFT,
                CIRCLE_LEXICON,
                {},
                doc=CIRCLE_HANDLE,
                format="markdown",
                profile=SCEPTIC,
            ),
            report(CIRCLE_HANDLE, CIRCLE_DRAFT, CIRCLE_LEXICON, [], "markdown", profile=SCEPTIC),
        ),
        ("report", "profile-that-is-a-name"): (
            in_circle | {"format": "markdown", "profile": "sceptic"},
            rejected("bad-request", 'The field "profile" must be an object.'),
        ),
        ("doc_status", "coherence"): (
            in_circle | {"records": circle_words, "profile": SCEPTIC},
            doc_status(
                CIRCLE_HANDLE, CIRCLE_DRAFT, CIRCLE_LEXICON, [], readings=three, profile=SCEPTIC
            ),
        ),
        ("doc_status", "coherence-after-a-decision"): (
            in_circle | {"records": circle_words, "profile": SCEPTIC, "log": decided},
            doc_status(
                CIRCLE_HANDLE,
                CIRCLE_DRAFT,
                CIRCLE_LEXICON,
                decided,
                readings=three,
                profile=SCEPTIC,
            ),
        ),
        ("doc_status", "profile-and-no-reading"): (
            readers_request(
                CIRCLE_DRAFT,
                CIRCLE_LEXICON,
                {},
                doc=CIRCLE_HANDLE,
                records=circle_words,
                profile=SCEPTIC,
            ),
            doc_status(CIRCLE_HANDLE, CIRCLE_DRAFT, CIRCLE_LEXICON, [], profile=SCEPTIC),
        ),
        ("doc_status", "profile-with-no-name"): (
            in_circle
            | {
                "records": circle_words,
                "profile": {key: value for key, value in SCEPTIC.items() if key != "name"},
            },
            rejected("bad-request", 'The value at "profile" has no field "name".'),
        ),
        ("check", "terms"): (
            readers_request(CIRCLE_DRAFT, CIRCLE_LEXICON, readings, **ASKED),
            first,
        ),
        ("check", "definition-after-the-first-use"): (
            readers_request(STATE_DRAFT, STATE_LEXICON, complete, **ASKED),
            check(STATE_DRAFT, STATE_LEXICON, complete, "b1", SCEPTIC),
        ),
        ("check", "profile-with-a-background-term"): (
            readers_request(STATE_DRAFT, STATE_LEXICON, complete, **ASKED | {"profile": knowing}),
            check(STATE_DRAFT, STATE_LEXICON, complete, "b1", knowing),
        ),
        ("check", "open-obligations-in-each-paragraph"): (
            readers_request(STATE_DRAFT, STATE_LEXICON, partial, **ASKED),
            check(STATE_DRAFT, STATE_LEXICON, partial, "b1", SCEPTIC),
        ),
        ("check", "open-obligations-in-one-paragraph"): (
            readers_request(STATE_DRAFT, STATE_LEXICON, first_only, **ASKED),
            check(STATE_DRAFT, STATE_LEXICON, first_only, "b1", SCEPTIC),
        ),
        ("check", "findings-in-a-blocked-paragraph"): (
            readers_request(CIRCLE_DRAFT, CIRCLE_LEXICON, open_term, **ASKED),
            check(CIRCLE_DRAFT, CIRCLE_LEXICON, open_term, "b1", SCEPTIC),
        ),
        ("check", "two-fresh-readers-and-the-author"): (
            readers_request(CIRCLE_DRAFT, CIRCLE_LEXICON, three, **ASKED),
            check(CIRCLE_DRAFT, CIRCLE_LEXICON, three, "b1", SCEPTIC),
        ),
        ("check", "reading-of-the-author"): (
            readers_request(CIRCLE_DRAFT, CIRCLE_LEXICON, three, **ASKED | {"reader": "a1"}),
            check(CIRCLE_DRAFT, CIRCLE_LEXICON, three, "a1", SCEPTIC),
        ),
        ("check", "findings-with-decisions"): (
            readers_request(CIRCLE_DRAFT, CIRCLE_LEXICON, readings, **ASKED, log=decided),
            check(CIRCLE_DRAFT, CIRCLE_LEXICON, readings, "b1", SCEPTIC, log=decided),
        ),
        ("check", "term-of-a-syntax-annotation"): (
            readers_request(TERMS_DRAFT, TERMS_LEXICON, terms, **ASKED, syntax=annotations),
            check(TERMS_DRAFT, TERMS_LEXICON, terms, "b1", SCEPTIC, annotations=annotations),
        ),
        ("check", "more-findings-than-a-response-lists"): (
            readers_request(TERM_LIST_DRAFT, TERM_LIST_LEXICON, many, **ASKED),
            check(TERM_LIST_DRAFT, TERM_LIST_LEXICON, many, "b1", SCEPTIC),
        ),
        ("check", "reading-with-no-unit"): (
            readers_request(WORKED_DRAFT, STARTING, no_unit, **ASKED),
            check(WORKED_DRAFT, STARTING, no_unit, "b1", SCEPTIC),
        ),
        ("check", "unknown-reader"): refused(
            "unknown-reader",
            'There is no reading of the reader "b7". The readers with a reading are: b1.',
            reader="b7",
        ),
        ("check", "version-with-no-reading"): refused(
            "unknown-reader",
            'There is no reading of the reader "b1". No reader has a reading.',
            readings=...,
        ),
        ("check", "reading-with-a-fault-of-its-form"): refused(
            "bad-reading",
            'The reading of the reader "b1" has a fault of its form. Call report for its '
            "findings, and send the reading again with reading_put.",
            readings=damaged,
        ),
        ("check", "no-tiers"): refused(
            "bad-request", 'The request has no field "tiers".', tiers=...
        ),
        ("check", "no-tier"): refused(
            "bad-request", 'The field "tiers" must name one tier at least.', tiers=[]
        ),
        ("check", "tier-of-another-build"): refused(
            "bad-request", 'The field "tiers[0]" must be "T3" or "T4".', tiers=["T5"]
        ),
        ("check", "tier-two-times"): refused(
            "bad-request", 'The field "tiers[1]" repeats the tier "T3".', tiers=["T3", "T3"]
        ),
        ("check", "tiers-that-are-no-list"): refused(
            "bad-request", 'The field "tiers" must be a list.', tiers="T3"
        ),
        ("check", "no-reader"): refused(
            "bad-request", 'The request has no field "reader".', reader=...
        ),
        ("check", "no-profile"): refused(
            "bad-request", 'The request has no field "profile".', profile=...
        ),
        ("check", "profile-that-is-a-name"): refused(
            "bad-request", 'The field "profile" must be an object.', profile="sceptic"
        ),
    }


def pointer_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the checks of the references and of the pointers."""
    # The reading of the draft with a trigger of each kind by its author: the reader found no
    # delivery for the second promise and no answer to the question.
    uptake: Json = {"a1": reading_put(UPTAKE_DRAFT, STARTING, UPTAKE_READING)["reading"]}
    by_author = ASKED | {"reader": "a1"}
    # The same reading with nothing for the back reference, and with a chain whose one mention
    # is the word that refers to it. The promise and the question have their units.
    no_target: Json = {
        "a1": reading_put(
            UPTAKE_DRAFT,
            STARTING,
            UPTAKE_READING
            | {
                "chains": [
                    UPTAKE_READING["chains"][0],
                    UPTAKE_READING["chains"][1] | {"mentions": [place_at(13, 14, "p02")]},
                ],
                "answers": UPTAKE_READING["answers"]
                | {
                    "O:p02:PROM:11": {"gloss": "the same argument", "delivered": "c3"},
                    "O:p02:BACK:17": {"target": None},
                    "O:p02:QUEST:21": {"type": "open", "answer": "c2"},
                },
            },
        )["reading"]
    }
    # The same reading with two cataphoric references: the first one has a mention after its
    # word, and the second one has none.
    cataphoric: Json = {
        "a1": reading_put(
            UPTAKE_DRAFT,
            STARTING,
            UPTAKE_READING
            | {
                "answers": UPTAKE_READING["answers"]
                | {
                    "O:p02:REF:3": {"type": "chain", "chain": "k1", "cataphoric": True},
                    "O:p02:REF:13": {"type": "chain", "chain": "v1", "cataphoric": True},
                }
            },
        )["reading"]
    }
    return {
        ("check", "pointers"): (
            readers_request(UPTAKE_DRAFT, STARTING, uptake, **by_author),
            check(UPTAKE_DRAFT, STARTING, uptake, "a1", SCEPTIC),
        ),
        ("check", "pointers-with-no-target"): (
            readers_request(UPTAKE_DRAFT, STARTING, no_target, **by_author),
            check(UPTAKE_DRAFT, STARTING, no_target, "a1", SCEPTIC),
        ),
        ("check", "cataphoric-references"): (
            readers_request(UPTAKE_DRAFT, STARTING, cataphoric, **by_author),
            check(UPTAKE_DRAFT, STARTING, cataphoric, "a1", SCEPTIC),
        ),
    }


def claim_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the checks of the claims."""
    # The reading of the worked example with its map (the specification, appendix C). A second
    # reading has a claim with no role in the map, and a third one names no thesis.
    worked: Json = {
        "b1": reading_put(
            WORKED_DRAFT, STARTING, WORKED_READING | {"units": WORKED_MAP_UNITS, "map": WORKED_MAP}
        )["reading"]
    }
    spare_units = [WORKED_MAP_UNITS[0] | {"props": ["P1", "X1"]}, *WORKED_MAP_UNITS[1:]]
    spare_props = WORKED_MAP["props"] | {"X1": {"gloss": "Each cause is an event."}}
    spare: Json = {
        "b1": reading_put(
            WORKED_DRAFT,
            STARTING,
            WORKED_READING | {"units": spare_units, "map": WORKED_MAP | {"props": spare_props}},
        )["reading"]
    }
    no_thesis_map = {key: value for key, value in WORKED_MAP.items() if key != "thesis"}
    no_thesis: Json = {
        "b1": reading_put(
            WORKED_DRAFT,
            STARTING,
            WORKED_READING
            | {
                "units": WORKED_MAP_UNITS,
                "map": no_thesis_map,
                "gist": {"thesis": None, "supports": [], "unargued": []},
            },
        )["reading"]
    }
    return {
        ("check", "worked-example"): (
            readers_request(WORKED_DRAFT, STARTING, worked, **ASKED),
            check(WORKED_DRAFT, STARTING, worked, "b1", SCEPTIC),
        ),
        ("check", "worked-example-for-a-specialist"): (
            readers_request(WORKED_DRAFT, STARTING, worked, **ASKED | {"profile": SPECIALIST}),
            check(WORKED_DRAFT, STARTING, worked, "b1", SPECIALIST),
        ),
        ("check", "claim-with-no-role"): (
            readers_request(WORKED_DRAFT, STARTING, spare, **ASKED),
            check(WORKED_DRAFT, STARTING, spare, "b1", SCEPTIC),
        ),
        ("check", "claim-with-no-role-for-a-specialist"): (
            readers_request(WORKED_DRAFT, STARTING, spare, **ASKED | {"profile": SPECIALIST}),
            check(WORKED_DRAFT, STARTING, spare, "b1", SPECIALIST),
        ),
        ("check", "reading-with-no-thesis"): (
            readers_request(WORKED_DRAFT, STARTING, no_thesis, **ASKED),
            check(WORKED_DRAFT, STARTING, no_thesis, "b1", SCEPTIC),
        ),
    }


def inference_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the checks of the inferences."""
    # Readings of the worked example for the checks of the inferences: a step that the text
    # does not signal, a connective with no premise, and a premise after its conclusion.
    unsignalled_map = WORKED_MAP | {
        "props": WORKED_MAP["props"] | WORKED_MAP_MORE["props"],
        "steps": [*WORKED_MAP["steps"], *WORKED_MAP_MORE["steps"]],
        "attacks": WORKED_MAP_MORE["attacks"],
    }
    unsignalled: Json = {
        "b1": reading_put(
            WORKED_DRAFT,
            STARTING,
            WORKED_READING | {"units": WORKED_MAP_UNITS, "map": unsignalled_map},
        )["reading"]
    }
    no_premise: Json = {
        "b1": reading_put(
            WORKED_DRAFT,
            STARTING,
            WORKED_READING
            | {
                "units": WORKED_MAP_UNITS,
                "map": WORKED_MAP,
                "answers": WORKED_ANSWERS
                | {
                    "O:p01:CONN:6": {
                        "type": "inference",
                        "from": [],
                        "to": "u2",
                        "mode": "deductive",
                    }
                },
            },
        )["reading"]
    }
    late_steps = [
        step | {"prems": ["P1", "P2"]} if step["id"] == "s1" else step
        for step in WORKED_MAP["steps"]
    ]
    late_premise: Json = {
        "b1": reading_put(
            WORKED_DRAFT,
            STARTING,
            WORKED_READING | {"units": WORKED_MAP_UNITS, "map": WORKED_MAP | {"steps": late_steps}},
        )["reading"]
    }
    # The reading of the draft with a trigger of each kind with a map: its units express no
    # proposition, so the step with no marker has no unit.
    mapped: Json = {
        "a1": reading_put(UPTAKE_DRAFT, STARTING, UPTAKE_READING | {"map": UPTAKE_MAP})["reading"]
    }
    return {
        ("check", "step-with-no-marker"): (
            readers_request(WORKED_DRAFT, STARTING, unsignalled, **ASKED | {"profile": SPECIALIST}),
            check(WORKED_DRAFT, STARTING, unsignalled, "b1", SPECIALIST),
        ),
        ("check", "connective-with-no-premise"): (
            readers_request(WORKED_DRAFT, STARTING, no_premise, **ASKED | {"profile": SPECIALIST}),
            check(WORKED_DRAFT, STARTING, no_premise, "b1", SPECIALIST),
        ),
        ("check", "premise-after-its-conclusion"): (
            readers_request(
                WORKED_DRAFT, STARTING, late_premise, **ASKED | {"profile": SPECIALIST}
            ),
            check(WORKED_DRAFT, STARTING, late_premise, "b1", SPECIALIST),
        ),
        ("check", "step-with-no-unit"): (
            readers_request(
                UPTAKE_DRAFT, STARTING, mapped, **ASKED | {"reader": "a1", "profile": SPECIALIST}
            ),
            check(UPTAKE_DRAFT, STARTING, mapped, "a1", SPECIALIST),
        ),
    }


def supposition_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the checks of the suppositions."""
    # Readings of the draft for the state of a reader for the checks of the suppositions: no
    # step outside the supposition uses it; the author asserts outside it what the text has
    # inside it; and the text of the first paragraph ends in the supposition.
    state_map: Json = STATE_COMPLETE["map"]
    unused_steps = [
        step | {"prems": ["R"]} if step["id"] == "s2" else step for step in state_map["steps"]
    ]
    unused: Json = {
        "b1": reading_put(
            STATE_DRAFT,
            STATE_LEXICON,
            STATE_COMPLETE | {"map": state_map | {"steps": unused_steps}},
        )["reading"]
    }
    leaking_units = [
        unit | {"props": ["B", "F"]} if unit["id"] == "u10" else unit
        for unit in STATE_COMPLETE["units"]
    ]
    leaking: Json = {
        "b1": reading_put(STATE_DRAFT, STATE_LEXICON, STATE_COMPLETE | {"units": leaking_units})[
            "reading"
        ]
    }
    first_units = [
        unit | {"ctx": "s3"} if unit["id"] == "u5" else unit
        for unit in STATE_COMPLETE["units"]
        if unit["para"] == "p01"
    ]
    first_answers = {
        key: answer for key, answer in STATE_COMPLETE["answers"].items() if ":p01:" in key
    } | {"O:p01:TERM:1": {"type": "background"}}
    first_steps = [
        step | {"ctx": "s3"} for step in state_map["steps"] if step["id"] in {"s1", "s2"}
    ]
    unended: Json = {
        "b1": reading_put(
            STATE_DRAFT,
            STATE_LEXICON,
            {
                "reader": B1,
                "chains": [
                    chain
                    | {"mentions": [item for item in chain["mentions"] if item["para"] == "p01"]}
                    for chain in STATE_COMPLETE["chains"]
                    if chain["id"] == "m1"
                ],
                "units": first_units,
                "answers": first_answers,
                "map": {"props": state_map["props"], "steps": first_steps, "thesis": "C"},
            },
        )["reading"]
    }
    in_state = ASKED | {"profile": SPECIALIST}
    return {
        ("check", "supposition-with-no-conclusion"): (
            readers_request(STATE_DRAFT, STATE_LEXICON, unused, **in_state),
            check(STATE_DRAFT, STATE_LEXICON, unused, "b1", SPECIALIST),
        ),
        ("check", "proposition-outside-its-supposition"): (
            readers_request(STATE_DRAFT, STATE_LEXICON, leaking, **in_state),
            check(STATE_DRAFT, STATE_LEXICON, leaking, "b1", SPECIALIST),
        ),
        ("check", "text-that-ends-in-a-supposition"): (
            readers_request(STATE_DRAFT, STATE_LEXICON, unended, **in_state),
            check(STATE_DRAFT, STATE_LEXICON, unended, "b1", SPECIALIST),
        ),
    }


def dialectic_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the checks of the dialectic."""
    state_map: Json = STATE_COMPLETE["map"]

    def stored(**sections: object) -> Json:
        """Return the readings of the state draft with the sections `sections` in the reading."""
        sent = STATE_COMPLETE | sections
        return {"b1": reading_put(STATE_DRAFT, STATE_LEXICON, sent)["reading"]}

    def units_with(name: str, **fields: object) -> list[Json]:
        """Return the units of the reading with the fields `fields` in the unit `name`."""
        return [unit | fields if unit["id"] == name else unit for unit in STATE_COMPLETE["units"]]

    # The author gives no reply to the critics: the map has their attack only.
    no_reply = stored(map=state_map | {"attacks": state_map["attacks"][:1]})
    # The reader cannot tell if the author holds the view of the critics.
    unclear = stored(units=units_with("u7", endorse="unclear"))
    # A unit of the author asserts what the author rejects as the view of the critics.
    clash = stored(units=units_with("u10", props=["B", "M"]))
    in_state = ASKED | {"profile": SPECIALIST}
    return {
        ("check", "objection-with-no-reply"): (
            readers_request(STATE_DRAFT, STATE_LEXICON, no_reply, **in_state),
            check(STATE_DRAFT, STATE_LEXICON, no_reply, "b1", SPECIALIST),
        ),
        ("check", "view-with-no-clear-side-of-the-author"): (
            readers_request(STATE_DRAFT, STATE_LEXICON, unclear, **in_state),
            check(STATE_DRAFT, STATE_LEXICON, unclear, "b1", SPECIALIST),
        ),
        ("check", "proposition-and-its-denial"): (
            readers_request(STATE_DRAFT, STATE_LEXICON, clash, **in_state),
            check(STATE_DRAFT, STATE_LEXICON, clash, "b1", SPECIALIST),
        ),
    }


def second_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return a second case with a finding for the checks of tier T3 that have one case only.

    The first reading is that of the draft with a trigger of each kind: the
    reader finds nothing for the second back reference, no premise for the
    connective, no side of the author for the first view, and no thesis. The
    second reading is that of the draft for the state of a reader: a step has
    a premise that the text states after its conclusion, the attack of the
    critics is on a premise and has no reply, and a unit of the author denies
    what another unit of the author asserts.
    """
    uptake_units = [
        unit | {"endorse": "unclear"} if unit["id"] == "a1" else unit
        for unit in UPTAKE_READING["units"]
    ]
    no_premise: Json = {"type": "inference", "from": [], "to": "a2", "mode": "deductive"}
    uptake: Json = {
        "a1": reading_put(
            UPTAKE_DRAFT,
            STARTING,
            UPTAKE_READING
            | {
                "units": uptake_units,
                "answers": UPTAKE_READING["answers"]
                | {"O:p01:CONN:14": no_premise, "O:p02:BACK:19": {"target": None}},
                "gist": {"thesis": None, "supports": [], "unargued": ["c1"]},
            },
        )["reading"]
    }
    state_map: Json = STATE_COMPLETE["map"]
    state_units = [
        unit | {"force": "deny", "props": ["R"]} if unit["id"] == "u2" else unit
        for unit in STATE_COMPLETE["units"]
    ]
    state: Json = {
        "b1": reading_put(
            STATE_DRAFT,
            STATE_LEXICON,
            STATE_COMPLETE
            | {
                "units": state_units,
                "map": state_map
                | {
                    "steps": [
                        step | {"prems": ["F", "B"]} if step["id"] == "s2" else step
                        for step in state_map["steps"]
                    ],
                    "attacks": [
                        {"id": "a1", "src": "o1", "tgt": "s4", "how": "undermine", "on": "B"}
                    ],
                },
            },
        )["reading"]
    }
    by_author = ASKED | {"reader": "a1"}
    return {
        ("check", "reading-that-finds-nothing"): (
            readers_request(UPTAKE_DRAFT, STARTING, uptake, **by_author),
            check(UPTAKE_DRAFT, STARTING, uptake, "a1", SCEPTIC),
        ),
        ("check", "attack-on-a-premise"): (
            readers_request(STATE_DRAFT, STATE_LEXICON, state, **ASKED),
            check(STATE_DRAFT, STATE_LEXICON, state, "b1", SCEPTIC),
        ),
    }


def probe_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the background probe.

    The draft with the circle uses four technical terms. It defines the term
    `cause` in the sentence of its first use, it defines the term `effect`
    after its first use, and it gives no definition of the term `faculty`.
    """
    readings: Json = {"b1": reading_put(CIRCLE_DRAFT, CIRCLE_LEXICON, CIRCLE_READING)["reading"]}

    def probed(*background: str) -> tuple[Json, Json]:
        """Return the case of the checks for a specialist with the background `background`."""
        profile: Json = SPECIALIST | {"background": list(background)}
        return (
            readers_request(CIRCLE_DRAFT, CIRCLE_LEXICON, readings, **ASKED | {"profile": profile}),
            check(CIRCLE_DRAFT, CIRCLE_LEXICON, readings, "b1", profile),
        )

    return {
        ("check", "background-terms-that-the-text-needs"): probed(
            "faculty", "qualia", "effect", "cause", "motive"
        ),
        ("check", "background-term-that-the-text-needs"): probed("faculty"),
        ("check", "background-term-that-the-text-defines"): probed("cause", "qualia"),
    }


def closed_list(names: Sequence[str]) -> str:
    """Return the names of a closed list for a message: `"a", "b" or "c"`."""
    quoted = [f'"{name}"' for name in names]
    return f"{', '.join(quoted[:-1])} or {quoted[-1]}"


def with_steps(*more: Json, **changes: Json) -> Json:
    """Return the reading with schemes, with other steps.

    The step with each id has the fields `changes[id]` too, and the steps
    `more` are after the steps of the reading.
    """
    steps = [step | changes.get(step["id"], {}) for step in SCHEMED_STEPS]
    return SCHEMED_READING | {"map": SCHEMED_READING["map"] | {"steps": [*steps, *more]}}


def with_map(sent: Json, **fields: object) -> Json:
    """Return a reading with the fields `fields` in its map."""
    return sent | {"map": sent["map"] | fields}


def with_units(sent: Json, **changes: Json) -> Json:
    """Return a reading with the fields `changes[id]` in the unit with each id."""
    return sent | {"units": [unit | changes.get(unit["id"], {}) for unit in sent["units"]]}


def checked(
    sent: Json, draft: Draft = SCHEMED_DRAFT, profile: Json = SPECIALIST
) -> tuple[Json, Json]:
    """Return the case of the checks of tier T3 on a reading of a draft, for a profile."""
    readings: Json = {"b1": reading_put(draft, STARTING, sent)["reading"]}
    fields = ASKED | {"profile": profile}
    return (
        readers_request(draft, STARTING, readings, **fields),
        check(draft, STARTING, readings, "b1", profile),
    )


def put(sent: Json) -> tuple[Json, Json]:
    """Return the case of a call of `reading_put` with a reading of the draft with schemes."""
    return (
        reading_request(SCHEMED_DRAFT, STARTING, sent),
        reading_put(SCHEMED_DRAFT, STARTING, sent),
    )


def scheme_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the schemes of the steps."""
    own: Json = SCHEMED_READING["map"]

    # The step from a similar case names the two cases and not what makes them alike.
    open_slot = with_steps(s2={"scheme": "analogy", "slots": {"K": "source", "L": "target"}})
    # The first step has a premise with a slot of another scheme, and a premise with no slot.
    no_fit = with_steps(s1={"slots": {"E": "goal"}})
    # The second step has seven premises: five of them are no propositions of a unit.
    more = {f"K{number}": {"gloss": f"Reason {number}."} for number in range(1, 6)}
    many = with_map(with_steps(s2={"prems": ["K", "L", *more]}), props=own["props"] | more)
    # The step of the critics does not say who the source is: it is no step of the author.
    position = with_steps(o1={"scheme": "expert", "slots": {"T": "said"}})
    return {
        ("reading_put", "schemes"): put(SCHEMED_READING),
        ("reading_put", "scheme-and-slots-that-are-absent"): put(
            with_steps(s2={"scheme": None, "slots": None}, o1={"scheme": None, "slots": {}})
        ),
        ("reading_put", "slot-of-no-premise"): put(
            with_steps(s1={"slots": {"E": "expert", "S": "said", "C": "said", "X": "access"}})
        ),
        ("reading_put", "scheme-of-no-list"): (
            reading_request(SCHEMED_DRAFT, STARTING, with_steps(s1={"scheme": "induction"})),
            rejected(
                "bad-request",
                f'The field "map.steps[0].scheme" must be {closed_list(list(rstate.SCHEMES))}.',
            ),
        ),
        ("reading_put", "slot-of-no-list"): (
            reading_request(SCHEMED_DRAFT, STARTING, with_steps(s1={"slots": {"E": "reason"}})),
            rejected(
                "bad-request",
                f'The field "map.steps[0].slots.E" must be {closed_list(SLOT_NAMES)}.',
            ),
        ),
        ("check", "steps-with-schemes"): checked(SCHEMED_READING),
        ("check", "scheme-with-an-open-slot"): checked(open_slot),
        ("check", "step-that-does-not-fit-its-scheme"): checked(no_fit),
        ("check", "step-with-seven-premises"): checked(many),
        ("check", "position-with-an-open-slot"): checked(position),
    }


def unsignalled(name: str, prems: Sequence[str], concl: str, **more: object) -> Json:
    """Return a step that the text presents as defeasible and does not signal."""
    step: Json = {"id": name, "prems": list(prems), "concl": concl, "mode": "defeasible"}
    return step | {"marker": None, "ctx": "root"} | more


def label_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the labels of the steps, and of the checks of their support."""
    own: Json = SCHEMED_READING["map"]
    rebuttal: Json = {"id": "a1", "src": "o1", "tgt": "s1", "how": "rebut"}
    # The reader raises two questions about the step from what an expert said, one of them
    # two times, and a question about the step of the critics.
    asked = with_steps(s1={"raised": [2, 5, 2]}, o1={"raised": [1]})
    # The step of the critics rebuts the step of the author. The question about the step of
    # the critics takes it out, so the step of the author is in again.
    defended = with_map(with_steps(o1={"raised": [1]}), attacks=[rebuttal])
    # A general claim from one example, and from two examples. In the second reading, the
    # units give the examples as examples: the step does not rest on the word of the author
    # only.
    one = with_steps(s2={"prems": ["K"], "scheme": "example", "slots": {"K": "case"}})
    two = with_units(
        with_steps(s2={"scheme": "example", "slots": {"K": "case", "L": "case"}}),
        u4={"force": "exemplify"},
        u5={"force": "exemplify"},
    )
    # The text only promises to show a premise of the second step.
    promised = with_units(SCHEMED_READING, u4={"force": "promise"})
    # The author reports what Kripke says and agrees with it, and people in general know what
    # a clock does: the two arguments do not rest on the word of the author only.
    grounded = with_units(
        SCHEMED_READING,
        u2={"force": "report", "holder": "kripke", "endorse": "yes"},
        u4={"holder": "common"},
    )
    # Two steps argue for one proposition, and a step has this proposition as its premise.
    # The critics attack one of the two steps, and then the two of them.
    props = own["props"] | {"Z": {"gloss": "A mind is a machine."}}
    forked = with_map(
        with_steps(
            unsignalled("s4", ["L"], "M"), unsignalled("s5", ["M"], "Z"), s2={"prems": ["K"]}
        ),
        props=props,
        attacks=[rebuttal | {"tgt": "s2"}],
    )
    felled = with_map(
        forked, attacks=[rebuttal | {"tgt": "s2"}, rebuttal | {"id": "a2", "tgt": "s4"}]
    )
    # Two steps that need each other, and a step that needs the two of them.
    circle = with_steps(unsignalled("c1", ["K"], "L"), unsignalled("c2", ["L"], "K"))
    # A step with the conclusion of the first step as a premise, for the attacks on a premise.
    longer = with_map(with_steps(unsignalled("s3", ["C", "M"], "Z")), props=props)
    undermining: Json = {"src": "o1", "tgt": "s1", "how": "undermine"}
    # Four attacks with a fault of their form: an attack that undermines and names no premise,
    # an attack that rebuts and names a premise, an attack on a proposition that is no premise
    # of its target, and an attack on a premise that a step argues for. The last attack is on
    # a premise with no argument.
    wrong = [
        undermining | {"id": "a1"},
        rebuttal | {"id": "a2", "on": "E"},
        undermining | {"id": "a3", "on": "K"},
        undermining | {"id": "a4", "tgt": "s3", "on": "C"},
    ]
    sound = undermining | {"id": "a5", "on": "E"}
    zero = reading_request(SCHEMED_DRAFT, STARTING, with_steps(s1={"raised": [2, 0]}))
    no_number = reading_request(SCHEMED_DRAFT, STARTING, with_steps(s1={"raised": ["2"]}))
    return {
        ("reading_put", "critical-questions"): put(asked),
        ("reading_put", "questions-that-are-absent"): put(
            with_steps(s1={"raised": []}, o1={"raised": None})
        ),
        ("reading_put", "question-of-no-scheme"): put(
            with_steps(
                unsignalled("s3", ["K"], "L", scheme="deduction", raised=[1]),
                s1={"raised": [6, 7, 9, 7]},
                s2={"raised": [1, 2]},
            )
        ),
        ("reading_put", "question-with-the-number-zero"): (
            zero,
            rejected(
                "bad-request",
                'The field "map.steps[0].raised[1]" must be the number of a critical question: '
                "the first question has the number 1.",
            ),
        ),
        ("reading_put", "question-that-is-no-number"): (
            no_number,
            rejected(
                "bad-request",
                'The field "map.steps[0].raised[0]" must be a whole number that is not negative.',
            ),
        ),
        ("reading_put", "attacks-with-a-wrong-form"): put(
            with_map(longer, attacks=[*wrong, sound])
        ),
        ("reading_put", "attack-on-a-premise-with-no-argument"): put(
            with_map(longer, attacks=[sound])
        ),
        ("check", "critical-questions"): checked(asked),
        ("check", "question-about-an-objection"): checked(defended),
        ("check", "objection-to-a-step"): checked(with_map(SCHEMED_READING, attacks=[rebuttal])),
        ("check", "general-claim-from-one-example"): checked(one),
        ("check", "general-claim-from-two-examples"): checked(two),
        ("check", "premise-that-the-text-promises"): checked(promised),
        ("check", "arguments-with-a-ground"): checked(grounded),
        ("check", "premise-with-two-arguments"): checked(forked),
        ("check", "premise-with-no-argument-left"): checked(felled),
        ("check", "circle-of-steps"): checked(circle),
        **table_cases(),
        **thesis_cases(forked, felled, circle),
    }


def thesis_cases(
    forked: Json, felled: Json, circle: Json
) -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the status of the thesis.

    `forked` has two arguments for a proposition, with an attack on one of
    them; `felled` has an attack on each of the two; `circle` has two steps
    that need each other.
    """
    own: Json = SCHEMED_READING["map"]
    rebuttal: Json = {"id": "a1", "src": "o1", "tgt": "s1", "how": "rebut"}
    # The step of the thesis has a premise that no unit of the text states.
    unstated = with_map(
        with_steps(
            s1={"prems": ["E", "S", "X"], "slots": {"E": "expert", "S": "said", "X": "access"}}
        ),
        props=own["props"] | {"X": {"gloss": "Kripke read each paper about names."}},
    )
    # The text only supposes what the map gives as the thesis.
    supposed = with_map(with_units(SCHEMED_READING, u4={"force": "suppose"}), thesis="K")
    # The text supposes that a clock follows rules, draws a conclusion under the supposition,
    # and then draws the conditional outside it. A reader who accepts no word of the author
    # has the conditional.
    conditional = with_map(
        with_units(
            with_steps(unsignalled("s3", ["M"], "Z", mode="deductive"), s2={"ctx": "u4"}),
            u4={"force": "suppose"},
            u5={"ctx": "u4"},
            u6={"ctx": "u4"},
        ),
        props=own["props"] | {"Z": {"gloss": "If a clock follows rules, a mind follows rules."}},
        thesis="Z",
    )
    # The text presents the first step as necessary, and the reader raises two questions about
    # it: one about its inference, and one about a premise.
    necessary = with_steps(s1={"mode": "deductive", "raised": [2, 1]})
    # The critics attack the two steps of the author, and the gist has the conclusion of the
    # second step as the thesis: the reading has two propositions of the thesis.
    both = with_map(SCHEMED_READING, attacks=[rebuttal, rebuttal | {"id": "a2", "tgt": "s2"}])
    both = both | {"gist": {"thesis": "u6", "supports": ["u4", "u5"], "unargued": []}}
    return {
        ("check", "thesis-with-a-premise-that-no-unit-states"): checked(unstated),
        ("check", "thesis-that-the-text-only-supposes"): checked(supposed),
        ("check", "conclusion-of-a-supposition-for-a-sceptic"): checked(
            conditional, profile=SCEPTIC
        ),
        ("check", "necessary-step-with-a-question"): checked(necessary),
        ("check", "thesis-of-the-map-and-thesis-of-the-gist"): checked(both),
        ("check", "thesis-with-an-argument-that-stands"): checked(with_map(forked, thesis="Z")),
        ("check", "thesis-with-no-argument-that-stands"): checked(with_map(felled, thesis="Z")),
        ("check", "thesis-in-a-circle"): checked(with_map(circle, thesis="M")),
    }


TABLE_DRAFT = Draft("Names are rigid.\n", ["Names are rigid."], {})
"""A draft of one sentence, for the readings with a step for each scheme."""


def table_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases that read each line of the tables of the schemes.

    A step with a premise for each slot has a fault of its form for each slot
    that its scheme does not have. A step with no premise has an open slot for
    each slot that its scheme needs, and it raises each critical question of
    its scheme. A response lists 30 findings at most, so the schemes are in
    two parts.
    """
    names = list(rstate.SCHEMES)
    half = 7
    slots = {f"P-{slot}": slot for slot in SLOT_NAMES}
    props = {"Y": {"gloss": "Names are rigid."}} | {
        name: {"gloss": f"A premise for the slot {slot}."} for name, slot in slots.items()
    }

    def table(steps: Sequence[Json]) -> tuple[Json, Json]:
        sent: Json = {
            "reader": B1,
            "units": [unit_at("u1", 0, 3, props=["Y"])],
            "map": {"props": props, "steps": list(steps), "thesis": "Y"},
        }
        return checked(sent, TABLE_DRAFT)

    def full(scheme: str) -> Json:
        step = unsignalled(scheme, list(slots), "Y", scheme=scheme, slots=slots)
        return step | {"mode": "deductive"}

    def empty(scheme: str) -> Json:
        raised = list(range(1, len(reading.QUESTIONS[scheme]) + 1))
        return unsignalled(scheme, [], "Y", scheme=scheme, raised=raised)

    return {
        ("check", "first-schemes-with-each-slot"): table([full(name) for name in names[:half]]),
        ("check", "last-schemes-with-each-slot"): table([full(name) for name in names[half:]]),
        ("check", "first-schemes-with-no-premise"): table([empty(name) for name in names[:half]]),
        ("check", "last-schemes-with-no-premise"): table([empty(name) for name in names[half:]]),
    }


SLOT_NAMES = (
    "premise",
    "definition",
    "general",
    "instance",
    "condition",
    "limit",
    "goal",
    "problem",
    "means",
    "feasible",
    "who",
    "needs",
    "provides",
    "case",
    "result",
    "observed",
    "explanation",
    "rival",
    "principle",
    "cause",
    "effect",
    "source",
    "target",
    "similarity",
    "past-work",
    "self-assessment",
    "expert",
    "perceived",
    "said",
    "witness",
    "access",
    "sign",
)
"""The names of the slots of the schemes, in the order of the closed list of the executable."""


# A draft with ranges. In the first paragraph, three start forms have an end form after them
# in their sentence: two ranges, and words that give no range. In the second paragraph, the
# end form is in the next sentence. The reader `b1` finds no scale for the first range, and
# gives the scale of the second one with a second answer that is live.
RANGES = [
    (
        "The tool helps a firm, from startups to banks. It grew from 1990 to 2000. From here "
        "we go to the gain."
    ),
    "We start from one place. Then we go to the next.",
]
RANGES_DRAFT = Draft("\n\n".join(RANGES) + "\n", RANGES, {})
RANGES_HANDLE = f"doc-{sha(RANGES_DRAFT.source)[:4]}@v001"
RANGES_READING: Json = {
    "reader": B1,
    "units": [unit_at("u1", 0, 11), unit_at("u2", 11, 18), unit_at("u3", 18, 26)],
    "answers": {
        "O:p01:RANGE:6": {"scale": None},
        "O:p01:RANGE:13": {"scale": " time ", "alts": [{"scale": None, "status": "live"}]},
        "O:p01:RANGE:18": {"na": "other-sense"},
    },
}


def range_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the kind `RANGE`: its obligations, and the answers of a reading."""
    stored: Json = {"b1": reading_put(RANGES_DRAFT, STARTING, RANGES_READING)["reading"]}

    def answered(answer: Json) -> Json:
        return reading_request(
            RANGES_DRAFT, STARTING, {"reader": B1, "answers": {"O:p01:RANGE:6": answer}}
        )

    return {
        ("obligations", "ranges"): (
            obligations_request(RANGES_DRAFT, STARTING),
            obligations(RANGES_DRAFT, STARTING),
        ),
        ("obligations", "ranges-only"): (
            obligations_request(RANGES_DRAFT, STARTING, kinds=["RANGE"]),
            obligations(RANGES_DRAFT, STARTING, kinds=["RANGE"]),
        ),
        ("reading_put", "ranges"): (
            reading_request(RANGES_DRAFT, STARTING, RANGES_READING),
            reading_put(RANGES_DRAFT, STARTING, RANGES_READING),
        ),
        ("reading_put", "range-with-no-scale"): (
            answered({}),
            rejected("bad-request", 'The value at "answers.O:p01:RANGE:6" has no field "scale".'),
        ),
        ("reading_put", "range-with-a-scale-of-spaces"): (
            answered({"scale": "  "}),
            rejected(
                "bad-request",
                'The field "answers.O:p01:RANGE:6.scale" must say in some words which scale joins '
                "the two ends of the range, or it must be null.",
            ),
        ),
        ("style_check", "ranges-for-a-reader"): (
            obligations_request(RANGES_DRAFT, STARTING, readings=stored),
            style_check(RANGES_DRAFT.source, RANGES, STARTING, readings=stored),
        ),
        ("report", "ranges"): (
            obligations_request(
                RANGES_DRAFT, STARTING, doc=RANGES_HANDLE, format="markdown", readings=stored
            ),
            report(RANGES_HANDLE, RANGES_DRAFT, STARTING, [], "markdown", readings=stored),
        ),
    }


# The draft with quotations and citations, for the kinds `QUOTE` and `CITE`. The reader `b1`
# names the source of the first two quotations, with a second reading of the second one,
# and no source for two others. The reader `b2` has no second reading.
CITED_DRAFT = Draft(CITED_SOURCE, CITED, {})
CITED_HANDLE = f"doc-{sha(CITED_SOURCE)[:4]}@v001"
CITED_READING: Json = {
    "reader": B1,
    "units": [unit_at("u1", 0, 10), unit_at("u2", 10, 24), unit_at("u3", 0, 6, "p03")],
    "answers": {
        "O:p01:CITE:0": {"claim": "u1"},
        "O:p01:QUOTE:4": {"source": "smith2020"},
        "O:p01:CITE:10": {"claim": None},
        "O:p01:QUOTE:14": {
            "source": "jones2021",
            "alts": [{"source": None, "status": "live"}],
        },
        "O:p01:QUOTE:29": {"source": None},
        "O:p02:QUOTE:0": {"source": "smith2020"},
        "O:p02:CITE:8": {"na": "quoted"},
        "O:p03:CITE:0": {"claim": "u3", "alts": [{"claim": None, "status": "live"}]},
        "O:p03:QUOTE:9": {"source": None},
    },
}


def quotation_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the kinds `QUOTE` and `CITE`, with the answers of two readings."""
    other: Json = CITED_READING | {
        "reader": B1 | {"id": "b2"},
        "answers": {
            "O:p01:CITE:0": {"claim": "u1"},
            "O:p01:QUOTE:14": {"source": "jones2021"},
            "O:p03:CITE:0": {"claim": "u3"},
        },
    }
    both: Json = {
        "b1": reading_put(CITED_DRAFT, STARTING, CITED_READING)["reading"],
        "b2": reading_put(CITED_DRAFT, STARTING, other)["reading"],
    }
    unknown: Json = CITED_READING | {"answers": {"O:p01:CITE:0": {"claim": "u9"}}}

    def answered(key: str, answer: Json) -> Json:
        return reading_request(CITED_DRAFT, STARTING, {"reader": B1, "answers": {key: answer}})

    return {
        ("obligations", "quotations-and-citations"): (
            obligations_request(CITED_DRAFT, STARTING),
            obligations(CITED_DRAFT, STARTING),
        ),
        ("obligations", "quotations-and-citations-only"): (
            obligations_request(CITED_DRAFT, STARTING, kinds=["QUOTE", "CITE"]),
            obligations(CITED_DRAFT, STARTING, kinds=["QUOTE", "CITE"]),
        ),
        ("reading_put", "quotations-and-citations"): (
            reading_request(CITED_DRAFT, STARTING, CITED_READING),
            reading_put(CITED_DRAFT, STARTING, CITED_READING),
        ),
        ("reading_put", "quotation-with-no-source-field"): (
            answered("O:p01:QUOTE:4", {}),
            rejected("bad-request", 'The value at "answers.O:p01:QUOTE:4" has no field "source".'),
        ),
        ("reading_put", "quotation-with-a-source-that-is-no-key"): (
            answered("O:p01:QUOTE:4", {"source": "Smith (2020)"}),
            rejected(
                "bad-request",
                'The field "answers.O:p01:QUOTE:4.source" must be the citation key of a source, '
                'such as "smith2020", or null.',
            ),
        ),
        ("reading_put", "citation-for-the-claim-of-no-unit"): (
            reading_request(CITED_DRAFT, STARTING, unknown),
            reading_put(CITED_DRAFT, STARTING, unknown),
        ),
        ("reading_put", "citation-with-no-claim-field"): (
            answered("O:p01:CITE:0", {}),
            rejected("bad-request", 'The value at "answers.O:p01:CITE:0" has no field "claim".'),
        ),
        ("diff", "quotations-and-citations"): (
            diff_request(CITED_DRAFT, STARTING, both, "b1", "b2", kinds=["QUOTE", "CITE"]),
            diff(CITED_DRAFT, STARTING, both, ("b1", "b2"), kinds=["QUOTE", "CITE"]),
        ),
        ("style_check", "quotations-for-two-readers"): (
            obligations_request(CITED_DRAFT, STARTING, readings=both),
            style_check(CITED_DRAFT.source, CITED, STARTING, readings=both),
        ),
        ("style_check", "quotations-with-no-reading"): (
            obligations_request(CITED_DRAFT, STARTING, packs=["scholarly"]),
            style_check(CITED_DRAFT.source, CITED, STARTING, packs=["scholarly"]),
        ),
        ("report", "quotations-and-citations"): (
            obligations_request(
                CITED_DRAFT, STARTING, doc=CITED_HANDLE, format="markdown", readings=both
            ),
            report(CITED_HANDLE, CITED_DRAFT, STARTING, [], "markdown", readings=both),
        ),
    }


# A sentence with a phrase that a reader can attach in two ways: to the verb, or to the
# noun before it.
ATTACHED = ["We saw the man with the telescope."]
ATTACHED_DRAFT = Draft(ATTACHED[0] + "\n", ATTACHED, {})
ATTACHED_HANDLE = f"doc-{sha(ATTACHED_DRAFT.source)[:4]}@v001"


def attached_rows(head: int, mark: int = 2) -> str:
    """Return an annotation of that sentence.

    `head` is the id of the head of the word `telescope`: 2 for the verb, and
    4 for the noun. `mark` is the id of the head of the full stop.
    """
    return conllu(
        [
            row(1, "We", "PRON", 2, "nsubj"),
            row(2, "saw", "VERB", 0, "root", lemma="see", feats=PAST),
            row(3, "the", "DET", 4, "det"),
            row(4, "man", "NOUN", 2, "obj"),
            row(5, "with", "ADP", 7, "case"),
            row(6, "the", "DET", 7, "det"),
            row(7, "telescope", "NOUN", head, "obl" if head == 2 else "nmod"),  # noqa: PLR2004
            row(8, ".", "PUNCT", mark, "punct"),
        ]
    )


def attachment_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of `DIFF-ATTACH`: two annotations of one paragraph.

    The reader `s1` attaches the phrase to the verb. The parser attaches it to
    the noun, and a second model reader attaches it as `s1` does.
    """
    apart: Json = {"s1": {"p01": attached_rows(2)}, "parser": {"p01": attached_rows(4)}}
    same: Json = {"s1": {"p01": attached_rows(2)}, "parser": {"p01": attached_rows(2, 4)}}
    three: Json = apart | {"s2": {"p01": attached_rows(2)}}
    words = {
        f"{record['para']}.words": record
        for record in layers(ATTACHED_DRAFT.source, ATTACHED, {})[1]
    }

    def checked(layer: Json) -> tuple[Json, Json]:
        return (
            obligations_request(ATTACHED_DRAFT, STARTING, syntax=layer, packs=["format"]),
            style_check(
                ATTACHED_DRAFT.source, ATTACHED, STARTING, packs=["format"], annotations=layer
            ),
        )

    return {
        ("style_check", "two-annotations-with-two-heads"): checked(apart),
        ("style_check", "two-annotations-with-the-same-heads"): checked(same),
        ("style_check", "three-annotations-and-one-with-another-head"): checked(three),
        ("doc_status", "two-annotations-with-two-heads"): (
            obligations_request(
                ATTACHED_DRAFT, STARTING, doc=ATTACHED_HANDLE, records=words, syntax=apart
            ),
            doc_status(ATTACHED_HANDLE, ATTACHED_DRAFT, STARTING, [], annotations=apart),
        ),
        ("report", "two-annotations-with-two-heads"): (
            obligations_request(
                ATTACHED_DRAFT, STARTING, doc=ATTACHED_HANDLE, format="markdown", syntax=apart
            ),
            report(ATTACHED_HANDLE, ATTACHED_DRAFT, STARTING, [], "markdown", annotations=apart),
        ),
    }


def parser_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of `syntax_parse`: the words for a parser, and the rows of a parser.

    The output of the parser for the first paragraph has forms in lower case,
    a value in the column XPOS and a value in the column MISC. The output for
    the second paragraph has a comment and a range line.
    """
    output = ANNOTATED.replace("1\tIt\tit\tPRON\t_\t_", "1\tit\tit\tPRON\tPRP\t_").replace(
        "\t_\t_\n", "\t_\tSpaceAfter=No\n", 1
    )
    merged = ANNOTATED.split("\n\n", maxsplit=1)[0] + "\n"
    stored: Json = {"s1": {"p01": ANNOTATED}}
    return {
        ("syntax_parse", "words-for-a-parser"): (
            parse_request(SYNTAX_DRAFT, "p01", "parser"),
            syntax_parse(SYNTAX_DRAFT, "p01", "parser"),
        ),
        ("syntax_parse", "words-of-a-token-of-two-words"): (
            parse_request(SYNTAX_DRAFT, "p02", "ud-1"),
            syntax_parse(SYNTAX_DRAFT, "p02", "ud-1"),
        ),
        ("syntax_parse", "rows-of-a-parser"): (
            parse_request(SYNTAX_DRAFT, "p01", "parser", output),
            syntax_parse(SYNTAX_DRAFT, "p01", "parser", output),
        ),
        ("syntax_parse", "rows-with-a-comment-and-a-range-line"): (
            parse_request(SYNTAX_DRAFT, "p02", "parser", RANGED),
            syntax_parse(SYNTAX_DRAFT, "p02", "parser", RANGED),
        ),
        ("syntax_parse", "rows-after-the-annotation-of-a-reader"): (
            parse_request(SYNTAX_DRAFT, "p01", "t1", ANNOTATED, annotations=stored),
            syntax_parse(SYNTAX_DRAFT, "p01", "t1", ANNOTATED, annotations=stored),
        ),
        ("syntax_parse", "output-with-one-sentence-for-two"): (
            parse_request(SYNTAX_DRAFT, "p01", "parser", merged),
            syntax_parse(SYNTAX_DRAFT, "p01", "parser", merged),
        ),
        ("syntax_parse", "output-that-is-not-conllu"): (
            parse_request(SYNTAX_DRAFT, "p01", "parser", "It follows.\n"),
            bad_conllu("It follows.\n", "parsed"),
        ),
        ("syntax_parse", "paragraph-with-no-word"): (
            parse_request(NO_WORDS_DRAFT, "p02", "parser"),
            rejected(
                "no-words", 'The paragraph "p02" has no word, so it has no syntax annotation.'
            ),
        ),
        ("syntax_parse", "reader-name"): (
            parse_request(SYNTAX_DRAFT, "p01", "The Parser"),
            rejected(
                "bad-request",
                'The field "reader" must be the name of a reader: lower-case letters, digits '
                'and hyphens, with a letter first, such as "b1", and not the word "intent".',
            ),
        ),
        ("syntax_parse", "no-reader"): (
            {
                name: value
                for name, value in parse_request(SYNTAX_DRAFT, "p01", "parser").items()
                if name != "reader"
            },
            rejected("bad-request", 'The request has no field "reader".'),
        ),
    }


# The registered texts of two sources of the draft with quotations and citations. The text
# of the first source has the words of the first quotation of the draft. It does not have
# the words of the block quotation: the source has the word `and` between its two parts.
# The text of the second source has the words of the two quotations that cite it. The third
# source of the draft has no registered text.
CITED_TEXTS: Texts = {
    "smith2020": [
        "We ran the test two times. The result is robust in each run.",
        "The tool reads each draft with care, and it gives no answer of its own.",
    ],
    "lee2019": ["No result is safe: each view is a view of the past."],
}
CITED_SOURCES: Json = {name: source_text(paras) for name, paras in CITED_TEXTS.items()}


def source_text_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the registered source texts and of the rule `STY-Q02`."""
    scholarly = ["scholarly"]
    words = {
        f"{record['para']}.words": record
        for record in layers(CITED_DRAFT.source, CITED_DRAFT.paras, {})[1]
    }
    second: Json = {
        "schema": SCHEMA,
        "doc": REVISED_HANDLE,
        "source": REVISED_SOURCE,
        "blocks": REVISED_RECORD,
        "log": REVISED_LOG,
        "text": SECOND_SOURCE,
        "lexicon": REVISED_LEXICON,
        "sources": CITED_SOURCES,
    }

    def checked(sources: object) -> Json:
        return obligations_request(CITED_DRAFT, STARTING, packs=scholarly, sources=sources)

    return {
        ("style_check", "quotations-and-source-texts"): (
            checked(CITED_SOURCES),
            style_check(CITED_SOURCE, CITED, STARTING, packs=scholarly, texts=CITED_TEXTS),
        ),
        ("style_check", "source-text-of-another-source"): (
            checked({"roe2021": "The result is robust.\n"}),
            style_check(
                CITED_SOURCE,
                CITED,
                STARTING,
                packs=scholarly,
                texts={"roe2021": ["The result is robust."]},
            ),
        ),
        ("style_check", "source-texts-that-are-null"): (
            checked(None),
            style_check(CITED_SOURCE, CITED, STARTING, packs=scholarly),
        ),
        ("style_check", "source-text-with-a-key-that-is-no-citation-key"): (
            checked({"Smith (2020)": "The result is robust.\n"}),
            rejected(
                "bad-request",
                'The field "sources" has the key "Smith (2020)". A key is the citation key of a '
                'source, such as "smith2020".',
            ),
        ),
        ("style_check", "source-text-that-is-no-string"): (
            checked({"smith2020": ["The result is robust."]}),
            rejected("bad-request", 'The field "sources.smith2020" must be a string.'),
        ),
        ("style_check", "source-texts-in-a-list"): (
            checked(["The result is robust."]),
            rejected(
                "bad-request",
                'The field "sources" must be an object: for the citation key of a source, its '
                "text.",
            ),
        ),
        ("source_put", "text-of-a-source"): (
            {"schema": SCHEMA, "key": "smith2020", "text": CITED_SOURCES["smith2020"]},
            source_put("smith2020", CITED_TEXTS["smith2020"]),
        ),
        ("source_put", "key-with-a-colon-and-a-full-stop"): (
            {"schema": SCHEMA, "key": "lee:2019.a", "text": "One.\n"},
            source_put("lee:2019.a", ["One."]),
        ),
        ("source_put", "key-that-is-no-citation-key"): (
            {"schema": SCHEMA, "key": "Smith (2020)", "text": "One.\n"},
            rejected(
                "bad-request",
                'The field "key" must be the citation key of a source, such as "smith2020".',
            ),
        ),
        ("source_put", "no-text"): (
            {"schema": SCHEMA, "key": "smith2020"},
            rejected("bad-request", 'The request has no field "text".'),
        ),
        ("source_put", "text-with-no-word"): (
            {"schema": SCHEMA, "key": "smith2020", "text": "... !\n"},
            rejected(
                "empty-source",
                "The text of the source has no word. Give the text of the source in the field "
                '"text".',
            ),
        ),
        ("doc_open", "citations-and-source-texts"): (
            {"schema": SCHEMA, "lexicon": NO_CLASS, "text": CITED_SOURCE, "sources": CITED_SOURCES},
            doc_open(CITED_SOURCE, None, CITED, NO_CLASS, texts=CITED_TEXTS),
        ),
        ("doc_revise", "second-version-with-source-texts"): (
            second,
            doc_revise(
                FIRST_VERSION,
                SECOND_SOURCE,
                SECOND,
                REVISED_LEXICON,
                REVISED_LOG,
                texts=CITED_TEXTS,
            ),
        ),
        ("doc_status", "quotations-and-source-texts"): (
            obligations_request(
                CITED_DRAFT, STARTING, doc=CITED_HANDLE, records=words, sources=CITED_SOURCES
            ),
            doc_status(CITED_HANDLE, CITED_DRAFT, STARTING, [], texts=CITED_TEXTS),
        ),
        ("report", "quotations-and-source-texts"): (
            obligations_request(
                CITED_DRAFT, STARTING, doc=CITED_HANDLE, format="markdown", sources=CITED_SOURCES
            ),
            report(CITED_HANDLE, CITED_DRAFT, STARTING, [], "markdown", texts=CITED_TEXTS),
        ),
    }


# A draft with definite noun phrases, and its syntax annotation. No earlier word mentions
# the door or the roof, and the word `house` of the first sentence mentions the house of the
# last one. For the reader `b1`, the house brings the door and the roof with it, and the
# roof has a second reading. For the reader `b2`, the door is a thing that the reader knows.
DEFINITE = ["We came to a house. The door was open, and the roof was red. The house was old."]
DEFINITE_DRAFT = Draft(DEFINITE[0] + "\n", DEFINITE, {})
DEFINITE_HANDLE = f"doc-{sha(DEFINITE_DRAFT.source)[:4]}@v001"
DEFINITE_ROWS = conllu(
    [
        row(1, "We", "PRON", 2, "nsubj"),
        row(2, "came", "VERB", 0, "root", lemma="come", feats=PAST),
        row(3, "to", "ADP", 5, "case"),
        row(4, "a", "DET", 5, "det"),
        row(5, "house", "NOUN", 2, "obl", feats="Number=Sing"),
        row(6, ".", "PUNCT", 2, "punct"),
    ],
    [
        row(1, "The", "DET", 2, "det"),
        row(2, "door", "NOUN", 4, "nsubj", feats="Number=Sing"),
        row(3, "was", "AUX", 4, "cop", lemma="be", feats=PAST),
        row(4, "open", "ADJ", 0, "root"),
        row(5, ",", "PUNCT", 10, "punct"),
        row(6, "and", "CCONJ", 10, "cc"),
        row(7, "the", "DET", 8, "det"),
        row(8, "roof", "NOUN", 10, "nsubj"),
        row(9, "was", "AUX", 10, "cop", lemma="be", feats=PAST),
        row(10, "red", "ADJ", 4, "conj"),
        row(11, ".", "PUNCT", 4, "punct"),
    ],
    [
        row(1, "The", "DET", 2, "det"),
        row(2, "house", "NOUN", 4, "nsubj", feats="Number=Sing"),
        row(3, "was", "AUX", 4, "cop", lemma="be", feats=PAST),
        row(4, "old", "ADJ", 0, "root"),
        row(5, ".", "PUNCT", 4, "punct"),
    ],
)
DEFINITE_LAYER: Json = {"s1": {"p01": DEFINITE_ROWS}}
DEFINITE_READING: Json = {
    "reader": B1,
    "units": [unit_at("u1", 0, 6), unit_at("u2", 6, 17), unit_at("u3", 17, 22)],
    "answers": {
        "O:p01:DEF:6": {"type": "bridging", "anchor": place_at(3, 5)},
        "O:p01:DEF:12": {
            "type": "bridging",
            "anchor": place_at(3, 5),
            "alts": [{"type": "unique", "status": "live"}],
        },
    },
}
# The last two sentences of that draft after a paragraph that mentions a door. Only the
# second paragraph has an annotation.
MENTIONED = ["We saw a door.", "The door was open, and the roof was red."]
MENTIONED_DRAFT = Draft("\n\n".join(MENTIONED) + "\n", MENTIONED, {})
MENTIONED_LAYER: Json = {"s1": {"p02": syntax.conllu_file(DEFINITE_ROWS.split("\n\n")[1] + "\n")}}


def definite_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the kind `DEF`: its obligations, and the answers of two readings."""
    other: Json = DEFINITE_READING | {
        "reader": B1 | {"id": "b2"},
        "answers": {
            "O:p01:DEF:6": {"type": "familiar"},
            "O:p01:DEF:12": {"type": "bridging", "anchor": place_at(3, 5)},
        },
    }
    both: Json = {
        "b1": reading_put(DEFINITE_DRAFT, STARTING, DEFINITE_READING, annotations=DEFINITE_LAYER)[
            "reading"
        ],
        "b2": reading_put(DEFINITE_DRAFT, STARTING, other, annotations=DEFINITE_LAYER)["reading"],
    }

    def answered(answer: Json) -> Json:
        return reading_request(
            DEFINITE_DRAFT,
            STARTING,
            {"reader": B1, "answers": {"O:p01:DEF:6": answer}},
            annotations=DEFINITE_LAYER,
        )

    return {
        ("obligations", "definite-noun-phrases"): (
            obligations_request(DEFINITE_DRAFT, STARTING, syntax=DEFINITE_LAYER),
            obligations(DEFINITE_DRAFT, STARTING, annotations=DEFINITE_LAYER),
        ),
        ("obligations", "definite-noun-phrases-only"): (
            obligations_request(DEFINITE_DRAFT, STARTING, syntax=DEFINITE_LAYER, kinds=["DEF"]),
            obligations(DEFINITE_DRAFT, STARTING, annotations=DEFINITE_LAYER, kinds=["DEF"]),
        ),
        ("obligations", "definite-noun-phrases-with-no-annotation"): (
            obligations_request(DEFINITE_DRAFT, STARTING, kinds=["DEF"]),
            obligations(DEFINITE_DRAFT, STARTING, kinds=["DEF"]),
        ),
        ("obligations", "definite-noun-phrase-after-a-mention"): (
            obligations_request(MENTIONED_DRAFT, STARTING, syntax=MENTIONED_LAYER, kinds=["DEF"]),
            obligations(MENTIONED_DRAFT, STARTING, annotations=MENTIONED_LAYER, kinds=["DEF"]),
        ),
        ("reading_put", "definite-noun-phrases"): (
            reading_request(DEFINITE_DRAFT, STARTING, DEFINITE_READING, annotations=DEFINITE_LAYER),
            reading_put(DEFINITE_DRAFT, STARTING, DEFINITE_READING, annotations=DEFINITE_LAYER),
        ),
        ("reading_put", "definite-noun-phrase-with-no-anchor"): (
            answered({"type": "bridging"}),
            rejected("bad-request", 'The value at "answers.O:p01:DEF:6" has no field "anchor".'),
        ),
        ("reading_put", "definite-noun-phrase-of-an-unknown-type"): (
            answered({"type": "known"}),
            rejected(
                "bad-request",
                'The field "answers.O:p01:DEF:6.type" must be "unique", "bridging" or "familiar".',
            ),
        ),
        ("report", "definite-noun-phrases"): (
            obligations_request(
                DEFINITE_DRAFT,
                STARTING,
                doc=DEFINITE_HANDLE,
                format="markdown",
                syntax=DEFINITE_LAYER,
                readings=both,
            ),
            report(
                DEFINITE_HANDLE,
                DEFINITE_DRAFT,
                STARTING,
                [],
                "markdown",
                annotations=DEFINITE_LAYER,
                readings=both,
            ),
        ),
    }


# A draft with comparatives. The first one is no form of the lexicon: only a syntax
# annotation marks it. The second one has its standard after the word `than`. The reader
# `b1` gives a gloss as the standard of the third one, and some words of the text as the
# standard of the fourth one, with a second reading of it. The last two make no comparison.
# The reader `b2` gives the same words for the fourth one, and has no second reading.
COMPARED = [
    (
        "The new tool is faster. It costs more than the old one. We need better data, and "
        "more of it. More or less, it works."
    )
]
COMPARED_DRAFT = Draft(COMPARED[0] + "\n", COMPARED, {})
COMPARED_HANDLE = f"doc-{sha(COMPARED_DRAFT.source)[:4]}@v001"
COMPARED_READING: Json = {
    "reader": B1,
    "units": [
        unit_at("u1", 0, 6),
        unit_at("u2", 6, 14),
        unit_at("u3", 14, 24),
        unit_at("u4", 24, 31),
    ],
    "answers": {
        "O:p01:CMP:16": {"standard": " the data that we have "},
        "O:p01:CMP:20": {
            "standard": place_at(16, 18),
            "alts": [{"standard": "the data that we have", "status": "live"}],
        },
        "O:p01:CMP:24": {"na": "other-sense"},
        "O:p01:CMP:26": {"na": "other-sense"},
    },
}
# The syntax annotation of the first two sentences of that draft, as a draft of its own.
FASTER = ["The new tool is faster. It costs more than the old one."]
FASTER_DRAFT = Draft(FASTER[0] + "\n", FASTER, {})
COMPARATIVE = "Degree=Cmp"
FASTER_ROWS = conllu(
    [
        row(1, "The", "DET", 3, "det"),
        row(2, "new", "ADJ", 3, "amod"),
        row(3, "tool", "NOUN", 5, "nsubj"),
        row(4, "is", "AUX", 5, "cop", lemma="be", feats=FINITE),
        row(5, "faster", "ADJ", 0, "root", lemma="fast", feats=COMPARATIVE),
        row(6, ".", "PUNCT", 5, "punct"),
    ],
    [
        row(1, "It", "PRON", 2, "nsubj"),
        row(2, "costs", "VERB", 0, "root", lemma="cost", feats=FINITE),
        row(3, "more", "ADJ", 2, "obj", lemma="much", feats=COMPARATIVE),
        row(4, "than", "ADP", 7, "case"),
        row(5, "the", "DET", 7, "det"),
        row(6, "old", "ADJ", 7, "amod"),
        row(7, "one", "NOUN", 3, "obl"),
        row(8, ".", "PUNCT", 2, "punct"),
    ],
)


def comparison_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the kind `CMP`: its obligations, and the answers of two readings."""
    other: Json = COMPARED_READING | {
        "reader": B1 | {"id": "b2"},
        "answers": {"O:p01:CMP:20": {"standard": place_at(16, 18)}},
    }
    both: Json = {
        "b1": reading_put(COMPARED_DRAFT, STARTING, COMPARED_READING)["reading"],
        "b2": reading_put(COMPARED_DRAFT, STARTING, other)["reading"],
    }
    annotated: Json = {"s1": {"p01": FASTER_ROWS}}

    def answered(answer: Json) -> Json:
        return reading_request(
            COMPARED_DRAFT, STARTING, {"reader": B1, "answers": {"O:p01:CMP:16": answer}}
        )

    return {
        ("obligations", "comparatives"): (
            obligations_request(COMPARED_DRAFT, STARTING),
            obligations(COMPARED_DRAFT, STARTING),
        ),
        ("obligations", "comparatives-only"): (
            obligations_request(COMPARED_DRAFT, STARTING, kinds=["CMP"]),
            obligations(COMPARED_DRAFT, STARTING, kinds=["CMP"]),
        ),
        ("obligations", "comparative-of-an-annotation"): (
            obligations_request(FASTER_DRAFT, STARTING, syntax=annotated),
            obligations(FASTER_DRAFT, STARTING, annotations=annotated),
        ),
        ("reading_put", "comparatives"): (
            reading_request(COMPARED_DRAFT, STARTING, COMPARED_READING),
            reading_put(COMPARED_DRAFT, STARTING, COMPARED_READING),
        ),
        ("reading_put", "comparative-with-no-standard"): (
            answered({}),
            rejected("bad-request", 'The value at "answers.O:p01:CMP:16" has no field "standard".'),
        ),
        ("reading_put", "comparative-with-a-standard-of-spaces"): (
            answered({"standard": "  "}),
            rejected(
                "bad-request",
                'The field "answers.O:p01:CMP:16.standard" must say in some words what the '
                "comparison is with, or it must be the place of the words that say it.",
            ),
        ),
        ("diff", "comparatives"): (
            diff_request(COMPARED_DRAFT, STARTING, both, "b1", "b2", kinds=["CMP"]),
            diff(COMPARED_DRAFT, STARTING, both, ("b1", "b2"), kinds=["CMP"]),
        ),
        ("report", "comparatives"): (
            obligations_request(
                COMPARED_DRAFT, STARTING, doc=COMPARED_HANDLE, format="markdown", readings=both
            ),
            report(COMPARED_HANDLE, COMPARED_DRAFT, STARTING, [], "markdown", readings=both),
        ),
    }


# A draft with the forms that introduce an example. The reader `b1` finds the general claim
# of the first example, and no general claim for the second one, with a second reading of
# it. The third form introduces no example. The reader `b2` finds no general claim for the
# second example, and has no second reading.
EXAMPLES = [
    (
        "Some birds do not fly. Penguins, for example, swim. Birds such as kiwis walk. Consider "
        "the offer that we made."
    )
]
EXAMPLES_DRAFT = Draft(EXAMPLES[0] + "\n", EXAMPLES, {})
EXAMPLES_HANDLE = f"doc-{sha(EXAMPLES_DRAFT.source)[:4]}@v001"
EXAMPLES_READING: Json = {
    "reader": B1,
    "units": [
        unit_at("u1", 0, 6),
        unit_at("u2", 6, 13),
        unit_at("u3", 13, 19),
        unit_at("u4", 19, 26),
    ],
    "answers": {
        "O:p01:EX:8": {"general": "u1"},
        "O:p01:EX:14": {"general": None, "alts": [{"general": "u1", "status": "live"}]},
        "O:p01:EX:19": {"na": "other-sense"},
    },
}


def example_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the kind `EX`: its obligations, and the answers of two readings."""
    unknown: Json = EXAMPLES_READING | {"answers": {"O:p01:EX:8": {"general": "u9"}}}
    other: Json = EXAMPLES_READING | {
        "reader": B1 | {"id": "b2"},
        "answers": {"O:p01:EX:8": {"general": "u1"}, "O:p01:EX:14": {"general": None}},
    }
    both: Json = {
        "b1": reading_put(EXAMPLES_DRAFT, STARTING, EXAMPLES_READING)["reading"],
        "b2": reading_put(EXAMPLES_DRAFT, STARTING, other)["reading"],
    }

    def answered(answer: Json) -> Json:
        return reading_request(
            EXAMPLES_DRAFT, STARTING, {"reader": B1, "answers": {"O:p01:EX:8": answer}}
        )

    return {
        ("obligations", "examples"): (
            obligations_request(EXAMPLES_DRAFT, STARTING),
            obligations(EXAMPLES_DRAFT, STARTING),
        ),
        ("obligations", "examples-only"): (
            obligations_request(EXAMPLES_DRAFT, STARTING, kinds=["EX"]),
            obligations(EXAMPLES_DRAFT, STARTING, kinds=["EX"]),
        ),
        ("reading_put", "examples"): (
            reading_request(EXAMPLES_DRAFT, STARTING, EXAMPLES_READING),
            reading_put(EXAMPLES_DRAFT, STARTING, EXAMPLES_READING),
        ),
        ("reading_put", "example-of-the-claim-of-no-unit"): (
            reading_request(EXAMPLES_DRAFT, STARTING, unknown),
            reading_put(EXAMPLES_DRAFT, STARTING, unknown),
        ),
        ("reading_put", "example-with-no-general-claim"): (
            answered({}),
            rejected("bad-request", 'The value at "answers.O:p01:EX:8" has no field "general".'),
        ),
        ("reading_put", "example-with-the-answer-of-a-denial"): (
            answered({"general": "u1", "claim": "u1"}),
            rejected(
                "bad-request",
                'The value at "answers.O:p01:EX:8" has the unknown field "claim". Its fields '
                'are: "general", "alts".',
            ),
        ),
        ("diff", "examples"): (
            diff_request(EXAMPLES_DRAFT, STARTING, both, "b1", "b2", kinds=["EX"]),
            diff(EXAMPLES_DRAFT, STARTING, both, ("b1", "b2"), kinds=["EX"]),
        ),
        ("report", "examples"): (
            obligations_request(
                EXAMPLES_DRAFT, STARTING, doc=EXAMPLES_HANDLE, format="markdown", readings=both
            ),
            report(EXAMPLES_HANDLE, EXAMPLES_DRAFT, STARTING, [], "markdown", readings=both),
        ),
    }


# A draft for the rules of the sentences of a paragraph. The last sentence of the first
# paragraph says its first sentence again. In the second paragraph, a connective puts two
# sentences about two things in contrast, and the last sentence is about a third thing.
LINKS = [
    "The dam stores water. The water turns a wheel. The wheel grinds corn. The dam stores water.",
    "Kant liked walks. However, the weather was bad. Bees make honey.",
]
LINKS_DRAFT = Draft("\n\n".join(LINKS) + "\n", LINKS, {})
LINKS_READING: Json = {
    "reader": B1,
    "chains": [
        {
            "id": "e1",
            "label": "the dam",
            "kind": "object",
            "mentions": [{"para": "p01", "span": [0, 2]}, {"para": "p01", "span": [16, 18]}],
        },
        {
            "id": "e2",
            "label": "the water",
            "kind": "object",
            "mentions": [
                {"para": "p01", "span": [3, 4]},
                {"para": "p01", "span": [5, 7]},
                {"para": "p01", "span": [19, 20]},
            ],
        },
        {
            "id": "e3",
            "label": "the wheel",
            "kind": "object",
            "mentions": [{"para": "p01", "span": [8, 10]}, {"para": "p01", "span": [11, 13]}],
        },
    ],
    "units": [
        unit_at("u1", 0, 5, props=["P1"]),
        unit_at("u2", 5, 11, props=["P2"]),
        unit_at("u3", 11, 16, props=["P3"]),
        unit_at("u4", 16, 21, props=["P1"]),
        unit_at("u5", 0, 4, "p02", props=["P4"]),
        unit_at("u6", 4, 11, "p02", props=["P5"]),
        unit_at("u7", 11, 15, "p02", props=["P6"]),
    ],
    "answers": {"O:p02:CONN:4": {"type": "contrast", "from": ["u5"], "to": "u6"}},
    "map": {
        "props": {
            "P1": {"gloss": "The dam stores water."},
            "P2": {"gloss": "The water turns a wheel."},
            "P3": {"gloss": "The wheel grinds corn."},
            "P4": {"gloss": "Kant liked walks."},
            "P5": {"gloss": "The weather was bad."},
            "P6": {"gloss": "Bees make honey."},
        }
    },
}


def link_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the rules that read what joins the sentences of a paragraph.

    The reader `b1` answers each obligation of the draft. The reader `b2`
    gives no answer to the connective, so the rules do not read its sentence
    for this reader, and the last sentence of the first paragraph has a new
    proposition for this reader.
    """
    second: Json = LINKS_READING | {
        "reader": B1 | {"id": "b2"},
        "units": [
            unit | {"props": ["P7"]} if unit["id"] == "u4" else unit
            for unit in LINKS_READING["units"]
        ],
        "answers": {},
        "map": {"props": LINKS_READING["map"]["props"] | {"P7": {"gloss": "The dam is full."}}},
    }
    first = reading_put(LINKS_DRAFT, STARTING, LINKS_READING)["reading"]
    both: Json = {"b1": first, "b2": reading_put(LINKS_DRAFT, STARTING, second)["reading"]}
    return {
        ("reading_put", "links"): (
            reading_request(LINKS_DRAFT, STARTING, LINKS_READING),
            reading_put(LINKS_DRAFT, STARTING, LINKS_READING),
        ),
        ("style_check", "links-for-a-reader"): (
            obligations_request(LINKS_DRAFT, STARTING, readings={"b1": first}),
            style_check(LINKS_DRAFT.source, LINKS, STARTING, readings={"b1": first}),
        ),
        ("style_check", "links-for-two-readers"): (
            obligations_request(LINKS_DRAFT, STARTING, readings=both),
            style_check(LINKS_DRAFT.source, LINKS, STARTING, readings=both),
        ),
    }


# A draft for the rules that read the units of a reading. The second paragraph says one
# point four times, and the third paragraph says it one more time after it grants a point.
# The fourth paragraph has three analogies in a row, and the fifth one has signposts.
BODY = [
    "This note is about trains.",
    (
        "Trains are safe. Few people die on a train. A train is a safe way to go. The numbers "
        "show that trains are safe. No way to go is as safe as a train."
    ),
    "Granted, trains are slow. But trains are safe. Fuel is dear, so cars cost more.",
    "A firm is like a ship. A firm is like a garden. A firm is like a body. So a firm needs care.",
    (
        "This section has three parts. I will first state the claim. As said above, the numbers "
        "are clear. The next part gives the numbers."
    ),
    "So trains are safe.",
]
BODY_DRAFT = Draft("\n\n".join(BODY) + "\n", BODY, {})
BODY_UNITS: list[Json] = [
    unit_at("u01", 0, 6, props=["P3"]),
    unit_at("u02", 0, 4, "p02", props=["P1"]),
    unit_at("u03", 4, 11, "p02", props=["P2"]),
    unit_at("u04", 11, 20, "p02", props=["P1"]),
    unit_at("u05", 20, 28, "p02", props=["P1"]),
    unit_at("u06", 28, 39, "p02", props=["P1"]),
    unit_at("u07", 0, 6, "p03", props=["P4"]) | {"force": "concede"},
    unit_at("u08", 6, 11, "p03", props=["P1"]),
    unit_at("u09", 11, 14, "p03", props=["P5"]),
    unit_at("u10", 15, 20, "p03", props=["P6"]),
    unit_at("u11", 0, 7, "p04", props=["A1"]) | {"force": "exemplify"},
    unit_at("u12", 7, 14, "p04", props=["A2"]) | {"force": "exemplify"},
    unit_at("u13", 14, 21, "p04", props=["A3"]) | {"force": "exemplify"},
    unit_at("u14", 21, 27, "p04", props=["P7"]),
    unit_at("u15", 0, 6, "p05") | {"force": "meta"},
    unit_at("u16", 6, 13, "p05") | {"force": "promise"},
    unit_at("u17", 13, 22, "p05") | {"force": "recall"},
    unit_at("u18", 22, 29, "p05") | {"force": "meta"},
    unit_at("u19", 0, 5, "p06", props=["P1"]),
]
BODY_GLOSSES = {
    "P1": "Trains are safe.",
    "P2": "Few people die on a train.",
    "P3": "This note is about trains.",
    "P4": "Trains are slow.",
    "P5": "Fuel is dear.",
    "P6": "Cars cost more.",
    "P7": "A firm needs care.",
    "A1": "A firm is like a ship.",
    "A2": "A firm is like a garden.",
    "A3": "A firm is like a body.",
}


def body_step(name: str, prems: Sequence[str], concl: str, **more: object) -> Json:
    """Return a step of the map of the draft of the units, with the fields `more`."""
    step: Json = {"id": name, "prems": list(prems), "concl": concl, "mode": "defeasible"}
    return step | {"marker": None, "ctx": "root"} | more


BODY_READING: Json = {
    "reader": B1,
    "units": BODY_UNITS,
    "map": {
        "props": {name: {"gloss": gloss} for name, gloss in BODY_GLOSSES.items()},
        "steps": [
            body_step("s1", ["P5"], "P6"),
            body_step("s2", ["A1", "A2"], "P7", scheme="analogy"),
            body_step("s3", ["A3"], "P7", scheme="analogy"),
        ],
    },
}


def unit_rule_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the rules that read the units of a reading.

    For the reader `b2`, the text grants nothing and has no unit about the
    text, and one of the three examples is no analogy. So this reader has the
    hits of the point that the text says again, and no other hit.
    """
    plain = {"concede": "assert", "meta": "assert"}
    second: Json = BODY_READING | {
        "reader": B1 | {"id": "b2"},
        "units": [unit | {"force": plain.get(unit["force"], unit["force"])} for unit in BODY_UNITS],
        "map": BODY_READING["map"]
        | {
            "steps": [
                body_step("s1", ["P5"], "P6"),
                body_step("s2", ["A1", "A2"], "P7", scheme="analogy"),
                body_step("s3", ["A3"], "P7", scheme="example"),
            ]
        },
    }
    first = reading_put(BODY_DRAFT, STARTING, BODY_READING)["reading"]
    both: Json = {"b1": first, "b2": reading_put(BODY_DRAFT, STARTING, second)["reading"]}
    return {
        ("reading_put", "units-of-a-body"): (
            reading_request(BODY_DRAFT, STARTING, BODY_READING),
            reading_put(BODY_DRAFT, STARTING, BODY_READING),
        ),
        ("style_check", "units-for-a-reader"): (
            obligations_request(BODY_DRAFT, STARTING, readings={"b1": first}),
            style_check(BODY_DRAFT.source, BODY, STARTING, readings={"b1": first}),
        ),
        ("style_check", "units-for-two-readers"): (
            obligations_request(BODY_DRAFT, STARTING, readings=both),
            style_check(BODY_DRAFT.source, BODY, STARTING, readings=both),
        ),
    }


# A draft with three vague likelihood words and a certainty word. The first sentence gives
# the view of another holder, the second one is an assertion, and the third one is a question.
HEDGES = ["Smith says that the plan might fail. The plan may definitely fail. Could the plan fail?"]
HEDGES_DRAFT = Draft(HEDGES[0] + "\n", HEDGES, {})


def estimate_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the rules of the estimative words in the view of a reader.

    The reader `b1` takes the first sentence as a view that the text reports,
    and the reader `b2` takes it as an assertion of the author. The two
    readers take the last sentence as a question. So the word of the first
    sentence is a finding for one reader, and the word of the question is a
    finding for no reader.
    """
    classes = {"likelihood-vague": ["could", "may", "might"], "certainty": ["definitely"]}
    lexicon: Json = STARTING | {"base": lexicon_of(**classes)["base"]}
    reported: Json = {
        "reader": B1,
        "units": [
            unit_at("u1", 0, 8) | {"force": "report", "holder": "smith", "endorse": "neutral"},
            unit_at("u2", 8, 14),
            unit_at("u3", 14, 19) | {"force": "question"},
        ],
    }
    own: Json = {
        "reader": B1 | {"id": "b2"},
        "units": [
            unit_at("u1", 0, 8),
            unit_at("u2", 8, 14),
            unit_at("u3", 14, 19) | {"force": "question"},
        ],
    }
    first = reading_put(HEDGES_DRAFT, lexicon, reported)["reading"]
    both: Json = {"b1": first, "b2": reading_put(HEDGES_DRAFT, lexicon, own)["reading"]}
    return {
        ("style_check", "estimates-with-no-reading"): (
            obligations_request(HEDGES_DRAFT, lexicon),
            style_check(HEDGES_DRAFT.source, HEDGES, lexicon),
        ),
        ("style_check", "estimates-for-a-reader"): (
            obligations_request(HEDGES_DRAFT, lexicon, readings={"b1": first}),
            style_check(HEDGES_DRAFT.source, HEDGES, lexicon, readings={"b1": first}),
        ),
        ("style_check", "estimates-for-two-readers"): (
            obligations_request(HEDGES_DRAFT, lexicon, readings=both),
            style_check(HEDGES_DRAFT.source, HEDGES, lexicon, readings=both),
        ),
    }


ID_RULE = (
    'an id: a letter, and then letters, digits, hyphens and underscores, such as "u1". The '
    'words "root" and "outside" are no ids'
)
"""What an id of a reading must be, as a rejection says it."""


def one_of(names: Sequence[str]) -> str:
    """Return the names of a closed list as a rejection gives them: `"a", "b" or "c"`."""
    quoted = [f'"{name}"' for name in names]
    return quoted[0] if len(quoted) == 1 else f"{', '.join(quoted[:-1])} or {quoted[-1]}"


def form_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the forms of a reading: the section `forms` of `reading_put`."""
    mapped: Json = WORKED_READING | {"units": WORKED_MAP_UNITS, "map": WORKED_MAP}
    whole = reading_put(WORKED_DRAFT, STARTING, mapped | {"forms": WORKED_FORMS})
    stored: Json = whole["reading"]
    more: Json = {
        "reader": B1,
        "forms": {
            "sig": {
                "preds": {"Causes": {"arity": 2, "say": "{0} is a cause of {1}"}},
                "consts": {"god": {"say": " God "}},
            },
            "props": {
                "C2": {"form": None, "reason": " The sentence is about what was first. "},
                "P2": {
                    "form": "all c. Causes(c, god) -> Before(c, god)",
                    "liberties": [{"other": " the word else is not in the form "}],
                    "lex": [
                        {"sym": "Causes", "implicit": True},
                        {"sym": "god", "implicit": True},
                        {"sym": "Before", "para": "p01", "span": [22, 24]},
                    ],
                },
            },
        },
    }
    removal: Json = {"reader": B1, "remove": ["C1", "P1"], "map": {"props": WORKED_MAP["props"]}}
    later: Json = {"reader": B1, "forms": WORKED_FORMS}
    # The second unit expresses no proposition now, and the two steps go: the proposition
    # `C1` can go, and its form goes with it.
    without_one: Json = {
        "reader": B1,
        "remove": ["s1", "s2", "C1"],
        "units": [WORKED_UNITS[1]],
    }

    def sent(forms: Json) -> Json:
        return reading_request(WORKED_DRAFT, STARTING, {"reader": B1, "forms": forms})

    def refused(forms: Json, message: str) -> tuple[Json, Json]:
        return (sent(forms), rejected("bad-request", message))

    def with_form(**fields: object) -> Json:
        return {"props": {"P1": {"form": "true"} | fields}}

    stale_record: Json = stored | {"paras": stored["paras"] | {"p01": "0" * 64}}
    return {
        ("reading_put", "forms"): (
            reading_request(WORKED_DRAFT, STARTING, mapped | {"forms": WORKED_FORMS}),
            whole,
        ),
        ("reading_put", "forms-in-a-later-call"): (
            reading_request(
                WORKED_DRAFT,
                STARTING,
                later,
                stored=reading_put(WORKED_DRAFT, STARTING, mapped)["reading"],
            ),
            reading_put(
                WORKED_DRAFT,
                STARTING,
                later,
                stored=reading_put(WORKED_DRAFT, STARTING, mapped)["reading"],
            ),
        ),
        ("reading_put", "more-forms"): (
            reading_request(WORKED_DRAFT, STARTING, more, stored=stored),
            reading_put(WORKED_DRAFT, STARTING, more, stored=stored),
        ),
        ("reading_put", "forms-the-same-again"): (
            reading_request(WORKED_DRAFT, STARTING, later, stored=stored),
            reading_put(WORKED_DRAFT, STARTING, later, stored=stored),
        ),
        ("reading_put", "remove-a-proposition-with-a-form"): (
            reading_request(WORKED_DRAFT, STARTING, without_one, stored=stored),
            reading_put(WORKED_DRAFT, STARTING, without_one, stored=stored),
        ),
        ("reading_put", "remove-and-send-a-proposition-with-a-form"): (
            reading_request(WORKED_DRAFT, STARTING, removal, stored=stored),
            reading_put(WORKED_DRAFT, STARTING, removal, stored=stored),
        ),
        ("reading_put", "forms-of-a-stale-paragraph"): (
            reading_request(WORKED_DRAFT, STARTING, {"reader": B1}, stored=stale_record),
            reading_put(WORKED_DRAFT, STARTING, {"reader": B1}, stored=stale_record),
        ),
        ("reading_put", "forms-with-absent-sections"): (
            sent({"sig": None, "props": None}),
            reading_put(WORKED_DRAFT, STARTING, {"reader": B1, "forms": {}}),
        ),
        ("reading_put", "symbol-that-is-a-word-of-the-language"): refused(
            {"sig": {"preds": {"all": {"arity": 1, "say": "{0} is all"}}}},
            'The field "forms.sig.preds" has the name "all", which is not a letter of ASCII, and '
            'then letters of ASCII, digits and the character "_", and no word of the language '
            "of the forms.",
        ),
        ("reading_put", "symbol-that-is-no-name"): refused(
            {"sig": {"consts": {"the-first": {"say": "the first thing"}}}},
            'The field "forms.sig.consts" has the name "the-first", which is not a letter of '
            'ASCII, and then letters of ASCII, digits and the character "_", and no word of the '
            "language of the forms.",
        ),
        ("reading_put", "predicate-with-no-template"): refused(
            {"sig": {"preds": {"Event": {"arity": 1, "say": "  "}}}},
            'The field "forms.sig.preds.Event.say" must say the symbol in some words.',
        ),
        ("reading_put", "predicate-with-no-arity"): refused(
            {"sig": {"preds": {"Event": {"say": "{0} is an event"}}}},
            'The value at "forms.sig.preds.Event" has no field "arity".',
        ),
        ("reading_put", "form-of-no-id"): refused(
            {"props": {"root": {"form": "true"}}},
            'The field "forms.props" has the name "root", which is not ' + ID_RULE + ".",
        ),
        ("reading_put", "no-form-and-no-reason"): refused(
            {"props": {"P1": {"form": None}}},
            'The value at "forms.props.P1" has no field "reason".',
        ),
        ("reading_put", "no-form-with-a-lexical-map"): refused(
            {"props": {"P1": {"form": None, "reason": "an attitude", "lex": []}}},
            'The value at "forms.props.P1" has the unknown field "lex". Its fields are: "form", '
            '"reason".',
        ),
        ("reading_put", "form-with-a-reason"): refused(
            with_form(reason="no reason"),
            'The field "forms.props.P1.reason" is for a proposition with no form: a proposition '
            "with a form has no such field.",
        ),
        ("reading_put", "form-of-spaces"): refused(
            {"props": {"P1": {"form": "  "}}},
            'The field "forms.props.P1.form" must be the text of a form.',
        ),
        ("reading_put", "alternative-form-with-no-status"): refused(
            with_form(alts=[{"form": "false"}]),
            'The value at "forms.props.P1.alts[0]" has no field "status".',
        ),
        ("reading_put", "liberty-that-is-not-in-the-list"): refused(
            with_form(liberties=["tense-dropped", "other"]),
            'The field "forms.props.P1.liberties[1]" must be '
            + one_of(LIBERTIES)
            + ', or an object with the field "other" and a note.',
        ),
        ("reading_put", "liberty-with-no-note"): refused(
            with_form(liberties=[{"other": " "}]),
            'The field "forms.props.P1.liberties[0].other" must say in some words which liberty '
            "the form takes.",
        ),
        ("reading_put", "entry-that-is-not-implicit"): refused(
            with_form(lex=[{"sym": "Event", "implicit": False}]),
            'The field "forms.props.P1.lex[0].implicit" must be true: a symbol with words in '
            'the text has the fields "para" and "span".',
        ),
        ("reading_put", "implicit-entry-with-words"): refused(
            with_form(lex=[{"sym": "Event", "implicit": True, "para": "p01", "span": [1, 2]}]),
            'The value at "forms.props.P1.lex[0]" is implicit, so it has no words: it must not '
            'have the fields "para" and "span".',
        ),
        ("reading_put", "entry-with-no-words"): refused(
            with_form(lex=[{"sym": "Event"}]),
            'The value at "forms.props.P1.lex[0]" has no field "para".',
        ),
        ("reading_put", "entry-of-no-symbol"): refused(
            with_form(lex=[{"sym": "an event", "implicit": True}]),
            'The field "forms.props.P1.lex[0].sym" must be a letter of ASCII, and then letters '
            'of ASCII, digits and the character "_", and no word of the language of the forms.',
        ),
    }


SHARED_CAUSE = "ex c. all e. (ex d. Causes(d, e)) -> Causes(c, e)"
"""A bridge premise for the first step of the worked example: one thing causes each thing
that some thing causes. With it, the step is valid."""

# Texts that are no forms of the language, each with a fault of its own: a character that is
# no part of a form, a token that the grammar does not permit at its place, the end of the
# text before the end of a form, and a name that the signature does not have.
NO_FORMS = (
    "all e. Event(e) & #",
    "1 = 1",
    "_x",
    "all e. e < e",
    "all e. Event(e) - Event(e)",
    "all e. e ! e",
    "Event(e) \u2227 x",
    'Event("e")',
    "all \u00e9. Event(\u00e9)",
    "all e. Event(e) &",
    "all e. Event(e) & )",
    "all . Rain",
    "all e Event(e)",
    "all e,",
    "all e",
    "all e, e. Event(e)",
    "Rain & ex x, y, x. Rain",
    "box[ Rain",
    "box[] Rain",
    "dia[k Rain",
    "Rain & box[j] Rain",
    "(all e. Event(e)",
    "(Rain))",
    "Rain <-> Rain <-> Rain",
    "all e. Event()",
    "all e. Event(e e)",
    "all e. Event(e,)",
    "all e. Event(e",
    "all e. e =",
    "all e. e = (e)",
    "all e. e = x",
    "all e. x != e",
    "all e. Evnt(e)",
    "all e. Event(e, e)",
    "all e. Causes(e)",
    "Event",
    "all e. e",
    "all all. Rain",
    "true(god)",
    "all e. Event(true)",
    "~",
    "Rain -> dia",
    "Rain(god)",
    "all e. Causes(e, x) & Evnt(e)",
    "Rain | | Rain",
    "all e. Event(e) -> -> Rain",
    "god",
    "all e. e(god)",
    "Event(Rain)",
)
# Texts that are forms of the language: the checks have no finding for them.
SOME_FORMS = (
    "all e.\n\tEvent(e)",
    "box[k] dia Rain",
    "all e. ex e. Event(e)",
    "all x, y. x = y | x != y",
    "true & ~false",
    "Rain <-> (Rain -> Rain)",
    "all e. e = god",
    "Rain->Rain|Rain&~Rain",
    "all x. all y. Causes(x, y) -> ex z. Before(z, x) & Before(z, y) <-> Event(x)",
)


def form_fault_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the checks `READ-WF-*` for the forms of a reading.

    A reader gives forms for the stored reading of the worked example. The
    reading is rejected: a text is no form of the language, the signature has
    a fault, a form is the form of no proposition, or the lexical map of a
    form has a fault.
    """
    mapped: Json = WORKED_READING | {"units": WORKED_MAP_UNITS, "map": WORKED_MAP}
    with_map: Json = reading_put(WORKED_DRAFT, STARTING, mapped)["reading"]
    with_forms: Json = reading_put(WORKED_DRAFT, STARTING, mapped | {"forms": WORKED_FORMS})[
        "reading"
    ]

    def put(sections: Json, stored: Json = with_map) -> tuple[Json, Json]:
        return (
            reading_request(WORKED_DRAFT, STARTING, {"reader": B1} | sections, stored=stored),
            reading_put(WORKED_DRAFT, STARTING, {"reader": B1} | sections, stored=stored),
        )

    more_symbols: Json = {
        "preds": WORKED_SIGNATURE["preds"] | {"Rain": {"arity": 0, "say": "it rains"}},
        "consts": {"god": {"say": "God"}},
        "modals": {"k": MODALS["know"]},
    }
    words: list[Json] = WORKED_FORMS["props"]["P1"]["lex"]
    implicit: list[Json] = [{"sym": name, "implicit": True} for name in ("Before", "Rain", "god")]

    def with_texts(texts: Sequence[str]) -> Json:
        return {
            "sig": more_symbols,
            "props": {
                "P1": {
                    "form": WORKED_FORMS["props"]["P1"]["form"],
                    "alts": [{"form": text, "status": "remote"} for text in texts],
                    "lex": [*words, *implicit],
                },
                "C2": {"form": "ex x. all y. y != x -> Before(x y)", "lex": implicit[:1]},
            },
        }

    # A response lists `FINDING_LIMIT` findings at most, so two cases have the texts.
    half = len(NO_FORMS) // 2
    assert half + 1 < FINDING_LIMIT
    wrong_words: Json = {
        "sig": more_symbols,
        "props": {
            "P1": {
                "form": "all e. Event(e) -> ex c. Causes(c, e)",
                "alts": [{"form": "all e. Before(e, god)", "status": "remote"}],
                "lex": [
                    {"sym": "Event", "para": "p01", "span": [12, 14]},
                    {"sym": "Cause", "para": "p01", "span": [4, 5]},
                    {"sym": "Event", "para": "p01", "span": [30, 40]},
                    {"sym": "Event", "para": "p09", "span": [0, 1]},
                    {"sym": "Event", "para": "p01", "span": [3, 3]},
                    {"sym": "Event", "para": "p01", "span": [5, 6]},
                    {"sym": "Event", "para": "p01", "span": [12, 14]},
                    {"sym": "god", "implicit": True},
                ],
            },
        },
    }
    wrong_signature: Json = {
        "sig": {
            "preds": {
                "Event": {"arity": 1, "say": "an event"},
                "Causes": {"arity": 2, "say": "{0} caused {0}"},
                "Before": {"arity": 2, "say": "{0} existed before {1}, as {2} did"},
                "Rain": {"arity": 0, "say": "it rains on {0}"},
                "Gives": {"arity": 3, "say": "{2} gets {1} from {0}"},
                "Old": {"arity": 1, "say": "{00} is old"},
                "god": {"arity": 0, "say": "there is a god"},
            },
            "consts": {"god": {"say": "God"}, "Event": {"say": "the event"}},
        }
    }
    other_arity: Json = {"sig": {"preds": {"Event": {"arity": 2, "say": "{0} is an event of {1}"}}}}
    # Bridge premises for the two steps of the worked example, and the same reading in store.
    bridges: Json = {"s1": [f" {SHARED_CAUSE} ", "ex e. Event(e)"], "s2": ["true"]}
    bridged: Json = reading_put(
        WORKED_DRAFT, STARTING, {"reader": B1, "forms": {"bridges": bridges}}, stored=with_forms
    )["reading"]
    stale_record: Json = bridged | {"paras": bridged["paras"] | {"p01": "0" * 64}}

    def refused(forms: Json, message: str) -> tuple[Json, Json]:
        request = reading_request(
            WORKED_DRAFT, STARTING, {"reader": B1, "forms": forms}, stored=with_forms
        )
        return request, rejected("bad-request", message)

    return {
        ("reading_put", "bridge-premises"): put({"forms": {"bridges": bridges}}, with_forms),
        ("reading_put", "bridge-premises-the-same-again"): put(
            {"forms": {"bridges": bridges}}, bridged
        ),
        ("reading_put", "bridge-premises-of-a-step-again"): put(
            {"forms": {"bridges": {"s1": ["false"]}}}, bridged
        ),
        ("reading_put", "bridge-premises-of-a-step-that-are-null"): refused(
            {"bridges": {"s1": None}}, 'The field "forms.bridges.s1" must be a list.'
        ),
        ("reading_put", "bridge-premises-of-a-step-no-more"): put(
            {"forms": {"bridges": {"s1": []}}}, bridged
        ),
        ("reading_put", "remove-a-step-with-bridge-premises"): put({"remove": ["s2"]}, bridged),
        ("reading_put", "bridge-premises-of-a-stale-paragraph"): put({}, stale_record),
        ("reading_put", "bridge-premises-of-no-step"): put(
            {"forms": {"bridges": {"s9": ["true"], "s1": ["true"]}}}, with_forms
        ),
        ("reading_put", "bridge-premises-that-are-no-forms"): put(
            {"forms": {"bridges": {"s1": ["true", "all e. Evnt(e)", "Event("], "s9": ["Event"]}}},
            with_forms,
        ),
        ("reading_put", "bridge-premises-that-are-no-object"): refused(
            {"bridges": ["true"]}, 'The field "forms.bridges" must be an object.'
        ),
        ("reading_put", "bridge-premises-that-are-no-list"): refused(
            {"bridges": {"s1": "true"}}, 'The field "forms.bridges.s1" must be a list.'
        ),
        ("reading_put", "bridge-premise-of-spaces"): refused(
            {"bridges": {"s1": ["true", "  "]}},
            'The field "forms.bridges.s1[1]" must be the text of a form.',
        ),
        ("reading_put", "bridge-premises-of-no-id"): refused(
            {"bridges": {"the first step": ["true"]}},
            'The field "forms.bridges" has the name "the first step", which is not '
            + ID_RULE
            + ".",
        ),
        ("reading_put", "forms-that-are-no-forms"): put({"forms": with_texts(NO_FORMS[:half])}),
        ("reading_put", "more-forms-that-are-no-forms"): put(
            {"forms": with_texts([*SOME_FORMS[:5], *NO_FORMS[half:], *SOME_FORMS[5:]])}
        ),
        ("reading_put", "lexical-map-with-faults"): put({"forms": wrong_words}),
        ("reading_put", "signature-with-faults"): put({"forms": wrong_signature}),
        ("reading_put", "form-of-no-proposition"): put(
            {"forms": {"props": {"P9": {"form": "true"}, "P1": {"form": "true"}}}}
        ),
        ("reading_put", "forms-with-no-map"): (
            reading_request(WORKED_DRAFT, STARTING, {"reader": B1, "forms": WORKED_FORMS}),
            reading_put(WORKED_DRAFT, STARTING, {"reader": B1, "forms": WORKED_FORMS}),
        ),
        ("reading_put", "signature-that-changes-the-stored-forms"): put(
            {"forms": other_arity}, with_forms
        ),
        ("reading_put", "unit-with-no-words-of-a-stored-form"): put(
            {"units": [WORKED_MAP_UNITS[0] | {"span": [0, 2]}]}, with_forms
        ),
    }


LIBERTIES = (
    "tense-dropped",
    "domain-restricted",
    "generic-as-universal",
    "conditional-as-material",
    "donkey-as-universal",
    "definite-as-unique-existential",
    "definite-as-constant",
    "plural-as-distributive",
    "event-reified",
    "attitude-as-atom",
    "vague-as-sharp",
    "or-as-inclusive",
    "or-as-exclusive",
    "modal-dropped",
)
"""The liberties with no note, in the order of the specification."""


def denial_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the rule `STY-S01`, which reads the answers to the kind `NEGC`.

    The reader `b1` finds a unit that puts the first denied claim forward, and
    no unit for the second one. The reader `b2` finds no unit for the two of
    them. The reader `b3` answers no obligation of the kind.
    """
    first = reading_put(DENIALS_DRAFT, STARTING, DENIALS_READING)["reading"]
    nobody: Json = {"O:p01:NEGC:11": {"claim": None}, "O:p01:NEGC:21": {"claim": None}}
    second = reading_put(
        DENIALS_DRAFT,
        STARTING,
        DENIALS_READING | {"reader": B1 | {"id": "b2"}, "answers": nobody},
    )["reading"]
    third = reading_put(
        DENIALS_DRAFT, STARTING, DENIALS_READING | {"reader": B1 | {"id": "b3"}, "answers": {}}
    )["reading"]

    def checked_with(readings: Json) -> tuple[Json, Json]:
        request = obligations_request(DENIALS_DRAFT, STARTING, readings=readings)
        return request, style_check(
            DENIALS_DRAFT.source, DENIALS, STARTING, DENIALS_DRAFT.splits, readings=readings
        )

    return {
        ("style_check", "denials-for-a-reader"): checked_with({"b1": first}),
        ("style_check", "denials-for-two-readers"): checked_with({"b1": first, "b2": second}),
        ("style_check", "denials-with-no-answer"): checked_with({"b3": third}),
    }


# A draft for the rules that read the kinds of the chains of a reading: a method assumes
# something, the word `It` is the subject of a verb that only a person does, and a short
# sentence has the subject `Trust`.
ACTORS = ["The method assumes that the list is complete. It argues well. Trust is fragile."]
ACTORS_DRAFT = Draft(ACTORS[0] + "\n", ACTORS, {})
ACTORS_ROWS = conllu(
    [
        row(1, "The", "DET", 2, "det"),
        row(2, "method", "NOUN", 3, "nsubj"),
        row(3, "assumes", "VERB", 0, "root", lemma="assume", feats=FINITE),
        row(4, "that", "SCONJ", 8, "mark"),
        row(5, "the", "DET", 6, "det"),
        row(6, "list", "NOUN", 8, "nsubj"),
        row(7, "is", "AUX", 8, "cop", lemma="be", feats=FINITE),
        row(8, "complete", "ADJ", 3, "ccomp"),
        row(9, ".", "PUNCT", 3, "punct"),
    ],
    [
        row(1, "It", "PRON", 2, "nsubj"),
        row(2, "argues", "VERB", 0, "root", lemma="argue", feats=FINITE),
        row(3, "well", "ADV", 2, "advmod"),
        row(4, ".", "PUNCT", 2, "punct"),
    ],
    [
        row(1, "Trust", "NOUN", 3, "nsubj"),
        row(2, "is", "AUX", 3, "cop", lemma="be", feats=FINITE),
        row(3, "fragile", "ADJ", 0, "root"),
        row(4, ".", "PUNCT", 3, "punct"),
    ],
)


def actor_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the rules `STY-S12` and `STY-P02` with the chains of a reading.

    For the reader `b1`, the method and trust are abstract things, and the
    word `It` refers to the method. For the reader `b2`, the method is an
    object, and trust has no chain.
    """
    annotations = {"s1": {"p01": ACTORS_ROWS}}
    lexicon: Json = STARTING | {"base": lexicon_of(animate=["assume", "argue"])["base"]}
    method: Json = {"id": "e1", "label": "the method", "mentions": [place_at(0, 2)]}
    trust: Json = {"id": "e2", "label": "trust", "kind": "abstract", "mentions": [place_at(13, 14)]}
    sections: Json = {
        "reader": B1,
        "chains": [method | {"kind": "abstract"}, trust],
        "units": [unit_at("u1", 0, 9), unit_at("u2", 9, 13), unit_at("u3", 13, 17)],
        "answers": {"O:p01:REF:9": {"type": "chain", "chain": "e1"}},
    }
    other = sections | {"reader": B1 | {"id": "b2"}, "chains": [method | {"kind": "object"}]}

    def stored(sent: Json, *, annotated: bool) -> Json:
        layer = annotations if annotated else None
        record: Json = reading_put(ACTORS_DRAFT, lexicon, sent, annotations=layer)["reading"]
        return record

    def checked_with(readings: Json | None, *, annotated: bool) -> tuple[Json, Json]:
        fields: Json = ({"syntax": annotations} if annotated else {}) | (
            {} if readings is None else {"readings": readings}
        )
        return obligations_request(ACTORS_DRAFT, lexicon, **fields), style_check(
            ACTORS_DRAFT.source,
            ACTORS,
            lexicon,
            annotations=annotations if annotated else None,
            readings=readings,
        )

    return {
        ("style_check", "actors-for-a-reader"): checked_with(
            {"b1": stored(sections, annotated=True)}, annotated=True
        ),
        ("style_check", "actors-for-two-readers"): checked_with(
            {"b1": stored(sections, annotated=True), "b2": stored(other, annotated=True)},
            annotated=True,
        ),
        ("style_check", "actors-with-no-annotation"): checked_with(
            {"b1": stored(sections, annotated=False)}, annotated=False
        ),
        ("style_check", "actors-with-no-reading"): checked_with(None, annotated=True),
    }


# A draft for the rule of the coined labels: a label in the two sentences of the first
# paragraph, and another label one time in the second paragraph.
LABELS = [
    "The complexity trap grows. These complexity traps grow.",
    "We face the paradox of choice.",
]
LABELS_DRAFT = Draft("\n\n".join(LABELS) + "\n", LABELS, {})
LABELS_ROWS = {
    "p01": conllu(
        [
            row(1, "The", "DET", 3, "det"),
            row(2, "complexity", "NOUN", 3, "compound"),
            row(3, "trap", "NOUN", 4, "nsubj"),
            row(4, "grows", "VERB", 0, "root", lemma="grow", feats=FINITE),
            row(5, ".", "PUNCT", 4, "punct"),
        ],
        [
            row(1, "These", "DET", 3, "det", lemma="this"),
            row(2, "complexity", "NOUN", 3, "compound"),
            row(3, "traps", "NOUN", 4, "nsubj", lemma="trap"),
            row(4, "grow", "VERB", 0, "root", feats=FINITE),
            row(5, ".", "PUNCT", 4, "punct"),
        ],
    ),
    "p02": conllu(
        [
            row(1, "We", "PRON", 2, "nsubj"),
            row(2, "face", "VERB", 0, "root", feats=FINITE),
            row(3, "the", "DET", 4, "det"),
            row(4, "paradox", "NOUN", 2, "obj"),
            row(5, "of", "ADP", 6, "case"),
            row(6, "choice", "NOUN", 4, "nmod"),
            row(7, ".", "PUNCT", 2, "punct"),
        ]
    ),
}


def label_rule_cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return the cases of the rule `STY-T08`, which a reading refines.

    The reader `b1` gives no unit that defines the label of the first
    paragraph, and the reader `b2` gives the first sentence as its definition.
    """
    annotations = {"s1": LABELS_ROWS}
    lexicon: Json = STARTING | {"base": lexicon_of(**{"problem-noun": ["paradox", "trap"]})["base"]}
    units = [unit_at("u1", 0, 5), unit_at("u2", 5, 10), unit_at("u3", 0, 7, "p02")]
    plain: Json = {"reader": B1, "units": units}
    defining: Json = {
        "reader": B1 | {"id": "b2"},
        "units": [units[0] | {"force": "define"}, *units[1:]],
    }

    def stored(sent: Json) -> Json:
        record: Json = reading_put(LABELS_DRAFT, lexicon, sent, annotations=annotations)["reading"]
        return record

    def checked_with(readings: Json | None) -> tuple[Json, Json]:
        fields: Json = {"syntax": annotations} | (
            {} if readings is None else {"readings": readings}
        )
        return obligations_request(LABELS_DRAFT, lexicon, **fields), style_check(
            LABELS_DRAFT.source, LABELS, lexicon, annotations=annotations, readings=readings
        )

    return {
        ("style_check", "labels"): checked_with(None),
        ("style_check", "labels-that-no-unit-defines"): checked_with({"b1": stored(plain)}),
        ("style_check", "labels-that-a-unit-defines"): checked_with({"b2": stored(defining)}),
        ("style_check", "labels-for-two-readers"): checked_with(
            {"b1": stored(plain), "b2": stored(defining)}
        ),
    }


def cases() -> dict[tuple[str, str], tuple[Json, Json]]:
    """Return each case that this module describes: its request and its expected response."""
    whole = reading_put(WORKED_DRAFT, STARTING, WORKED_READING)
    units_first = reading_put(WORKED_DRAFT, STARTING, {"reader": B1, "units": WORKED_UNITS})
    no_answer: Json = {"reader": B1, "answers": {"O:p01:REF:21": {"na": "other-sense"}}}
    removing: Json = {"reader": B1, "remove": ["e1", "O:p01:REF:21", "u9"]}
    only_reader: Json = {"reader": UPTAKE_READING["reader"]}
    uptake = reading_put(UPTAKE_DRAFT, STARTING, UPTAKE_READING)
    uptake_readings: Json = {
        "b1": reading_put(UPTAKE_DRAFT, STARTING, {"reader": B1, "units": [unit_at("x1", 0, 8)]})[
            "reading"
        ],
        "a1": uptake["reading"],
    }
    uptake_stale: Json = uptake["reading"] | {
        "paras": uptake["reading"]["paras"] | {"p02": sha("another text")}
    }
    clause_layer = {"s1": {"p01": clause_rows("PRON")}}
    clause_units: Json = {
        "reader": B1,
        "units": [unit_at("x1", 0, 5), unit_at("x2", 6, 13, force="direct")],
    }
    to_nothing: Json = {"reader": B1, "answers": {"O:p01:REF:3": {"type": "generic"}}}
    warned = reading_put(WORKED_DRAFT, STARTING, to_nothing, stored=whole["reading"])
    dangling: Json = {
        "reader": B1,
        "units": WORKED_UNITS,
        "answers": {
            "O:p01:CONN:6": {"type": "inference", "from": ["u1"], "to": "u9", "mode": "deductive"},
            "O:p01:REF:21": {"type": "chain", "chain": "e7"},
        },
        "gist": {"thesis": "u8", "supports": ["u1"], "unargued": []},
    }
    misplaced: Json = {
        "reader": B1,
        "chains": [
            {"id": "u1", "label": "x", "kind": "other", "mentions": [place_at(33, 35)]},
        ],
        "units": [
            unit_at("u1", 0, 5),
            unit_at("u2", 3, 9),
            unit_at("u2", 30, 40),
            unit_at("u3", 5, 5),
            unit_at("u4", 0, 2, "p09"),
        ],
        "answers": {"O:p01:REF:21": {"type": "bound", "ante": place_at(40, 41)}},
    }
    in_context: Json = {
        "reader": B1,
        "units": [
            unit_at("u1", 0, 5),
            unit_at("u2", 7, 14, ctx="u1"),
            unit_at("u3", 15, 26, force="suppose", ctx="u4"),
            unit_at("u4", 28, 33, force="suppose"),
        ],
    }
    saw_more = B1 | {"saw": ["text", "words", "intent", "findings"]}
    overlapping: Json = {
        "reader": B1,
        "units": [unit_at("u1", 0, 5), unit_at("u2", 3, 9), unit_at("u3", 3, 4)],
    }
    late: Json = {
        "reader": B1,
        "answers": {
            "O:p01:REF:21": {
                "type": "bound",
                "ante": place_at(28, 29),
                "alts": [
                    {"type": "discourse", "range": place_at(21, 26), "status": "remote"},
                    {
                        "type": "bound",
                        "ante": place_at(30, 31),
                        "cataphoric": True,
                        "status": "live",
                    },
                ],
            }
        },
    }
    many_faults: Json = {
        "reader": B1,
        "units": [unit_at(f"x{number}", 40 + number, 50 + number) for number in range(32)],
    }
    b2 = B1 | {"id": "b2"}
    worked_sheet: Json = intent_put(WORKED_DRAFT, STARTING, WORKED_SHEET)["intent"]
    uptake_sheet: Json = intent_put(UPTAKE_DRAFT, STARTING, UPTAKE_SHEET)["intent"]
    # The sheet with the stamp of another text of the second paragraph, and with an opponent
    # in a paragraph that the version does not have.
    stale_sheet: Json = uptake_sheet | {
        "paras": uptake_sheet["paras"] | {"p02": sha("another text")},
        "opponents": [{"id": "smith", "paras": ["p01", "p07"]}],
    }
    clause_sheet: Json = {"referents": {"O:p01:REF:2": place_at(0, 2)}}
    one_unit: Json = {"reader": B1, "units": [unit_at("u1", 0, 2)]}
    chains_only: Json = {"reader": B1, "chains": UPTAKE_READING["chains"]}
    second_only: Json = {
        "reader": B1,
        "units": [unit_at("c1", 0, 7, "p02")],
        "answers": {"O:p02:BACK:19": {"target": place_at(0, 8)}},
    }
    # The worked example with the second part of its map: a step that attacks a premise.
    attacked: Json = {"b1": worked_changed({"map": WORKED_MAP_MORE}, worked_stored())}
    two_readings: Json = {
        "b1": reading_put(UPTAKE_DRAFT, STARTING, second_only)["reading"],
        "a1": uptake["reading"],
    }
    clause_gap: Json = reading_put(
        CLAUSES_DRAFT,
        STARTING,
        {
            "reader": B1,
            "units": [unit_at("x1", 0, 2), unit_at("x2", 6, 13, force="direct")],
            "answers": {"O:p01:REF:3": {"type": "generic"}},
        },
        annotations=clause_layer,
    )["reading"]
    both_readings: Json = {
        "a1": uptake["reading"],
        "b1": reading_put(UPTAKE_DRAFT, STARTING, UPTAKE_BLIND)["reading"],
    }
    # The reader `b1` reads the second paragraph only.
    part_readings: Json = both_readings | {
        "b1": reading_put(UPTAKE_DRAFT, STARTING, second_only)["reading"]
    }
    # The readings of the author and of two fresh readers: the second fresh reader has the
    # reading of the first one.
    fresh_readings: Json = both_readings | {
        "b2": both_readings["b1"] | {"reader": B1 | {"id": "b2"}}
    }
    # The file of the reading of the reader `b1` after a person changed it: a unit has words
    # that the paragraph does not have.
    damaged_readings: Json = both_readings | {
        "b1": both_readings["b1"] | {"units": [*both_readings["b1"]["units"], unit_at("u9", 0, 99)]}
    }
    # The lexicon of that draft with the words `Of course` in the class of the rule `STY-T05`.
    # The reader `a1` finds no support for the claim that the words mark, and the reader `b1`
    # finds a unit that supports it. The reader `b1` takes the question as rhetorical, and the
    # reader `a1` does not.
    obvious: Json = STARTING | {"base": {"schema": SCHEMA, "cls": {"obvious": [["of", "course"]]}}}
    style_base: Json = {
        "schema": SCHEMA,
        "source": UPTAKE_DRAFT.source,
        "blocks": UPTAKE_VERSION.record,
        "lexicon": obvious,
    }
    waived_question = UPTAKE_WAIVED_DRAFT
    # The readings of the worked example by two readers. The reader `b2` gives the other order
    # of scope for the first sentence. A person then changed the file of its reading: the
    # order for the last sentence names a word that is no scope-bearing item.
    other_order = reading_put(
        WORKED_DRAFT,
        STARTING,
        WORKED_READING
        | {
            "reader": B1 | {"id": "b2"},
            "answers": WORKED_ANSWERS | {"O:p01:SCOPE:0": {"order": [3, 0]}},
        },
    )["reading"]
    scope_readings: Json = {
        "b1": whole["reading"],
        "b2": other_order
        | {"answers": other_order["answers"] | {"O:p01:SCOPE:27": {"order": [28, 30]}}},
    }
    no_item: Json = {
        "reader": B1,
        "answers": {
            "O:p01:SCOPE:0": {
                "order": [0, 4],
                "alts": [
                    {"order": [9, 0], "status": "live"},
                    {"order": [3, 0], "status": "remote"},
                ],
            },
            "O:p01:SCOPE:15": {"order": [16, 18]},
        },
    }
    modal_readings: Json = {
        "b1": reading_put(MODAL_DRAFT, STARTING, MODAL_READING)["reading"],
        "b2": reading_put(MODAL_DRAFT, STARTING, MODAL_SECOND)["reading"],
    }
    diff_found: list[Json] = diff(UPTAKE_DRAFT, STARTING, both_readings, ("a1", "b1"))["append"]
    diff_log: list[Json] = [
        *diff_found,
        {
            "finding": diff_found[1]["id"],
            "status": "reading-error",
            "blame": "reading",
            "reason": "The reader took the extent too short.",
        },
    ]
    open_base: Json = {"schema": SCHEMA, "lexicon": QUIET}
    no_paragraph = 'There is no paragraph "p09". The paragraphs are: p01, p02.'
    other_source = (
        'The field "blocks.sha" is not the SHA-256 of the source: the record is for another source.'
    )
    return {
        ("doc_open", "worked-example"): (
            open_base | {"title": "Worked example", "text": WORKED_EXAMPLE + "\n"},
            doc_open(WORKED_EXAMPLE + "\n", "Worked example", [WORKED_EXAMPLE], QUIET),
        ),
        ("doc_open", "two-paragraphs"): (
            {"schema": SCHEMA, "lexicon": LOUD, "text": TWO_SOURCE},
            doc_open(TWO_SOURCE, None, TWO, LOUD, TWO_SPLITS),
        ),
        ("doc_open", "more-findings-than-the-limit"): (
            open_base | {"text": MANY},
            doc_open(MANY, None, [MANY], QUIET),
        ),
        ("doc_open", "forms-match-by-key"): (
            {"schema": SCHEMA, "lexicon": KEYED_LEXICON, "text": KEYED + "\n"},
            doc_open(KEYED + "\n", None, [KEYED], KEYED_LEXICON, KEYED_SPLITS),
        ),
        ("doc_open", "patterns-of-words"): (
            {"schema": SCHEMA, "lexicon": PATTERNS_LEXICON, "text": PATTERNS + "\n"},
            doc_open(PATTERNS + "\n", None, [PATTERNS], PATTERNS_LEXICON, PATTERNS_SPLITS),
        ),
        ("doc_open", "markdown-blocks"): (
            {"schema": SCHEMA, "lexicon": NO_CLASS, "text": BLOCKS_SOURCE},
            doc_open(BLOCKS_SOURCE, None, BLOCKS, NO_CLASS),
        ),
        ("words", "markdown-blocks"): (
            {
                "schema": SCHEMA,
                "source": BLOCKS_SOURCE,
                "blocks": BLOCKS_RECORD,
                "paras": ["p01", "p04", "p05", "p06"],
            },
            words(BLOCKS_SOURCE, BLOCKS, ["p01", "p04", "p05", "p06"]),
        ),
        ("style_check", "markdown-blocks"): (
            {
                "schema": SCHEMA,
                "source": BLOCKS_SOURCE,
                "blocks": BLOCKS_RECORD,
                "lexicon": NO_CLASS,
            },
            style_check(BLOCKS_SOURCE, BLOCKS, NO_CLASS),
        ),
        ("style_check", "syntax-layer"): (
            layered(SYNTAX_STORED),
            style_check(
                SYNTAX_DRAFT.source,
                SYNTAX,
                SYNTAX_LEXICON,
                SYNTAX_DRAFT.splits,
                SYNTAX_LOG,
                annotations=SYNTAX_STORED,
            ),
        ),
        ("style_check", "sentences-of-an-annotation"): (
            layered({"s1": {"p01": JOINED}}),
            style_check(
                SYNTAX_DRAFT.source,
                SYNTAX,
                SYNTAX_LEXICON,
                SYNTAX_DRAFT.splits,
                SYNTAX_LOG,
                annotations={"s1": {"p01": JOINED}},
            ),
        ),
        ("style_check", "members-by-lemma"): (
            layered(SYNTAX_STORED, lexicon=LEMMAS, log=[]),
            style_check(
                SYNTAX_DRAFT.source,
                SYNTAX,
                LEMMAS,
                SYNTAX_DRAFT.splits,
                annotations=SYNTAX_STORED,
            ),
        ),
        ("style_check", "members-by-lemma-in-one-paragraph"): (
            layered({"s1": {"p01": ANNOTATED}}, lexicon=LEMMAS, log=[]),
            style_check(
                SYNTAX_DRAFT.source,
                SYNTAX,
                LEMMAS,
                SYNTAX_DRAFT.splits,
                annotations={"s1": {"p01": ANNOTATED}},
            ),
        ),
        ("style_check", "members-with-no-annotation"): (
            layered(None, lexicon=LEMMAS, log=[]),
            style_check(SYNTAX_DRAFT.source, SYNTAX, LEMMAS, SYNTAX_DRAFT.splits),
        ),
        ("style_check", "rules-that-read-the-tree"): (
            trees(TREES_STORED),
            style_check(TREES_DRAFT.source, TREES, TREES_LEXICON, annotations=TREES_STORED),
        ),
        ("style_check", "rules-that-read-the-tree-with-no-annotation"): (
            trees(None),
            style_check(TREES_DRAFT.source, TREES, TREES_LEXICON),
        ),
        ("style_check", "rules-that-read-the-tree-in-one-paragraph"): (
            trees({"s1": {"p02": TREES_STORED["s1"]["p02"]}}),
            style_check(
                TREES_DRAFT.source,
                TREES,
                TREES_LEXICON,
                annotations={"s1": {"p02": TREES_STORED["s1"]["p02"]}},
            ),
        ),
        ("style_check", "clarity"): (
            clear(CLEAR_STORED),
            style_check(CLEAR_DRAFT.source, CLEAR, CLEAR_LEXICON, annotations=CLEAR_STORED),
        ),
        ("style_check", "clarity-with-no-annotation"): (
            clear(None),
            style_check(CLEAR_DRAFT.source, CLEAR, CLEAR_LEXICON),
        ),
        ("style_check", "budget-for-clauses"): (
            clear(CLEAR_STORED, CLEAR_SETTINGS),
            style_check(CLEAR_DRAFT.source, CLEAR, CLEAR_SETTINGS, annotations=CLEAR_STORED),
        ),
        ("style_check", "clefts-and-short-claims"): (
            frames(FRAMES_STORED),
            style_check(FRAMES_DRAFT.source, FRAMES, FRAMES_LEXICON, annotations=FRAMES_STORED),
        ),
        ("style_check", "stakes-and-attributions"): (
            sources(SOURCES_STORED),
            style_check(SOURCES_DRAFT.source, SOURCES, SOURCES_LEXICON, annotations=SOURCES_STORED),
        ),
        ("style_check", "hit-that-depends-on-the-analysis"): (
            daily(daily_rows("Alt=5:advmod:live")),
            style_check(
                DAILY_DRAFT.source,
                DAILY,
                DAILY_LEXICON,
                annotations={"s1": {"p01": daily_rows("Alt=5:advmod:live")}},
            ),
        ),
        ("style_check", "remote-alternative"): (
            daily(daily_rows("Alt=5:advmod:remote")),
            style_check(
                DAILY_DRAFT.source,
                DAILY,
                DAILY_LEXICON,
                annotations={"s1": {"p01": daily_rows("Alt=5:advmod:remote")}},
            ),
        ),
        ("style_check", "shapes-of-sentences"): (
            shapes(SHAPES_STORED),
            style_check(SHAPES_DRAFT.source, SHAPES, SHAPES_LEXICON, annotations=SHAPES_STORED),
        ),
        ("style_check", "shapes-of-sentences-with-no-annotation"): (
            shapes(None),
            style_check(SHAPES_DRAFT.source, SHAPES, SHAPES_LEXICON),
        ),
        ("style_check", "stale-annotation"): (
            layered({"s1": {"p02": UNSPLIT}}),
            style_check(
                SYNTAX_DRAFT.source,
                SYNTAX,
                SYNTAX_LEXICON,
                SYNTAX_DRAFT.splits,
                SYNTAX_LOG,
                annotations={"s1": {"p02": UNSPLIT}},
            ),
        ),
        ("style_check", "annotation-of-an-unknown-paragraph"): (
            layered({"s1": {"p03": ANNOTATED}}),
            rejected(
                "unknown-paragraph",
                'The annotation "syntax.s1.p03" is for the paragraph "p03", and the version has '
                "no such paragraph. The paragraphs are: p01, p02.",
            ),
        ),
        ("report", "syntax-layer"): (
            layered({"s1": {"p01": JOINED}}, doc=SYNTAX_VERSION.handle, format="markdown"),
            report(
                SYNTAX_VERSION.handle,
                SYNTAX_DRAFT,
                SYNTAX_LEXICON,
                SYNTAX_LOG,
                "markdown",
                annotations={"s1": {"p01": JOINED}},
            ),
        ),
        ("report", "stale-annotation-and-two-readers"): (
            layered(SYNTAX_PARTIAL | {"s2": {"p01": ANNOTATED}}, doc=SYNTAX_VERSION.handle)
            | {"format": "markdown", "lexicon": SYNTAX_ADDED},
            report(
                SYNTAX_VERSION.handle,
                SYNTAX_DRAFT,
                SYNTAX_ADDED,
                SYNTAX_LOG,
                "markdown",
                annotations=SYNTAX_PARTIAL | {"s2": {"p01": ANNOTATED}},
            ),
        ),
        ("report", "stale-annotation-and-two-readers-json"): (
            layered(SYNTAX_PARTIAL | {"s2": {"p01": ANNOTATED}}, doc=SYNTAX_VERSION.handle)
            | {"format": "json", "lexicon": SYNTAX_ADDED},
            report(
                SYNTAX_VERSION.handle,
                SYNTAX_DRAFT,
                SYNTAX_ADDED,
                SYNTAX_LOG,
                "json",
                annotations=SYNTAX_PARTIAL | {"s2": {"p01": ANNOTATED}},
            ),
        ),
        ("report", "certified-pack"): (
            layered(SYNTAX_STORED, doc=SYNTAX_VERSION.handle)
            | {"format": "markdown", "lexicon": SYNTAX_DECIDED},
            report(
                SYNTAX_VERSION.handle,
                SYNTAX_DRAFT,
                SYNTAX_DECIDED,
                SYNTAX_LOG,
                "markdown",
                annotations=SYNTAX_STORED,
            ),
        ),
        ("report", "certified-pack-json"): (
            layered(SYNTAX_STORED, doc=SYNTAX_VERSION.handle)
            | {"format": "json", "lexicon": SYNTAX_DECIDED},
            report(
                SYNTAX_VERSION.handle,
                SYNTAX_DRAFT,
                SYNTAX_DECIDED,
                SYNTAX_LOG,
                "json",
                annotations=SYNTAX_STORED,
            ),
        ),
        ("report", "syntax-layer-json"): (
            layered(SYNTAX_STORED, doc=SYNTAX_VERSION.handle, format="json"),
            report(
                SYNTAX_VERSION.handle,
                SYNTAX_DRAFT,
                SYNTAX_LEXICON,
                SYNTAX_LOG,
                "json",
                annotations=SYNTAX_STORED,
            ),
        ),
        ("style_check", "record-of-another-kind"): (
            {
                "schema": SCHEMA,
                "source": BLOCKS_SOURCE,
                "blocks": BLOCKS_WRONG,
                "lexicon": NO_CLASS,
            },
            rejected(
                "bad-blocks",
                'The field "blocks.blocks[0]" does not describe block 0 of the source. '
                f"The block is: {compact(BLOCKS_RECORD['blocks'][0])}",
            ),
        ),
        ("report", "source-findings"): (
            {
                "schema": SCHEMA,
                "source": BLOCKS_SOURCE,
                "blocks": BLOCKS_RECORD,
                "lexicon": NO_CLASS,
                "doc": BLOCKS_HANDLE,
                "format": "markdown",
            },
            report(BLOCKS_HANDLE, BLOCKS_DRAFT, NO_CLASS, [], "markdown"),
        ),
        ("doc_open", "inline-spans"): (
            {"schema": SCHEMA, "lexicon": NO_CLASS, "text": SPANS_SOURCE},
            doc_open(SPANS_SOURCE, None, SPANS, NO_CLASS),
        ),
        ("words", "inline-spans"): (
            {
                "schema": SCHEMA,
                "source": SPANS_SOURCE,
                "blocks": layers(SPANS_SOURCE, SPANS, {})[0],
                "paras": ["p01", "p02"],
            },
            words(SPANS_SOURCE, SPANS, ["p01", "p02"]),
        ),
        ("doc_open", "quotations"): (
            {"schema": SCHEMA, "lexicon": QUOTED_LEXICON, "text": QUOTED_SOURCE},
            doc_open(QUOTED_SOURCE, None, QUOTED, QUOTED_LEXICON),
        ),
        ("doc_open", "headings"): (
            {"schema": SCHEMA, "lexicon": HEADINGS_ON, "text": BLOCKS_SOURCE},
            doc_open(BLOCKS_SOURCE, None, BLOCKS, HEADINGS_ON),
        ),
        ("doc_open", "sentences-after-spans"): (
            {"schema": SCHEMA, "lexicon": NO_CLASS, "text": STAND_INS_SOURCE},
            doc_open(STAND_INS_SOURCE, None, STAND_INS, NO_CLASS),
        ),
        ("doc_open", "citations"): (
            {"schema": SCHEMA, "lexicon": NO_CLASS, "text": CITED_SOURCE},
            doc_open(CITED_SOURCE, None, CITED, NO_CLASS),
        ),
        ("lexicon", "get"): (
            {"schema": SCHEMA, "op": "get", "lexicon": DROPPING},
            lexicon_get(DROPPING),
        ),
        ("lexicon", "get-with-no-register"): (
            {"schema": SCHEMA, "op": "get", "lexicon": MIXED, "cls": None},
            lexicon_get(MIXED),
        ),
        ("lexicon", "get-one-class"): (
            {"schema": SCHEMA, "op": "get", "lexicon": MIXED, "cls": "stock"},
            lexicon_get(MIXED, "stock"),
        ),
        ("lexicon", "get-triggers"): (
            {"schema": SCHEMA, "op": "get", "lexicon": TRIGGERED},
            lexicon_get(TRIGGERED),
        ),
        ("lexicon", "trigger-of-a-kind-with-no-trigger"): (
            with_trigger({"UNIT": {"it": {}}}),
            rejected(
                "bad-request",
                'The field "lexicon.base.trigger" has the kind "UNIT". The kinds with triggers '
                "are: REF, CONN, ATTR, STANCE, PROM, BACK, SCOPE, MODAL, QUANT, NEGC, CMP, EX, "
                "RANGE.",
            ),
        ),
        ("lexicon", "weak-form-of-another-kind"): (
            with_trigger({"QUANT": {"some": {"weak": True}}}),
            rejected(
                "bad-request",
                'The field "lexicon.base.trigger.QUANT.some.weak" is for a form of the kind SCOPE '
                "only.",
            ),
        ),
        ("lexicon", "correction-form-of-another-kind"): (
            with_trigger({"CONN": {"but": {"types": ["contrast"], "correction": True}}}),
            rejected(
                "bad-request",
                'The field "lexicon.base.trigger.CONN.but.correction" is for a form of the kind '
                "NEGC only.",
            ),
        ),
        ("lexicon", "correction-form-with-the-value-false"): (
            with_trigger({"NEGC": {"not": {"correction": False}}}),
            rejected(
                "bad-request",
                'The field "lexicon.base.trigger.NEGC.not.correction" must be true: a negation '
                "has no such field.",
            ),
        ),
        ("lexicon", "end-form-of-another-kind"): (
            with_trigger({"NEGC": {"but": {"correction": True, "end": True}}}),
            rejected(
                "bad-request",
                'The field "lexicon.base.trigger.NEGC.but.end" is for a form of the kinds CMP and '
                "RANGE only.",
            ),
        ),
        ("lexicon", "end-form-with-the-value-false"): (
            with_trigger({"RANGE": {"from": {"end": False}}}),
            rejected(
                "bad-request",
                'The field "lexicon.base.trigger.RANGE.from.end" must be true: a start form has '
                "no such field.",
            ),
        ),
        ("lexicon", "comparative-with-the-end-mark-false"): (
            with_trigger({"CMP": {"more": {"end": False}, "than": {"end": True}}}),
            rejected(
                "bad-request",
                'The field "lexicon.base.trigger.CMP.more.end" must be true: a comparative has '
                "no such field.",
            ),
        ),
        ("lexicon", "weak-form-with-the-value-false"): (
            with_trigger({"SCOPE": {"a": {"weak": False}}}),
            rejected(
                "bad-request",
                'The field "lexicon.base.trigger.SCOPE.a.weak" must be true: a form that is not '
                "weak has no such field.",
            ),
        ),
        ("lexicon", "get-scope-bearing-forms"): (
            with_trigger(BEARING),
            lexicon_get(with_trigger(BEARING)["lexicon"]),
        ),
        ("lexicon", "trigger-that-is-no-key"): (
            with_trigger({"REF": {"The Former": {}}}),
            rejected(
                "bad-request",
                'The field "lexicon.base.trigger.REF" has the trigger "The Former". A trigger is '
                "forms in lower case with one space between each two of them. The form "
                '"*" is any one word, and it is not the first form.',
            ),
        ),
        ("lexicon", "trigger-with-relations-of-another-kind"): (
            with_trigger({"REF": {"it": {"types": ["inference"]}}}),
            rejected(
                "bad-request",
                'The field "lexicon.base.trigger.REF.it.types" is for a trigger of the kind CONN '
                "only.",
            ),
        ),
        ("lexicon", "unknown-class"): (
            {"schema": SCHEMA, "op": "get", "lexicon": MIXED, "cls": "buzz"},
            rejected(
                "unknown-class", 'The lexicon has no class "buzz". The classes are: hype, stock.'
            ),
        ),
        ("lexicon", "no-operation"): (
            {"schema": SCHEMA, "lexicon": MIXED},
            rejected("bad-request", 'The request has no field "op".'),
        ),
        ("lexicon", "unknown-operation"): (
            {"schema": SCHEMA, "op": "erase", "lexicon": MIXED},
            rejected("bad-request", 'The field "op" must be "get", "audit" or "put".'),
        ),
        ("lexicon", "audit"): (
            version(AUDITED_LEXICON, op="audit", doc=AUDITED_HANDLE, common=AUDITED_COMMON)
            | {"source": AUDITED_SOURCE, "blocks": AUDITED_BLOCKS},
            lexicon_audit(AUDITED_HANDLE, AUDITED_DRAFT, AUDITED_LEXICON, AUDITED_COMMON),
        ),
        ("lexicon", "audit-with-lemmas"): (
            lemmas_audit(LEMMAS_AUDITED_STORED),
            lexicon_audit(
                LEMMAS_AUDITED_HANDLE,
                LEMMAS_AUDITED_DRAFT,
                LEMMAS_AUDITED_LEXICON,
                LEMMAS_AUDITED_COMMON,
                LEMMAS_AUDITED_STORED,
            ),
        ),
        ("lexicon", "audit-of-forms"): (
            lemmas_audit(None),
            lexicon_audit(
                LEMMAS_AUDITED_HANDLE,
                LEMMAS_AUDITED_DRAFT,
                LEMMAS_AUDITED_LEXICON,
                LEMMAS_AUDITED_COMMON,
            ),
        ),
        ("lexicon", "audit-with-each-word-decided"): (
            version(NO_CLASS, op="audit", doc=TWO_HANDLE, common=TWO_COMMON),
            lexicon_audit(TWO_HANDLE, TWO_DRAFT, NO_CLASS, TWO_COMMON),
        ),
        ("lexicon", "audit-with-no-list"): (
            version(NO_CLASS, op="audit", doc=TWO_HANDLE),
            rejected("bad-request", 'The request has no field "common".'),
        ),
        ("lexicon", "audit-of-another-source"): (
            version(NO_CLASS, op="audit", doc=TWO_HANDLE, common=TWO_COMMON)
            | {"source": AUDITED_SOURCE},
            rejected(
                "bad-blocks",
                'The field "blocks.sha" is not the SHA-256 of the source: the record is for '
                "another source.",
            ),
        ),
        ("lexicon", "get-with-a-document"): (
            version(NO_CLASS, op="get", doc=TWO_HANDLE),
            rejected(
                "bad-request",
                'The request has the unknown fields "blocks", "doc", "source". '
                'The fields of this subcommand are: "op", "lexicon", "cls".',
            ),
        ),
        ("lexicon", "put"): (
            {
                "schema": SCHEMA,
                "op": "put",
                "lexicon": DROPPING,
                "entries": {"register": {"supervenience": "technical", "caf\u00e9": "rare"}},
                "reader": "b1",
            },
            lexicon_put(DROPPING, {"supervenience": "technical", "caf\u00e9": "rare"}, "b1"),
        ),
        ("lexicon", "put-senses"): (
            {
                "schema": SCHEMA,
                "op": "put",
                "lexicon": SENSES_LEXICON,
                "entries": {
                    "register": {"cause": "technical"},
                    "sense": {
                        "cause": ["efficient", "final"],
                        "supervenience": ["global", "local", "strong"],
                    },
                },
                "reader": "b1",
            },
            lexicon_put(
                SENSES_LEXICON,
                {"cause": "technical"},
                "b1",
                senses={
                    "cause": ["efficient", "final"],
                    "supervenience": ["global", "local", "strong"],
                },
            ),
        ),
        ("lexicon", "put-senses-of-a-word-that-is-no-term"): (
            {
                "schema": SCHEMA,
                "op": "put",
                "lexicon": SENSES_LEXICON,
                "entries": {"sense": {"smith": ["early", "late"]}},
                "reader": "b1",
            },
            rejected(
                "not-a-term",
                'The field "entries.sense" has the word "smith", and this word does not have the '
                'register "technical". Only a technical term has senses: give the register in '
                'the field "register" of the same request.',
            ),
        ),
        ("lexicon", "put-one-sense"): (
            {
                "schema": SCHEMA,
                "op": "put",
                "lexicon": SENSES_LEXICON,
                "entries": {"sense": {"premise": ["given"]}},
                "reader": "b1",
            },
            rejected(
                "bad-request",
                'The field "entries.sense.premise" must name two senses or more, each one time: '
                "a word with one sense has no senses in the lexicon.",
            ),
        ),
        ("lexicon", "get-senses"): (
            {"schema": SCHEMA, "op": "get", "lexicon": SENSES_LEXICON},
            lexicon_get(SENSES_LEXICON),
        ),
        ("lexicon", "put-the-first-decision"): (
            {
                "schema": SCHEMA,
                "op": "put",
                "lexicon": MIXED,
                "entries": {"register": {"o'brien": "proper"}},
                "reader": "owner",
            },
            lexicon_put(MIXED, {"o'brien": "proper"}, "owner"),
        ),
        ("lexicon", "put-members"): (
            {
                "schema": SCHEMA,
                "op": "put",
                "lexicon": DROPPING,
                "entries": {
                    "cls": {"animate": ["argue", "lead/VERB", "argue"], "stock": ["follow"]}
                },
                "reader": "b1",
            },
            lexicon_put(
                DROPPING,
                {},
                "b1",
                {"animate": ["argue", "lead/VERB", "argue"], "stock": ["follow"]},
            ),
        ),
        ("lexicon", "put-registers-and-members"): (
            {
                "schema": SCHEMA,
                "op": "put",
                "lexicon": MIXED,
                "entries": {"register": {"rise": "plain"}, "cls": {"nominal": ["payment"]}},
                "reader": "owner",
            },
            lexicon_put(MIXED, {"rise": "plain"}, "owner", {"nominal": ["payment"]}),
        ),
        ("lexicon", "put-a-dropped-member"): (
            {
                "schema": SCHEMA,
                "op": "put",
                "lexicon": DROPPING,
                "entries": {"cls": {"stock": ["caf\u00e9"]}},
                "reader": "b1",
            },
            rejected(
                "dropped-member",
                'The field "entries.cls.stock" has the member "caf\u00e9", and a lexicon document '
                "drops this member from the class. Only the owner can remove a drop from a "
                "lexicon file.",
            ),
        ),
        ("lexicon", "put-a-multiword-member"): (
            {
                "schema": SCHEMA,
                "op": "put",
                "lexicon": MIXED,
                "entries": {"cls": {"stock": [["it", "is"]]}},
                "reader": "b1",
            },
            rejected(
                "bad-request",
                'The field "entries.cls.stock[0]" must be a form or a lemma with a part of '
                "speech: the owner writes a member of more than one word in a lexicon file.",
            ),
        ),
        ("lexicon", "put-with-no-decision"): (
            {
                "schema": SCHEMA,
                "op": "put",
                "lexicon": MIXED,
                "entries": {"register": {}},
                "reader": "owner",
            },
            rejected(
                "bad-request",
                'The field "entries" must give one decision at least: a register for a word in '
                '"register", a member for a class in "cls", or the senses of a term in "sense".',
            ),
        ),
        ("lexicon", "put-with-no-reader"): (
            {
                "schema": SCHEMA,
                "op": "put",
                "lexicon": MIXED,
                "entries": {"register": {"hume": "proper"}},
            },
            rejected("bad-request", 'The request has no field "reader".'),
        ),
        ("doc_status", "open-findings"): (
            version(LOUDER, log=LOUD_LOG, doc=TWO_HANDLE, records=TWO_WORDS),
            doc_status(TWO_HANDLE, TWO_DRAFT, LOUDER, LOUD_LOG),
        ),
        ("doc_status", "no-finding"): (
            version(NO_CLASS, doc=WORKED_HANDLE, records=WORKED_WORDS)
            | {"source": WORKED_EXAMPLE + "\n", "blocks": WORKED_BLOCKS},
            doc_status(WORKED_HANDLE, WORKED_DRAFT, NO_CLASS, []),
        ),
        ("doc_status", "each-finding-has-a-decision"): (
            version(QUIET, log=QUIET_DECIDED, doc=QUIET_HANDLE, records=QUIET_WORDS)
            | {"source": QUIET_SOURCE, "blocks": QUIET_BLOCKS},
            doc_status(QUIET_HANDLE, QUIET_DRAFT, QUIET, QUIET_DECIDED),
        ),
        ("doc_status", "stale-and-absent-records"): (
            version(LOUDER, log=LOUD_LOG, doc=TWO_HANDLE, records=TWO_DAMAGED),
            doc_status(TWO_HANDLE, TWO_DRAFT, LOUDER, LOUD_LOG, stored=TWO_DAMAGED),
        ),
        ("doc_status", "no-records"): (
            version(LOUDER, doc=TWO_HANDLE),
            doc_status(TWO_HANDLE, TWO_DRAFT, LOUDER, [], stored={}),
        ),
        ("doc_status", "annotations-of-two-readers"): (
            status_request(SYNTAX_PARTIAL),
            doc_status(
                SYNTAX_VERSION.handle,
                SYNTAX_DRAFT,
                SYNTAX_LEXICON,
                SYNTAX_LOG,
                annotations=SYNTAX_PARTIAL,
            ),
        ),
        ("doc_status", "stale-annotation"): (
            status_request({"s1": SYNTAX_PARTIAL["s1"]}),
            doc_status(
                SYNTAX_VERSION.handle,
                SYNTAX_DRAFT,
                SYNTAX_LEXICON,
                SYNTAX_LOG,
                annotations={"s1": SYNTAX_PARTIAL["s1"]},
            ),
        ),
        ("doc_status", "current-annotations"): (
            status_request({"s1": SYNTAX_STORED["s1"]}),
            doc_status(
                SYNTAX_VERSION.handle,
                SYNTAX_DRAFT,
                SYNTAX_LEXICON,
                SYNTAX_LOG,
                annotations={"s1": SYNTAX_STORED["s1"]},
            ),
        ),
        ("doc_status", "annotation-of-an-unknown-paragraph"): (
            status_request({"s1": {"p03": ANNOTATED}}),
            rejected(
                "unknown-paragraph",
                'The annotation "syntax.s1.p03" is for the paragraph "p03", and the version has '
                "no such paragraph. The paragraphs are: p01, p02.",
            ),
        ),
        ("doc_status", "no-handle"): (
            version(LOUDER, records=TWO_WORDS),
            rejected("bad-request", 'The request has no field "doc".'),
        ),
        ("doc_status", "handle-with-no-version"): (
            version(LOUDER, doc="doc-56f3", records=TWO_WORDS),
            rejected("bad-request", 'The field "doc" must be a handle such as "essay-3f9a@v001".'),
        ),
        ("doc_status", "record-of-no-paragraph"): (
            version(LOUDER, doc=TWO_HANDLE, records={"p03.words": TWO_WORDS["p01.words"]}),
            rejected(
                "unknown-paragraph",
                'The record "p03.words" is for the paragraph "p03", and the version has no such '
                "paragraph. The paragraphs are: p01, p02.",
            ),
        ),
        ("doc_revise", "second-version"): (
            {
                "schema": SCHEMA,
                "doc": REVISED_HANDLE,
                "source": REVISED_SOURCE,
                "blocks": REVISED_RECORD,
                "log": REVISED_LOG,
                "text": SECOND_SOURCE,
                "lexicon": REVISED_LEXICON,
            },
            SECOND_RESPONSE,
        ),
        ("doc_revise", "third-version"): (
            {
                "schema": SCHEMA,
                "doc": SECOND_HANDLE,
                "source": SECOND_SOURCE,
                "blocks": SECOND_RECORD,
                "text": THIRD_SOURCE,
                "lexicon": REVISED_LEXICON,
                "packs": ["tropes"],
            },
            doc_revise(SECOND_VERSION, THIRD_SOURCE, THIRD, REVISED_LEXICON, packs=["tropes"]),
        ),
        ("doc_revise", "decisions-of-the-version-before"): (
            {
                "schema": SCHEMA,
                "doc": REVISED_HANDLE,
                "source": REVISED_SOURCE,
                "blocks": REVISED_RECORD,
                "log": DECIDED_LOG,
                "text": SECOND_SOURCE,
                "lexicon": REVISED_LEXICON,
            },
            doc_revise(FIRST_VERSION, SECOND_SOURCE, SECOND, REVISED_LEXICON, DECIDED_LOG),
        ),
        ("doc_revise", "annotations-of-the-version-before"): (
            revision(SYNTAX_SECOND_SOURCE, SYNTAX_STORED),
            doc_revise(
                SYNTAX_VERSION,
                SYNTAX_SECOND_SOURCE,
                SYNTAX_SECOND,
                SYNTAX_LEXICON,
                SYNTAX_LOG,
                splits={"p02": {1: ("does", "n't")}},
                annotations=SYNTAX_STORED,
            ),
        ),
        ("doc_revise", "annotation-of-a-removed-paragraph"): (
            revision(SYNTAX_SHORTER_SOURCE, SYNTAX_STORED),
            doc_revise(
                SYNTAX_VERSION,
                SYNTAX_SHORTER_SOURCE,
                [SYNTAX[1]],
                SYNTAX_LEXICON,
                SYNTAX_LOG,
                splits={"p01": {1: ("does", "n't")}},
                annotations=SYNTAX_STORED,
            ),
        ),
        ("doc_revise", "annotation-of-an-unknown-paragraph"): (
            revision(SYNTAX_SHORTER_SOURCE, {"s1": {"p03": ANNOTATED}}),
            rejected(
                "unknown-paragraph",
                'The annotation "syntax.s1.p03" is for the paragraph "p03", and the version has '
                "no such paragraph. The paragraphs are: p01, p02.",
            ),
        ),
        ("doc_revise", "annotation-of-no-reader"): (
            revision(SYNTAX_SHORTER_SOURCE, {"Reader 1": {"p01": ANNOTATED}}),
            rejected(
                "bad-request",
                'The field "syntax" has the name "Reader 1", which is not the name of a reader: '
                'lower-case letters, digits and hyphens, with a letter first, such as "b1", and '
                'not the word "intent".',
            ),
        ),
        ("doc_revise", "no-paragraph"): (
            {
                "schema": SCHEMA,
                "doc": REVISED_HANDLE,
                "source": REVISED_SOURCE,
                "blocks": REVISED_RECORD,
                "text": "\n",
                "lexicon": REVISED_LEXICON,
            },
            rejected(
                "empty-document",
                'The text has no paragraph. Give the text of the draft in the field "text".',
            ),
        ),
        ("doc_revise", "record-of-another-source"): (
            {
                "schema": SCHEMA,
                "doc": REVISED_HANDLE,
                "source": SECOND_SOURCE,
                "blocks": REVISED_RECORD,
                "text": SECOND_SOURCE,
                "lexicon": REVISED_LEXICON,
            },
            rejected(
                "bad-blocks",
                'The field "blocks.sha" is not the SHA-256 of the source: the record is for '
                "another source.",
            ),
        ),
        ("doc_revise", "no-handle"): (
            {
                "schema": SCHEMA,
                "source": REVISED_SOURCE,
                "blocks": REVISED_RECORD,
                "text": SECOND_SOURCE,
                "lexicon": REVISED_LEXICON,
            },
            rejected("bad-request", 'The request has no field "doc".'),
        ),
        ("doc_revise", "handle-with-no-version"): (
            {
                "schema": SCHEMA,
                "doc": REVISED_HANDLE.split("@", maxsplit=1)[0],
                "source": REVISED_SOURCE,
                "blocks": REVISED_RECORD,
                "text": SECOND_SOURCE,
                "lexicon": REVISED_LEXICON,
            },
            rejected("bad-request", 'The field "doc" must be a handle such as "essay-3f9a@v001".'),
        ),
        ("doc_open", "not-in-nfc"): (
            {"schema": SCHEMA, "lexicon": NO_CLASS, "text": OXIA + "\n"},
            doc_open(OXIA + "\n", None, [OXIA], NO_CLASS),
        ),
        ("doc_open", "possibly-not-in-nfc"): (
            {"schema": SCHEMA, "lexicon": NO_CLASS, "text": DECOMPOSED + "\n"},
            doc_open(DECOMPOSED + "\n", None, [DECOMPOSED], NO_CLASS),
        ),
        ("doc_open", "emphasis-at-the-start"): (
            {"schema": SCHEMA, "lexicon": NO_CLASS, "text": STARTS_SOURCE},
            doc_open(STARTS_SOURCE, None, STARTS, NO_CLASS),
        ),
        ("doc_open", "comments-with-no-end"): (
            {"schema": SCHEMA, "lexicon": NO_CLASS, "text": OPEN_SOURCE},
            doc_open(OPEN_SOURCE, None, OPEN, NO_CLASS),
        ),
        ("doc_open", "code-block-with-no-end"): (
            {"schema": SCHEMA, "lexicon": NO_CLASS, "text": OPEN_CODE_SOURCE},
            doc_open(OPEN_CODE_SOURCE, None, OPEN[:1], NO_CLASS),
        ),
        ("doc_open", "waivers-in-the-source"): (
            {"schema": SCHEMA, "lexicon": WAIVED_LEXICON, "text": WAIVED_SOURCE},
            doc_open(WAIVED_SOURCE, None, WAIVED, WAIVED_LEXICON),
        ),
        ("style_check", "waivers-in-the-source"): (
            {
                "schema": SCHEMA,
                "source": WAIVED_SOURCE,
                "blocks": WAIVED_RECORD,
                "lexicon": WAIVED_LEXICON,
            },
            style_check(WAIVED_SOURCE, WAIVED, WAIVED_LEXICON),
        ),
        ("style_check", "waivers-of-another-pack"): (
            {
                "schema": SCHEMA,
                "source": WAIVED_SOURCE,
                "blocks": WAIVED_RECORD,
                "lexicon": WAIVED_LEXICON,
                "packs": ["tropes"],
            },
            style_check(WAIVED_SOURCE, WAIVED, WAIVED_LEXICON, packs=["tropes"]),
        ),
        ("report", "waivers-in-the-source"): (
            {
                "schema": SCHEMA,
                "source": WAIVED_SOURCE,
                "blocks": WAIVED_RECORD,
                "lexicon": WAIVED_LEXICON,
                "doc": WAIVED_HANDLE,
                "format": "markdown",
            },
            report(WAIVED_HANDLE, WAIVED_DRAFT, WAIVED_LEXICON, [], "markdown"),
        ),
        ("report", "waivers-in-the-source-json"): (
            {
                "schema": SCHEMA,
                "source": WAIVED_SOURCE,
                "blocks": WAIVED_RECORD,
                "lexicon": WAIVED_LEXICON,
                "doc": WAIVED_HANDLE,
                "format": "json",
            },
            report(WAIVED_HANDLE, WAIVED_DRAFT, WAIVED_LEXICON, [], "json"),
        ),
        ("doc_open", "decorative-characters"): (
            {"schema": SCHEMA, "lexicon": DECOR_LEXICON, "text": DECOR + "\n"},
            doc_open(DECOR + "\n", None, [DECOR], DECOR_LEXICON, DECOR_SPLITS),
        ),
        ("doc_open", "duplicated-text"): (
            {"schema": SCHEMA, "lexicon": lexicon_of(), "text": COPIES_SOURCE},
            doc_open(COPIES_SOURCE, None, COPIES, lexicon_of()),
        ),
        ("doc_open", "estimates"): (
            {"schema": SCHEMA, "lexicon": ESTIMATES_LEXICON, "text": ESTIMATES + "\n"},
            doc_open(ESTIMATES + "\n", None, [ESTIMATES], ESTIMATES_LEXICON),
        ),
        ("doc_open", "one-pack"): (
            {
                "schema": SCHEMA,
                "lexicon": ESTIMATES_LEXICON,
                "text": ESTIMATES + "\n",
                "packs": ["estimative"],
            },
            doc_open(ESTIMATES + "\n", None, [ESTIMATES], ESTIMATES_LEXICON, packs=["estimative"]),
        ),
        ("doc_open", "packs-not-a-list"): (
            open_base | {"text": "A b.", "packs": "tropes"},
            rejected("bad-request", 'The field "packs" must be a list.'),
        ),
        ("doc_open", "flat-rhythm"): (
            {"schema": SCHEMA, "lexicon": NO_CLASS, "text": FLAT_SOURCE},
            doc_open(FLAT_SOURCE, None, FLAT, NO_CLASS),
        ),
        ("doc_open", "sentences"): (
            {"schema": SCHEMA, "lexicon": SENTENCES_LEXICON, "text": SENTENCES_SOURCE},
            doc_open(SENTENCES_SOURCE, None, SENTENCES, SENTENCES_LEXICON),
        ),
        ("doc_open", "no-text"): (
            open_base | {"title": "Essay"},
            rejected("bad-request", 'The request has no field "text".'),
        ),
        ("doc_open", "no-lexicon"): (
            {"schema": SCHEMA, "text": "A b."},
            rejected("bad-request", 'The request has no field "lexicon".'),
        ),
        ("doc_open", "title-not-string"): (
            open_base | {"text": "A b.", "title": 7},
            rejected("bad-request", 'The field "title" must be a string.'),
        ),
        ("doc_open", "empty-text"): (
            open_base | {"text": "  \n\n\t\n"},
            rejected(
                "empty-document",
                'The text has no paragraph. Give the text of the draft in the field "text".',
            ),
        ),
        ("style_check", "findings"): (
            version(LOUD),
            style_check(TWO_SOURCE, TWO, LOUD, TWO_SPLITS),
        ),
        ("style_check", "no-findings"): (
            version(QUIET),
            style_check(TWO_SOURCE, TWO, QUIET, TWO_SPLITS),
        ),
        ("style_check", "house-and-local-lexicon"): (
            version(
                {
                    "base": {"schema": SCHEMA, "cls": {}},
                    "house": {"schema": SCHEMA, "cls": {"stock": ["follow"]}},
                    "local": {"schema": SCHEMA, "cls": {"stock": ["naïve"]}},
                }
            ),
            style_check(TWO_SOURCE, TWO, lexicon_of(stock=["follow", "naïve"]), TWO_SPLITS),
        ),
        ("style_check", "multiword-and-tagged-members"): (
            version(MIXED),
            style_check(TWO_SOURCE, TWO, MIXED, TWO_SPLITS),
        ),
        ("style_check", "dropped-members"): (
            version(DROPPING),
            style_check(TWO_SOURCE, TWO, DROPPING, TWO_SPLITS),
        ),
        ("style_check", "unknown-register"): (
            version(
                {"base": {"schema": SCHEMA, "cls": {}, "register": {"hume": "name"}}},
            ),
            rejected(
                "bad-request",
                'The field "lexicon.base.register.hume" must be "technical", "proper", "rare" '
                'or "plain".',
            ),
        ),
        ("style_check", "settings-of-the-owner"): (
            version(SETTINGS),
            style_check(TWO_SOURCE, TWO, SETTINGS, TWO_SPLITS),
        ),
        ("style_check", "budget-counts-hits-in-text-order"): (
            version(ORDERED),
            style_check(TWO_SOURCE, TWO, ORDERED, TWO_SPLITS),
        ),
        ("style_check", "one-paragraph"): (
            version(SEVERAL, paras=["p02"]),
            style_check(TWO_SOURCE, TWO, SEVERAL, TWO_SPLITS, only=["p02"]),
        ),
        ("style_check", "paragraphs-in-request-order"): (
            version(LOUD, paras=["p02", "p01"], log=LOUD_LOG),
            style_check(TWO_SOURCE, TWO, LOUD, TWO_SPLITS, LOUD_LOG, only=["p02", "p01"]),
        ),
        ("style_check", "unknown-paragraph"): (
            version(LOUD, paras=["p01", "p09"]),
            rejected("unknown-paragraph", no_paragraph),
        ),
        ("style_check", "repeated-paragraph"): (
            version(LOUD, paras=["p01", "p01"]),
            rejected("bad-request", 'The field "paras[1]" repeats the paragraph "p01".'),
        ),
        ("style_check", "no-paragraph"): (
            version(LOUD, paras=[]),
            rejected("bad-request", 'The field "paras" must name one paragraph at least.'),
        ),
        ("style_check", "two-packs"): (
            version(SEVERAL, packs=["format", "tropes"]),
            style_check(TWO_SOURCE, TWO, SEVERAL, TWO_SPLITS, packs=["format", "tropes"]),
        ),
        ("style_check", "pack-that-needs-syntax"): (
            version(SEVERAL, packs=["clarity"]),
            style_check(TWO_SOURCE, TWO, SEVERAL, TWO_SPLITS, packs=["clarity"]),
        ),
        ("style_check", "unknown-pack"): (
            version(SEVERAL, packs=["tropes", "style"]),
            rejected("bad-request", f'The field "packs[1]" must be {PACK_NAMES}.'),
        ),
        ("style_check", "repeated-pack"): (
            version(SEVERAL, packs=["format", "tropes", "format"]),
            rejected("bad-request", 'The field "packs[2]" repeats the pack "format".'),
        ),
        ("style_check", "no-pack"): (
            version(SEVERAL, packs=[]),
            rejected("bad-request", 'The field "packs" must name one pack at least.'),
        ),
        ("style_check", "unknown-rule"): (
            version(
                {"base": {"schema": SCHEMA, "cls": {}, "rules": {"STY-X99": {"off": True}}}},
            ),
            rejected(
                "unknown-rule",
                'The field "lexicon.base.rules" has the rule id "STY-X99". No rule has this id.',
            ),
        ),
        ("style_check", "several-rules-in-text-order"): (
            version(SEVERAL),
            style_check(TWO_SOURCE, TWO, SEVERAL, TWO_SPLITS),
        ),
        ("style_check", "technical-use-is-exempt"): (
            version(
                SEVERAL
                | {"local": {"schema": SCHEMA, "cls": {}, "register": {"café": "technical"}}}
            ),
            style_check(
                TWO_SOURCE,
                TWO,
                SEVERAL
                | {"local": {"schema": SCHEMA, "cls": {}, "register": {"café": "technical"}}},
                TWO_SPLITS,
            ),
        ),
        ("style_check", "log-keeps-ids-and-states"): (
            version(LOUDER, log=LOUD_LOG),
            style_check(TWO_SOURCE, TWO, LOUDER, TWO_SPLITS, LOUD_LOG),
        ),
        ("style_check", "log-not-a-list"): (
            version(QUIET, log={}),
            rejected("bad-request", 'The field "log" must be a list.'),
        ),
        ("style_check", "no-lexicon"): (
            version(),
            rejected("bad-request", 'The request has no field "lexicon".'),
        ),
        ("style_check", "upper-case-form"): (
            version(lexicon_of(stock=["Follow"])),
            rejected(
                "bad-request", f'The field "lexicon.base.cls.stock[0]" must be {MEMBER_RULE}.'
            ),
        ),
        ("style_check", "apostrophe-not-of-a-key"): (
            version(lexicon_of(stock=["o\u2019clock"])),
            rejected(
                "bad-request", f'The field "lexicon.base.cls.stock[0]" must be {MEMBER_RULE}.'
            ),
        ),
        ("style_check", "other-source"): (
            version(QUIET, source=TWO_SOURCE + "More.\n"),
            rejected("bad-blocks", other_source),
        ),
        ("finding_set", "waive"): (
            {
                "schema": SCHEMA,
                "log": LOUD_LOG,
                "finding": FOLLOW,
                "status": "waived",
                "reason": "  The verb is in a quoted title. ",
            },
            finding_set(FOLLOW, "waived", "text", "The verb is in a quoted title."),
        ),
        ("finding_set", "reading-error"): (
            {"schema": SCHEMA, "log": LOUD_LOG, "finding": CAFE, "status": "reading-error"},
            finding_set(CAFE, "reading-error", "reading", ""),
        ),
        ("finding_set", "blame-the-lexicon"): (
            {
                "schema": SCHEMA,
                "log": LOUD_LOG,
                "finding": CAFE,
                "status": "fixed",
                "blame": "lexicon",
                "reason": "The class had a word that is not stock vocabulary.",
            },
            finding_set(
                CAFE, "fixed", "lexicon", "The class had a word that is not stock vocabulary."
            ),
        ),
        ("finding_set", "open-again"): (
            {"schema": SCHEMA, "log": LOUD_LOG, "finding": CAFE, "status": "open"},
            finding_set(CAFE, "open", "open", ""),
        ),
        ("finding_set", "unknown-finding"): (
            {"schema": SCHEMA, "log": LOUD_LOG, "finding": "F-0009", "status": "fixed"},
            rejected(
                "unknown-finding",
                f'There is no finding "F-0009". The findings have the ids F-0001 to {LAST_ID}.',
            ),
        ),
        ("finding_set", "no-findings"): (
            {"schema": SCHEMA, "log": [], "finding": "F-0001", "status": "fixed"},
            rejected(
                "unknown-finding", 'There is no finding "F-0001". The document has no finding.'
            ),
        ),
        ("finding_set", "no-log"): (
            {"schema": SCHEMA, "finding": "F-0001", "status": "fixed"},
            rejected(
                "unknown-finding", 'There is no finding "F-0001". The document has no finding.'
            ),
        ),
        ("finding_set", "waiver-without-reason"): (
            {"schema": SCHEMA, "log": LOUD_LOG, "finding": FOLLOW, "status": "waived"},
            rejected(
                "reason-required",
                'A waiver needs a reason. Give the reason in the field "reason".',
            ),
        ),
        ("finding_set", "stale-is-not-a-decision"): (
            {"schema": SCHEMA, "log": LOUD_LOG, "finding": FOLLOW, "status": "stale"},
            rejected(
                "bad-request",
                'The field "status" must be "open", "fixed", "reading-error" or "waived".',
            ),
        ),
        ("finding_set", "finding-id"): (
            {"schema": SCHEMA, "log": LOUD_LOG, "finding": "1", "status": "fixed"},
            rejected("bad-request", 'The field "finding" must be a finding id such as "F-0001".'),
        ),
        ("report", "markdown"): (
            version(LOUDER, log=LOUD_LOG, doc=TWO_HANDLE, format="markdown"),
            report(TWO_HANDLE, TWO_DRAFT, LOUDER, LOUD_LOG, "markdown"),
        ),
        ("report", "argdown-with-no-map"): (
            version(LOUDER, log=LOUD_LOG, doc=TWO_HANDLE, format="argdown"),
            report(TWO_HANDLE, TWO_DRAFT, LOUDER, LOUD_LOG, "argdown"),
        ),
        ("report", "json"): (
            version(LOUDER, log=LOUD_LOG, doc=TWO_HANDLE, format="json", min_severity="note"),
            report(TWO_HANDLE, TWO_DRAFT, LOUDER, LOUD_LOG, "json"),
        ),
        ("report", "obligations"): (
            obligations_request(WORKED_DRAFT, STARTING, doc=WORKED_HANDLE, format="markdown"),
            report(WORKED_HANDLE, WORKED_DRAFT, STARTING, [], "markdown"),
        ),
        ("report", "obligations-json"): (
            obligations_request(WORKED_DRAFT, STARTING, doc=WORKED_HANDLE, format="json"),
            report(WORKED_HANDLE, WORKED_DRAFT, STARTING, [], "json"),
        ),
        ("report", "registers"): (
            version(DECIDING, doc=TWO_HANDLE, format="markdown"),
            report(TWO_HANDLE, TWO_DRAFT, DECIDING, [], "markdown"),
        ),
        ("report", "registers-json"): (
            version(DECIDING, doc=TWO_HANDLE, format="json"),
            report(TWO_HANDLE, TWO_DRAFT, DECIDING, [], "json"),
        ),
        ("report", "no-findings"): (
            version(QUIET, doc=TWO_HANDLE, format="markdown"),
            report(TWO_HANDLE, TWO_DRAFT, QUIET, [], "markdown"),
        ),
        ("report", "lexicon-drops"): (
            version(DROPPING, doc=TWO_HANDLE, format="markdown"),
            report(TWO_HANDLE, TWO_DRAFT, DROPPING, [], "markdown"),
        ),
        ("report", "lexicon-drops-json"): (
            version(DROPPING, doc=TWO_HANDLE, format="json"),
            report(TWO_HANDLE, TWO_DRAFT, DROPPING, [], "json"),
        ),
        ("report", "settings-of-the-owner"): (
            version(SETTINGS, doc=TWO_HANDLE, format="markdown"),
            report(TWO_HANDLE, TWO_DRAFT, SETTINGS, [], "markdown"),
        ),
        ("report", "finding-about-the-document"): (
            {
                "schema": SCHEMA,
                "source": FLAT_SOURCE,
                "blocks": layers(FLAT_SOURCE, FLAT, {})[0],
                "lexicon": NO_CLASS,
                "doc": FLAT_HANDLE,
                "format": "markdown",
            },
            report(FLAT_HANDLE, Draft(FLAT_SOURCE, FLAT, {}), NO_CLASS, [], "markdown"),
        ),
        ("report", "finding-about-the-document-json"): (
            {
                "schema": SCHEMA,
                "source": FLAT_SOURCE,
                "blocks": layers(FLAT_SOURCE, FLAT, {})[0],
                "lexicon": NO_CLASS,
                "doc": FLAT_HANDLE,
                "format": "json",
            },
            report(FLAT_HANDLE, Draft(FLAT_SOURCE, FLAT, {}), NO_CLASS, [], "json"),
        ),
        ("report", "unknown-format"): (
            version(QUIET, doc=TWO_HANDLE, format="html"),
            rejected("bad-request", 'The field "format" must be "markdown", "json" or "argdown".'),
        ),
        ("report", "not-a-handle"): (
            version(QUIET, doc="doc-56f3", format="json"),
            rejected("bad-request", 'The field "doc" must be a handle such as "essay-3f9a@v001".'),
        ),
        ("report", "unknown-severity"): (
            version(QUIET, doc=TWO_HANDLE, format="json", min_severity="ban"),
            rejected("bad-request", 'The field "min_severity" must be "error", "warn" or "note".'),
        ),
        ("words", "letters-digits-and-runs"): (
            {"schema": SCHEMA, "paras": ["p01"]}
            | dict(
                zip(
                    ("blocks", "source"),
                    (layers(MIXED_TOKENS + "\n", [MIXED_TOKENS], {})[0], MIXED_TOKENS + "\n"),
                    strict=True,
                )
            ),
            words(MIXED_TOKENS + "\n", [MIXED_TOKENS], ["p01"]),
        ),
        ("words", "one-paragraph"): (
            version(paras=["p02"]),
            words(TWO_SOURCE, TWO, ["p02"], TWO_SPLITS),
        ),
        ("words", "request-order"): (
            version(paras=["p02", "p01"]),
            words(TWO_SOURCE, TWO, ["p02", "p01"], TWO_SPLITS),
        ),
        ("words", "unknown-paragraph"): (
            version(paras=["p01", "p09"]),
            rejected("unknown-paragraph", no_paragraph),
        ),
        ("words", "no-paragraphs"): (
            version(paras=[]),
            rejected("bad-request", 'The field "paras" must name one paragraph at least.'),
        ),
        ("words", "repeated-paragraph"): (
            version(paras=["p01", "p01"]),
            rejected("bad-request", 'The field "paras[1]" repeats the paragraph "p01".'),
        ),
        ("words", "paragraph-id"): (
            version(paras=["1"]),
            rejected("bad-request", 'The field "paras[0]" must be a paragraph id such as "p01".'),
        ),
        ("words", "other-source"): (
            version(paras=["p01"], source=TWO_SOURCE + "More.\n"),
            rejected("bad-blocks", other_source),
        ),
        ("words", "no-source"): (
            without(version(paras=["p01"]), "source"),
            rejected("bad-request", 'The request has no field "source".'),
        ),
        ("syntax_put", "accepted"): (
            syntax_request(SYNTAX_DRAFT, "p01", "s1", ANNOTATED),
            syntax_put(SYNTAX_DRAFT, "p01", "s1", ANNOTATED),
        ),
        ("syntax_put", "term-by-its-lemma"): (
            syntax_request(TERMS_DRAFT, "p02", "s1", TERMS_ROWS, lexicon=TERMS_LEXICON),
            syntax_put(TERMS_DRAFT, "p02", "s1", TERMS_ROWS, lexicon=TERMS_LEXICON),
        ),
        ("syntax_put", "bare-plural-subject"): (
            syntax_request(PLURALS_DRAFT, "p01", "s1", PLURALS_ROWS, lexicon=STARTING),
            syntax_put(PLURALS_DRAFT, "p01", "s1", PLURALS_ROWS, lexicon=STARTING),
        ),
        ("syntax_put", "range-line-and-comment"): (
            syntax_request(SYNTAX_DRAFT, "p02", "parser", RANGED, SYNTAX_LOG),
            syntax_put(SYNTAX_DRAFT, "p02", "parser", RANGED, SYNTAX_LOG),
        ),
        ("syntax_put", "warnings-and-notes"): (
            syntax_request(SYNTAX_DRAFT, "p01", "s1", REMARKED, SYNTAX_LOG),
            syntax_put(SYNTAX_DRAFT, "p01", "s1", REMARKED, SYNTAX_LOG),
        ),
        ("syntax_put", "the-same-annotation-again"): (
            syntax_request(SYNTAX_DRAFT, "p01", "s1", REMARKED, REMARKED_LOG),
            syntax_put(SYNTAX_DRAFT, "p01", "s1", REMARKED, REMARKED_LOG),
        ),
        ("syntax_put", "another-reader"): (
            syntax_request(SYNTAX_DRAFT, "p01", "s2", REMARKED, REMARKED_LOG),
            syntax_put(SYNTAX_DRAFT, "p01", "s2", REMARKED, REMARKED_LOG),
        ),
        ("syntax_put", "forms-are-not-the-words"): (
            syntax_request(SYNTAX_DRAFT, "p02", "s1", UNSPLIT, SYNTAX_LOG),
            syntax_put(SYNTAX_DRAFT, "p02", "s1", UNSPLIT, SYNTAX_LOG),
        ),
        ("syntax_put", "no-tree-and-unknown-labels"): (
            syntax_request(SYNTAX_DRAFT, "p01", "s1", NO_TREE),
            syntax_put(SYNTAX_DRAFT, "p01", "s1", NO_TREE),
        ),
        ("syntax_put", "alternatives-that-give-no-tree"): (
            syntax_request(DAILY_DRAFT, "p01", "s1", NO_TREE_ALTS),
            syntax_put(DAILY_DRAFT, "p01", "s1", NO_TREE_ALTS),
        ),
        ("syntax_put", "live-alternative"): (
            syntax_request(DAILY_DRAFT, "p01", "s1", daily_rows("Alt=5:advmod:live")),
            syntax_put(DAILY_DRAFT, "p01", "s1", daily_rows("Alt=5:advmod:live")),
        ),
        ("syntax_put", "more-errors-than-the-limit"): (
            syntax_request(MANY_DRAFT, "p01", "s1", ""),
            syntax_put(MANY_DRAFT, "p01", "s1", ""),
        ),
        ("syntax_put", "not-conllu"): (
            syntax_request(SYNTAX_DRAFT, "p01", "s1", NOT_CONLLU),
            bad_conllu(NOT_CONLLU),
        ),
        ("syntax_put", "more-lines-with-a-fault-than-the-limit"): (
            syntax_request(SYNTAX_DRAFT, "p01", "s1", SPACED),
            bad_conllu(SPACED),
        ),
        ("syntax_put", "unknown-paragraph"): (
            syntax_request(SYNTAX_DRAFT, "p09", "s1", ANNOTATED),
            rejected("unknown-paragraph", no_paragraph),
        ),
        ("syntax_put", "paragraph-with-no-word"): (
            syntax_request(NO_WORDS_DRAFT, "p02", "s1", ""),
            rejected(
                "no-words", 'The paragraph "p02" has no word, so it has no syntax annotation.'
            ),
        ),
        ("syntax_put", "reader-name"): (
            syntax_request(SYNTAX_DRAFT, "p01", "Reader 1", ANNOTATED),
            rejected(
                "bad-request",
                'The field "reader" must be the name of a reader: lower-case letters, digits '
                'and hyphens, with a letter first, such as "b1", and not the word "intent".',
            ),
        ),
        ("syntax_put", "no-annotation"): (
            without(syntax_request(SYNTAX_DRAFT, "p01", "s1", ANNOTATED), "conllu"),
            rejected("bad-request", 'The request has no field "conllu".'),
        ),
        ("syntax_put", "paragraph-id"): (
            syntax_request(SYNTAX_DRAFT, "first", "s1", ANNOTATED),
            rejected("bad-request", 'The field "para" must be a paragraph id such as "p01".'),
        ),
        ("syntax_put", "obligations-of-the-annotation"): (
            syntax_request(CLAUSES_DRAFT, "p01", "s1", clause_rows("PRON"), lexicon=STARTING),
            syntax_put(CLAUSES_DRAFT, "p01", "s1", clause_rows("PRON"), lexicon=STARTING),
        ),
        ("syntax_put", "annotation-that-is-not-in-force"): (
            syntax_request(
                CLAUSES_DRAFT,
                "p01",
                "s1",
                clause_rows("PRON"),
                lexicon=STARTING,
                annotations={"parser": {"p01": clause_rows("SCONJ")}, "t1": {"p01": ""}},
            ),
            syntax_put(
                CLAUSES_DRAFT,
                "p01",
                "s1",
                clause_rows("PRON"),
                lexicon=STARTING,
                annotations={"parser": {"p01": clause_rows("SCONJ")}, "t1": {"p01": ""}},
            ),
        ),
        ("syntax_put", "annotation-of-an-earlier-reader-that-is-stale"): (
            syntax_request(
                CLAUSES_DRAFT,
                "p01",
                "s1",
                clause_rows("SCONJ"),
                lexicon=STARTING,
                annotations={"parser": {"p01": ANNOTATED}, "s1": {"p01": clause_rows("PRON")}},
            ),
            syntax_put(
                CLAUSES_DRAFT,
                "p01",
                "s1",
                clause_rows("SCONJ"),
                lexicon=STARTING,
                annotations={"parser": {"p01": ANNOTATED}, "s1": {"p01": clause_rows("PRON")}},
            ),
        ),
        ("syntax_put", "no-lexicon"): (
            without(syntax_request(SYNTAX_DRAFT, "p01", "s1", ANNOTATED), "lexicon"),
            rejected("bad-request", 'The request has no field "lexicon".'),
        ),
        ("style_check", "readings"): (
            style_base | {"readings": both_readings},
            style_check(
                UPTAKE_DRAFT.source, UPTAKE, obvious, UPTAKE_SPLITS, readings=both_readings
            ),
        ),
        ("style_check", "reading-of-the-author-only"): (
            style_base | {"readings": {"a1": uptake["reading"]}},
            style_check(
                UPTAKE_DRAFT.source,
                UPTAKE,
                obvious,
                UPTAKE_SPLITS,
                readings={"a1": uptake["reading"]},
            ),
        ),
        ("style_check", "two-fresh-readers"): (
            style_base | {"readings": fresh_readings},
            style_check(
                UPTAKE_DRAFT.source, UPTAKE, obvious, UPTAKE_SPLITS, readings=fresh_readings
            ),
        ),
        ("style_check", "reading-of-one-paragraph"): (
            style_base | {"readings": {"b1": part_readings["b1"]}},
            style_check(
                UPTAKE_DRAFT.source,
                UPTAKE,
                obvious,
                UPTAKE_SPLITS,
                readings={"b1": part_readings["b1"]},
            ),
        ),
        ("style_check", "reading-with-a-fault-of-its-form"): (
            style_base | {"readings": damaged_readings},
            style_check(
                UPTAKE_DRAFT.source, UPTAKE, obvious, UPTAKE_SPLITS, readings=damaged_readings
            ),
        ),
        ("style_check", "stale-reading"): (
            style_base | {"readings": {"a1": uptake_stale}},
            style_check(
                UPTAKE_DRAFT.source,
                UPTAKE,
                obvious,
                UPTAKE_SPLITS,
                readings={"a1": uptake_stale},
            ),
        ),
        ("style_check", "readings-and-one-pack"): (
            style_base | {"readings": both_readings, "packs": ["format"], "paras": ["p02"]},
            style_check(
                UPTAKE_DRAFT.source,
                UPTAKE,
                obvious,
                UPTAKE_SPLITS,
                packs=["format"],
                only=["p02"],
                readings=both_readings,
            ),
        ),
        ("style_check", "reading-of-another-reader"): (
            style_base | {"readings": {"b2": uptake["reading"]}},
            rejected(
                "other-reader",
                'The record at "readings.b2" is the reading of the reader "a1". The name of a '
                "reading is the name of its reader.",
            ),
        ),
        ("style_check", "readings-that-are-no-object"): (
            style_base | {"readings": []},
            rejected("bad-request", 'The field "readings" must be an object.'),
        ),
        ("report", "rules-that-a-reading-refines"): (
            uptake_request(both_readings, format="markdown", lexicon=obvious),
            report(
                UPTAKE_VERSION.handle, UPTAKE_DRAFT, obvious, [], "markdown", readings=both_readings
            ),
        ),
        ("report", "rules-that-a-reading-refines-json"): (
            uptake_request(fresh_readings, format="json", lexicon=obvious),
            report(
                UPTAKE_VERSION.handle, UPTAKE_DRAFT, obvious, [], "json", readings=fresh_readings
            ),
        ),
        ("report", "waiver-of-a-rule-that-a-reading-refines"): (
            {
                "schema": SCHEMA,
                "doc": f"doc-{sha(waived_question.source)[:4]}@v001",
                "source": waived_question.source,
                "blocks": layers(waived_question.source, UPTAKE, UPTAKE_SPLITS)[0],
                "lexicon": obvious,
                "readings": fresh_readings,
                "format": "markdown",
            },
            report(
                f"doc-{sha(waived_question.source)[:4]}@v001",
                waived_question,
                obvious,
                [],
                "markdown",
                readings=fresh_readings,
            ),
        ),
        ("doc_status", "rules-that-a-reading-refines"): (
            uptake_request(both_readings) | {"lexicon": obvious},
            doc_status(UPTAKE_VERSION.handle, UPTAKE_DRAFT, obvious, [], readings=both_readings),
        ),
        ("doc_revise", "rules-that-a-reading-refines"): (
            uptake_revision(UPTAKE, both_readings) | {"lexicon": obvious},
            doc_revise(
                UPTAKE_VERSION,
                UPTAKE_DRAFT.source,
                UPTAKE,
                obvious,
                splits=UPTAKE_SPLITS,
                readings=both_readings,
            ),
        ),
        ("doc_revise", "rules-that-a-reading-refines-in-a-changed-paragraph"): (
            uptake_revision(UPTAKE_CHANGED, both_readings) | {"lexicon": obvious},
            doc_revise(
                UPTAKE_VERSION,
                "\n\n".join(UPTAKE_CHANGED) + "\n",
                UPTAKE_CHANGED,
                obvious,
                splits=UPTAKE_SPLITS,
                readings=both_readings,
            ),
        ),
        ("doc_revise", "readings-of-the-version-before"): (
            uptake_revision(UPTAKE_CHANGED, uptake_readings),
            doc_revise(
                UPTAKE_VERSION,
                "\n\n".join(UPTAKE_CHANGED) + "\n",
                UPTAKE_CHANGED,
                STARTING,
                splits=UPTAKE_SPLITS,
                readings=uptake_readings,
            ),
        ),
        ("doc_revise", "reading-of-a-removed-paragraph"): (
            uptake_revision(UPTAKE_SHORTER, uptake_readings),
            doc_revise(
                UPTAKE_VERSION,
                UPTAKE_SHORTER[0] + "\n",
                UPTAKE_SHORTER,
                STARTING,
                readings=uptake_readings,
            ),
        ),
        ("doc_revise", "intent-sheet-of-the-version-before"): (
            uptake_revision(UPTAKE_CHANGED, {}) | {"intent": uptake_sheet},
            doc_revise(
                UPTAKE_VERSION,
                "\n\n".join(UPTAKE_CHANGED) + "\n",
                UPTAKE_CHANGED,
                STARTING,
                splits=UPTAKE_SPLITS,
                sheet=uptake_sheet,
            ),
        ),
        ("doc_revise", "intent-sheet-and-a-removed-paragraph"): (
            uptake_revision(UPTAKE_SHORTER, {}) | {"intent": uptake_sheet},
            doc_revise(
                UPTAKE_VERSION,
                UPTAKE_SHORTER[0] + "\n",
                UPTAKE_SHORTER,
                STARTING,
                sheet=uptake_sheet,
            ),
        ),
        ("doc_revise", "intent-sheet-with-the-same-text"): (
            uptake_revision(UPTAKE, {}) | {"intent": uptake_sheet},
            doc_revise(
                UPTAKE_VERSION,
                UPTAKE_DRAFT.source,
                UPTAKE,
                STARTING,
                splits=UPTAKE_SPLITS,
                sheet=uptake_sheet,
            ),
        ),
        ("doc_revise", "intent-that-is-no-record"): (
            uptake_revision(UPTAKE, {}) | {"intent": {"schema": SCHEMA}},
            rejected("bad-request", 'The record at "intent" has no part "claims".'),
        ),
        ("doc_status", "intent-sheet"): (
            uptake_request({}) | {"intent": uptake_sheet},
            doc_status(UPTAKE_VERSION.handle, UPTAKE_DRAFT, STARTING, [], sheet=uptake_sheet),
        ),
        ("doc_status", "stale-intent-sheet"): (
            uptake_request({}) | {"intent": stale_sheet},
            doc_status(UPTAKE_VERSION.handle, UPTAKE_DRAFT, STARTING, [], sheet=stale_sheet),
        ),
        ("report", "intent-sheet"): (
            uptake_request({}, format="markdown", intent=uptake_sheet),
            report(
                UPTAKE_VERSION.handle, UPTAKE_DRAFT, STARTING, [], "markdown", sheet=uptake_sheet
            ),
        ),
        ("report", "stale-intent-sheet-json"): (
            uptake_request({}, format="json", intent=stale_sheet),
            report(UPTAKE_VERSION.handle, UPTAKE_DRAFT, STARTING, [], "json", sheet=stale_sheet),
        ),
        ("doc_revise", "reading-of-another-reader"): (
            uptake_revision(UPTAKE_CHANGED, {"b2": uptake["reading"]}),
            rejected(
                "other-reader",
                'The record at "readings.b2" is the reading of the reader "a1". The name of a '
                "reading is the name of its reader.",
            ),
        ),
        ("doc_revise", "reading-with-a-name-that-is-no-reader"): (
            uptake_revision(UPTAKE_CHANGED, {"B 1": uptake["reading"]}),
            rejected(
                "bad-request",
                'The field "readings" has the name "B 1", which is not the name of a reader: '
                'lower-case letters, digits and hyphens, with a letter first, such as "b1", and '
                'not the word "intent".',
            ),
        ),
        ("doc_status", "readings"): (
            uptake_request(two_readings),
            doc_status(UPTAKE_VERSION.handle, UPTAKE_DRAFT, STARTING, [], readings=two_readings),
        ),
        ("doc_status", "stale-reading"): (
            uptake_request({"a1": uptake_stale}),
            doc_status(
                UPTAKE_VERSION.handle, UPTAKE_DRAFT, STARTING, [], readings={"a1": uptake_stale}
            ),
        ),
        ("doc_status", "reading-that-answers-each-obligation"): (
            uptake_request({"a1": uptake["reading"]}),
            doc_status(
                UPTAKE_VERSION.handle,
                UPTAKE_DRAFT,
                STARTING,
                [],
                readings={"a1": uptake["reading"]},
            ),
        ),
        ("doc_status", "reading-of-another-reader"): (
            uptake_request({"b2": uptake["reading"]}),
            rejected(
                "other-reader",
                'The record at "readings.b2" is the reading of the reader "a1". The name of a '
                "reading is the name of its reader.",
            ),
        ),
        ("report", "readings"): (
            uptake_request(two_readings, format="markdown"),
            report(
                UPTAKE_VERSION.handle, UPTAKE_DRAFT, STARTING, [], "markdown", readings=two_readings
            ),
        ),
        ("report", "readings-argdown"): (
            uptake_request(two_readings, format="argdown"),
            report(
                UPTAKE_VERSION.handle,
                UPTAKE_DRAFT,
                STARTING,
                [],
                "argdown",
                readings=two_readings,
            ),
        ),
        ("report", "argdown"): (
            readers_request(WORKED_DRAFT, STARTING, attacked, doc=WORKED_HANDLE, format="argdown"),
            report(WORKED_HANDLE, WORKED_DRAFT, STARTING, [], "argdown", readings=attacked),
        ),
        ("report", "readings-json"): (
            uptake_request(two_readings, format="json"),
            report(
                UPTAKE_VERSION.handle, UPTAKE_DRAFT, STARTING, [], "json", readings=two_readings
            ),
        ),
        ("report", "stale-reading"): (
            uptake_request({"a1": uptake_stale}, format="markdown"),
            report(
                UPTAKE_VERSION.handle,
                UPTAKE_DRAFT,
                STARTING,
                [],
                "markdown",
                readings={"a1": uptake_stale},
            ),
        ),
        ("report", "reading-and-syntax"): (
            {
                "schema": SCHEMA,
                "doc": CLAUSES_VERSION.handle,
                "source": CLAUSES_DRAFT.source,
                "blocks": CLAUSES_VERSION.record,
                "lexicon": STARTING,
                "format": "markdown",
                "syntax": clause_layer,
                "readings": {"b1": clause_gap},
            },
            report(
                CLAUSES_VERSION.handle,
                CLAUSES_DRAFT,
                STARTING,
                [],
                "markdown",
                annotations=clause_layer,
                readings={"b1": clause_gap},
            ),
        ),
        ("report", "reading-that-is-no-record"): (
            uptake_request({"b1": {"reader": B1}}, format="markdown"),
            rejected("bad-request", 'The value at "readings.b1" has no field "schema".'),
        ),
        ("reading_put", "whole-reading"): (
            reading_request(WORKED_DRAFT, STARTING, WORKED_READING),
            whole,
        ),
        ("reading_put", "same-sections-again"): (
            reading_request(WORKED_DRAFT, STARTING, WORKED_READING, stored=whole["reading"]),
            reading_put(WORKED_DRAFT, STARTING, WORKED_READING, stored=whole["reading"]),
        ),
        ("reading_put", "values-that-are-absent"): (
            reading_request(WORKED_DRAFT, STARTING, WORKED_WITH_ABSENT),
            reading_put(WORKED_DRAFT, STARTING, WORKED_WITH_ABSENT),
        ),
        ("reading_put", "units-first"): (
            reading_request(WORKED_DRAFT, STARTING, {"reader": B1, "units": WORKED_UNITS}),
            units_first,
        ),
        ("reading_put", "answers-after-units"): (
            reading_request(
                WORKED_DRAFT,
                STARTING,
                {"reader": B1, "answers": WORKED_ANSWERS},
                stored=units_first["reading"],
            ),
            reading_put(
                WORKED_DRAFT,
                STARTING,
                {"reader": B1, "answers": WORKED_ANSWERS},
                stored=units_first["reading"],
            ),
        ),
        ("reading_put", "reason-for-no-answer"): (
            reading_request(WORKED_DRAFT, STARTING, no_answer, stored=whole["reading"]),
            reading_put(WORKED_DRAFT, STARTING, no_answer, stored=whole["reading"]),
        ),
        ("reading_put", "remove-items"): (
            reading_request(WORKED_DRAFT, STARTING, removing, stored=whole["reading"]),
            reading_put(WORKED_DRAFT, STARTING, removing, stored=whole["reading"]),
        ),
        ("reading_put", "remove-answers-of-the-later-kinds"): (
            reading_request(
                WORKED_DRAFT,
                STARTING,
                {"reader": B1, "remove": ["O:p01:SCOPE:6", "O:p01:QUANT:12"]},
                stored=whole["reading"],
            ),
            reading_put(
                WORKED_DRAFT,
                STARTING,
                {"reader": B1, "remove": ["O:p01:SCOPE:6", "O:p01:QUANT:12"]},
                stored=whole["reading"],
            ),
        ),
        ("reading_put", "each-form-of-answer"): (
            reading_request(UPTAKE_DRAFT, STARTING, UPTAKE_READING),
            uptake,
        ),
        ("reading_put", "stale-paragraph"): (
            reading_request(UPTAKE_DRAFT, STARTING, only_reader, stored=uptake_stale),
            reading_put(UPTAKE_DRAFT, STARTING, only_reader, stored=uptake_stale),
        ),
        ("reading_put", "clauses"): (
            reading_request(CLAUSES_DRAFT, STARTING, clause_units, annotations=clause_layer),
            reading_put(CLAUSES_DRAFT, STARTING, clause_units, annotations=clause_layer),
        ),
        ("reading_put", "more-open-than-the-limit"): (
            reading_request(OPEN_MANY_DRAFT, STARTING, one_unit),
            reading_put(OPEN_MANY_DRAFT, STARTING, one_unit),
        ),
        ("reading_put", "reading-of-one-paragraph"): (
            reading_request(UPTAKE_DRAFT, STARTING, second_only),
            reading_put(UPTAKE_DRAFT, STARTING, second_only),
        ),
        ("reading_put", "no-unit-and-no-answer"): (
            reading_request(UPTAKE_DRAFT, STARTING, chains_only),
            reading_put(UPTAKE_DRAFT, STARTING, chains_only),
        ),
        ("reading_put", "answer-to-no-obligation"): (
            reading_request(WORKED_DRAFT, STARTING, to_nothing, stored=whole["reading"], log=[]),
            warned,
        ),
        ("reading_put", "answer-to-no-obligation-again"): (
            reading_request(
                WORKED_DRAFT, STARTING, to_nothing, stored=warned["reading"], log=warned["append"]
            ),
            reading_put(
                WORKED_DRAFT, STARTING, to_nothing, stored=warned["reading"], log=warned["append"]
            ),
        ),
        ("reading_put", "name-of-no-unit"): (
            reading_request(WORKED_DRAFT, STARTING, dangling),
            reading_put(WORKED_DRAFT, STARTING, dangling),
        ),
        ("reading_put", "ids-and-spans"): (
            reading_request(WORKED_DRAFT, STARTING, misplaced),
            reading_put(WORKED_DRAFT, STARTING, misplaced),
        ),
        ("reading_put", "context-of-no-supposition"): (
            reading_request(WORKED_DRAFT, STARTING, in_context),
            reading_put(WORKED_DRAFT, STARTING, in_context),
        ),
        ("reading_put", "fresh-reader-that-saw-more"): (
            reading_request(WORKED_DRAFT, STARTING, {"reader": saw_more}),
            reading_put(WORKED_DRAFT, STARTING, {"reader": saw_more}),
        ),
        ("reading_put", "units-that-overlap"): (
            reading_request(WORKED_DRAFT, STARTING, overlapping),
            reading_put(WORKED_DRAFT, STARTING, overlapping),
        ),
        ("reading_put", "antecedent-after-its-word"): (
            reading_request(WORKED_DRAFT, STARTING, late, stored=whole["reading"]),
            reading_put(WORKED_DRAFT, STARTING, late, stored=whole["reading"]),
        ),
        ("reading_put", "more-errors-than-the-limit"): (
            reading_request(WORKED_DRAFT, STARTING, many_faults),
            reading_put(WORKED_DRAFT, STARTING, many_faults),
        ),
        ("reading_put", "other-reader"): (
            reading_request(WORKED_DRAFT, STARTING, {"reader": b2}, stored=whole["reading"]),
            rejected(
                "other-reader",
                'The stored reading is the reading of the reader "b1", and the request is for '
                'the reader "b2". Give the stored reading of the same reader, or no stored '
                "reading.",
            ),
        ),
        ("reading_put", "remove-that-is-no-id"): (
            reading_request(WORKED_DRAFT, STARTING, {"reader": B1, "remove": ["u1", "the unit"]}),
            rejected(
                "bad-request",
                'The field "remove[1]" must be the id of a chain, of a unit or of an item of the '
                'map, or the id of an obligation, such as "O:p01:REF:21".',
            ),
        ),
        ("reading_put", "no-reader"): (
            reading_request(WORKED_DRAFT, STARTING, {"units": WORKED_UNITS}),
            rejected("bad-request", 'The request has no field "reader".'),
        ),
        ("reading_put", "modal-words-and-quantifiers"): (
            reading_request(MODAL_DRAFT, STARTING, MODAL_READING),
            reading_put(MODAL_DRAFT, STARTING, MODAL_READING),
        ),
        ("reading_put", "modality-of-no-list"): (
            reading_request(
                MODAL_DRAFT,
                STARTING,
                {"reader": B1, "answers": {"O:p01:MODAL:3": {"modality": "moral"}}},
            ),
            rejected(
                "bad-request",
                'The field "answers.O:p01:MODAL:3.modality" must be "epistemic", "deontic", '
                '"alethic", "ability" or "other".',
            ),
        ),
        ("reading_put", "quantifier-with-no-domain"): (
            reading_request(
                MODAL_DRAFT,
                STARTING,
                {"reader": B1, "answers": {"O:p01:QUANT:0": {"force": "some", "domain": " "}}},
            ),
            rejected(
                "bad-request",
                'The field "answers.O:p01:QUANT:0.domain" must say in some words which things '
                "the word speaks of.",
            ),
        ),
        ("reading_put", "force-of-no-list"): (
            reading_request(
                MODAL_DRAFT,
                STARTING,
                {"reader": B1, "answers": {"O:p01:QUANT:0": {"force": "none", "domain": "rules"}}},
            ),
            rejected(
                "bad-request",
                'The field "answers.O:p01:QUANT:0.force" must be "all", "most", "typical", "some" '
                'or "kind".',
            ),
        ),
        ("reading_put", "senses-of-a-term"): (
            reading_request(TERMS_DRAFT, SENSES_LEXICON, SENSES_READING),
            reading_put(TERMS_DRAFT, SENSES_LEXICON, SENSES_READING),
        ),
        ("reading_put", "sense-that-the-term-does-not-have"): (
            reading_request(
                TERMS_DRAFT,
                SENSES_LEXICON,
                SENSES_READING
                | {
                    "answers": {
                        "O:p01:TERM:0": {
                            "type": "sense",
                            "sense": "global",
                            "alts": [{"type": "sense", "sense": "local", "status": "live"}],
                        },
                        "O:p03:TERM:6": {"type": "sense", "sense": "strong"},
                    }
                },
            ),
            reading_put(
                TERMS_DRAFT,
                SENSES_LEXICON,
                SENSES_READING
                | {
                    "answers": {
                        "O:p01:TERM:0": {
                            "type": "sense",
                            "sense": "global",
                            "alts": [{"type": "sense", "sense": "local", "status": "live"}],
                        },
                        "O:p03:TERM:6": {"type": "sense", "sense": "strong"},
                    }
                },
            ),
        ),
        ("reading_put", "sense-that-is-no-id"): (
            reading_request(
                TERMS_DRAFT,
                SENSES_LEXICON,
                {"reader": B1, "answers": {"O:p01:TERM:0": {"type": "sense", "sense": "Strong"}}},
            ),
            rejected(
                "bad-request",
                'The field "answers.O:p01:TERM:0.sense" must be the id of a sense: lower-case '
                'letters, digits and hyphens, with a letter first, such as "sense-1".',
            ),
        ),
        ("reading_put", "technical-terms"): (
            reading_request(TERMS_DRAFT, TERMS_LEXICON, TERMS_READING),
            reading_put(TERMS_DRAFT, TERMS_LEXICON, TERMS_READING),
        ),
        ("reading_put", "term-defined-by-no-unit"): (
            reading_request(
                TERMS_DRAFT,
                TERMS_LEXICON,
                TERMS_READING | {"answers": {"O:p01:TERM:0": {"type": "defined", "unit": "u9"}}},
            ),
            reading_put(
                TERMS_DRAFT,
                TERMS_LEXICON,
                TERMS_READING | {"answers": {"O:p01:TERM:0": {"type": "defined", "unit": "u9"}}},
            ),
        ),
        ("reading_put", "term-with-a-type-of-no-list"): (
            reading_request(
                TERMS_DRAFT,
                TERMS_LEXICON,
                {"reader": B1, "answers": {"O:p01:TERM:0": {"type": "common"}}},
            ),
            rejected(
                "bad-request",
                'The field "answers.O:p01:TERM:0.type" must be "defined", "background" or "sense".',
            ),
        ),
        ("report", "technical-terms"): (
            obligations_request(
                TERMS_DRAFT,
                TERMS_LEXICON,
                doc=TERMS_HANDLE,
                format="markdown",
                readings={"b1": reading_put(TERMS_DRAFT, TERMS_LEXICON, TERMS_READING)["reading"]},
            ),
            report(
                TERMS_HANDLE,
                TERMS_DRAFT,
                TERMS_LEXICON,
                [],
                "markdown",
                readings={"b1": reading_put(TERMS_DRAFT, TERMS_LEXICON, TERMS_READING)["reading"]},
            ),
        ),
        ("reading_put", "denials"): (
            reading_request(DENIALS_DRAFT, STARTING, DENIALS_READING),
            reading_put(DENIALS_DRAFT, STARTING, DENIALS_READING),
        ),
        ("reading_put", "denial-of-the-claim-of-no-unit"): (
            reading_request(
                DENIALS_DRAFT,
                STARTING,
                DENIALS_READING | {"answers": {"O:p01:NEGC:11": {"claim": "u9"}}},
            ),
            reading_put(
                DENIALS_DRAFT,
                STARTING,
                DENIALS_READING | {"answers": {"O:p01:NEGC:11": {"claim": "u9"}}},
            ),
        ),
        ("reading_put", "denial-with-no-claim"): (
            reading_request(
                DENIALS_DRAFT, STARTING, {"reader": B1, "answers": {"O:p01:NEGC:11": {}}}
            ),
            rejected("bad-request", 'The value at "answers.O:p01:NEGC:11" has no field "claim".'),
        ),
        ("report", "denials"): (
            obligations_request(
                DENIALS_DRAFT,
                STARTING,
                doc=DENIALS_HANDLE,
                format="markdown",
                readings={"b1": reading_put(DENIALS_DRAFT, STARTING, DENIALS_READING)["reading"]},
            ),
            report(
                DENIALS_HANDLE,
                DENIALS_DRAFT,
                STARTING,
                [],
                "markdown",
                readings={"b1": reading_put(DENIALS_DRAFT, STARTING, DENIALS_READING)["reading"]},
            ),
        ),
        **denial_cases(),
        **range_cases(),
        **example_cases(),
        **comparison_cases(),
        **definite_cases(),
        **quotation_cases(),
        **source_text_cases(),
        **attachment_cases(),
        **parser_cases(),
        **link_cases(),
        **form_cases(),
        **form_fault_cases(),
        **unit_rule_cases(),
        **estimate_cases(),
        **actor_cases(),
        **label_rule_cases(),
        ("reading_put", "order-that-names-no-item"): (
            reading_request(WORKED_DRAFT, STARTING, no_item, stored=whole["reading"]),
            reading_put(WORKED_DRAFT, STARTING, no_item, stored=whole["reading"]),
        ),
        ("reading_put", "order-of-one-item"): (
            reading_request(
                WORKED_DRAFT, STARTING, {"reader": B1, "answers": {"O:p01:SCOPE:0": {"order": [3]}}}
            ),
            rejected(
                "bad-request",
                'The field "answers.O:p01:SCOPE:0.order" must name two scope-bearing items or '
                "more by their first words, each one time.",
            ),
        ),
        ("reading_put", "order-with-an-item-two-times"): (
            reading_request(
                WORKED_DRAFT,
                STARTING,
                {"reader": B1, "answers": {"O:p01:SCOPE:0": {"order": [0, 3, 0]}}},
            ),
            rejected(
                "bad-request",
                'The field "answers.O:p01:SCOPE:0.order" must name two scope-bearing items or '
                "more by their first words, each one time.",
            ),
        ),
        ("report", "orders-of-scope"): (
            obligations_request(
                WORKED_DRAFT,
                STARTING,
                doc=WORKED_HANDLE,
                format="markdown",
                readings=scope_readings,
            ),
            report(WORKED_HANDLE, WORKED_DRAFT, STARTING, [], "markdown", readings=scope_readings),
        ),
        ("reading_put", "no-lexicon"): (
            reading_request(WORKED_DRAFT, None, WORKED_READING),
            rejected("bad-request", 'The request has no field "lexicon".'),
        ),
        ("reading_put", "unit-of-no-force"): (
            reading_request(
                WORKED_DRAFT,
                STARTING,
                {"reader": B1, "units": [unit_at("u1", 0, 5, force="claim")]},
            ),
            rejected("bad-request", f'The field "units[0].force" must be {FORCE_NAMES}.'),
        ),
        ("reading_put", "stored-reading-with-no-stamps"): (
            reading_request(
                WORKED_DRAFT, STARTING, {"reader": B1}, stored=without(whole["reading"], "paras")
            ),
            rejected("bad-request", 'The value at "reading" has no field "paras".'),
        ),
        ("blind_packet", "new-reader"): (
            packet_request(UPTAKE_DRAFT, STARTING),
            blind_packet(UPTAKE_DRAFT, STARTING),
        ),
        ("blind_packet", "markdown-and-a-comment"): (
            packet_request(PACKET_DRAFT, STARTING),
            blind_packet(PACKET_DRAFT, STARTING),
        ),
        ("blind_packet", "paragraphs-of-the-request"): (
            packet_request(PACKET_DRAFT, STARTING, paras=["p03", "p02"]),
            blind_packet(PACKET_DRAFT, STARTING, paras=["p03", "p02"]),
        ),
        ("blind_packet", "level-syntax"): (
            packet_request(
                PACKET_DRAFT, STARTING, level="syntax", syntax=PACKET_LAYER, paras=["p02", "p03"]
            ),
            blind_packet(
                PACKET_DRAFT,
                STARTING,
                level="syntax",
                annotations=PACKET_LAYER,
                paras=["p02", "p03"],
            ),
        ),
        ("blind_packet", "annotations-at-the-level-words"): (
            packet_request(PACKET_DRAFT, STARTING, syntax=PACKET_LAYER, paras=["p02"]),
            blind_packet(PACKET_DRAFT, STARTING, annotations=PACKET_LAYER, paras=["p02"]),
        ),
        ("blind_packet", "range-line"): (
            packet_request(SYNTAX_DRAFT, STARTING, level="syntax", syntax=SYNTAX_STORED),
            blind_packet(SYNTAX_DRAFT, STARTING, level="syntax", annotations=SYNTAX_STORED),
        ),
        ("blind_packet", "readers-of-the-version"): (
            packet_request(
                UPTAKE_DRAFT,
                STARTING,
                readers=PACKET_READERS,
                syntax={"b2": {"p01": "no annotation"}},
            ),
            blind_packet(
                UPTAKE_DRAFT,
                STARTING,
                readers=PACKET_READERS,
                annotations={"b2": {"p01": "no annotation"}},
            ),
        ),
        ("blind_packet", "one-more-packet"): (
            packet_request(
                PACKET_DRAFT,
                STARTING,
                level="syntax",
                syntax=PACKET_LAYER,
                readers=PACKET_READERS,
                reader="b1",
                paras=["p04"],
            ),
            blind_packet(
                PACKET_DRAFT,
                STARTING,
                level="syntax",
                annotations=PACKET_LAYER,
                readers=PACKET_READERS,
                reader="b1",
                paras=["p04"],
            ),
        ),
        ("blind_packet", "terms-of-a-later-paragraph"): (
            packet_request(
                TERMS_DRAFT, TERMS_LEXICON, readers=PACKET_READERS, reader="b1", paras=["p03"]
            ),
            blind_packet(
                TERMS_DRAFT, TERMS_LEXICON, readers=PACKET_READERS, reader="b1", paras=["p03"]
            ),
        ),
        ("blind_packet", "one-more-packet-with-a-gap"): (
            packet_request(
                PACKET_DRAFT, STARTING, readers=PACKET_READERS, reader="b1", paras=["p04", "p02"]
            ),
            blind_packet(
                PACKET_DRAFT, STARTING, readers=PACKET_READERS, reader="b1", paras=["p04", "p02"]
            ),
        ),
        ("blind_packet", "packet-for-the-author"): (
            packet_request(UPTAKE_DRAFT, STARTING, readers=PACKET_READERS, reader="a1"),
            blind_packet(UPTAKE_DRAFT, STARTING, readers=PACKET_READERS, reader="a1"),
        ),
        ("blind_packet", "first-paragraphs-of-a-long-document"): (
            packet_request(LONG_PARAS_DRAFT, STARTING),
            blind_packet(LONG_PARAS_DRAFT, STARTING),
        ),
        ("blind_packet", "paragraph-with-no-word"): (
            packet_request(NO_WORDS_DRAFT, STARTING, level="syntax"),
            blind_packet(NO_WORDS_DRAFT, STARTING, level="syntax"),
        ),
        ("blind_packet", "unknown-reader"): (
            packet_request(UPTAKE_DRAFT, STARTING, readers=PACKET_READERS, reader="b7"),
            rejected(
                "unknown-reader",
                'There is no reader "b7" with a reading of this version. The readers with a '
                'reading are: a1, b1. A request with no field "reader" gets the packet of a new '
                "reader.",
            ),
        ),
        ("blind_packet", "reader-of-a-version-with-no-reading"): (
            packet_request(UPTAKE_DRAFT, STARTING, reader="b1"),
            rejected(
                "unknown-reader",
                'There is no reader "b1" with a reading of this version. No reader has a '
                'reading. A request with no field "reader" gets the packet of a new reader.',
            ),
        ),
        ("blind_packet", "record-of-another-reader"): (
            packet_request(UPTAKE_DRAFT, STARTING, readers={"b2": B1}),
            rejected(
                "other-reader",
                'The record at "readers.b2" is the record of the reader "b1". The name of a '
                "record is the name of its reader.",
            ),
        ),
        ("blind_packet", "unknown-paragraph"): (
            packet_request(UPTAKE_DRAFT, STARTING, paras=["p03"]),
            rejected(
                "unknown-paragraph", 'There is no paragraph "p03". The paragraphs are: p01, p02.'
            ),
        ),
        ("blind_packet", "no-level"): (
            without(packet_request(UPTAKE_DRAFT, STARTING), "level"),
            rejected("bad-request", 'The request has no field "level".'),
        ),
        ("blind_packet", "level-of-no-list"): (
            packet_request(UPTAKE_DRAFT, STARTING, level="rows"),
            rejected("bad-request", 'The field "level" must be "words" or "syntax".'),
        ),
        ("blind_packet", "request-with-readings"): (
            packet_request(UPTAKE_DRAFT, STARTING, readings={"a1": uptake["reading"]}),
            rejected(
                "bad-request",
                'The request has the unknown field "readings". The fields of this subcommand '
                'are: "lexicon", "syntax", "readers", "paras", "level", "reader", "source", '
                '"blocks".',
            ),
        ),
        ("blind_packet", "record-with-no-role"): (
            packet_request(UPTAKE_DRAFT, STARTING, readers={"b1": without(B1, "role")}),
            rejected("bad-request", 'The value at "readers.b1" has no field "role".'),
        ),
        ("intent_put", "whole-sheet"): (
            intent_request(WORKED_DRAFT, STARTING, WORKED_SHEET),
            intent_put(WORKED_DRAFT, STARTING, WORKED_SHEET),
        ),
        ("intent_put", "same-sheet-again"): (
            intent_request(WORKED_DRAFT, STARTING, WORKED_SHEET, stored=worked_sheet),
            intent_put(WORKED_DRAFT, STARTING, WORKED_SHEET, stored=worked_sheet),
        ),
        ("intent_put", "sheet-with-no-part"): (
            intent_request(WORKED_DRAFT, STARTING, {}, stored=worked_sheet),
            intent_put(WORKED_DRAFT, STARTING, {}, stored=worked_sheet),
        ),
        ("intent_put", "thesis-only"): (
            intent_request(WORKED_DRAFT, STARTING, {"thesis": {"gloss": "A thesis."}}),
            intent_put(WORKED_DRAFT, STARTING, {"thesis": {"gloss": "A thesis."}}),
        ),
        ("intent_put", "fault-of-each-check"): (
            intent_request(WORKED_DRAFT, STARTING, FAULTY_SHEET),
            intent_put(WORKED_DRAFT, STARTING, FAULTY_SHEET),
        ),
        ("intent_put", "more-errors-than-a-response-lists"): (
            intent_request(WORKED_DRAFT, STARTING, MANY_FAULTS_SHEET),
            intent_put(WORKED_DRAFT, STARTING, MANY_FAULTS_SHEET),
        ),
        ("intent_put", "referent-of-a-narrow-form"): (
            intent_request(CLAUSES_DRAFT, STARTING, clause_sheet),
            intent_put(CLAUSES_DRAFT, STARTING, clause_sheet),
        ),
        ("intent_put", "referent-of-a-narrow-form-with-syntax"): (
            intent_request(CLAUSES_DRAFT, STARTING, clause_sheet, annotations=clause_layer),
            intent_put(CLAUSES_DRAFT, STARTING, clause_sheet, annotations=clause_layer),
        ),
        ("intent_put", "field-of-a-reading"): (
            intent_request(WORKED_DRAFT, STARTING, {"reader": B1}),
            rejected(
                "bad-request",
                'The request has the unknown field "reader". The fields of this subcommand '
                'are: "lexicon", "syntax", "intent", "thesis", "claims", "referents", '
                '"opponents", "terms", "source", "blocks".',
            ),
        ),
        ("intent_put", "claims-that-are-no-list"): (
            intent_request(WORKED_DRAFT, STARTING, {"claims": {"c1": "One."}}),
            rejected("bad-request", 'The field "claims" must be a list.'),
        ),
        ("intent_put", "referent-for-a-connective"): (
            intent_request(WORKED_DRAFT, STARTING, {"referents": {"O:p01:CONN:6": place_at(0, 5)}}),
            rejected(
                "bad-request",
                'The field "referents" has the name "O:p01:CONN:6", which is not the id of an '
                'obligation of the kind REF, such as "O:p03:REF:21".',
            ),
        ),
        ("intent_put", "opponent-with-the-name-of-the-author"): (
            intent_request(
                WORKED_DRAFT, STARTING, {"opponents": [{"id": "author", "paras": ["p01"]}]}
            ),
            rejected(
                "bad-request",
                'The field "opponents[0].id" must be the id of an opponent, such as "humean": '
                'letters, digits and the characters "_", ":", "." and "-", with a letter or a '
                'digit first. The words "author", "reader", "hypothetical" or "common" are no '
                "ids of opponents.",
            ),
        ),
        ("intent_put", "term-with-a-capital-letter"): (
            intent_request(WORKED_DRAFT, STARTING, {"terms": {"First Cause": "a note"}}),
            rejected(
                "bad-request",
                'The field "terms" has the name "First Cause", which is not a term: one word or '
                "more in lower case, with one space between two words.",
            ),
        ),
        ("intent_put", "stored-sheet-with-no-part"): (
            intent_request(WORKED_DRAFT, STARTING, {}, stored={"schema": SCHEMA, "paras": {}}),
            rejected("bad-request", 'The record at "intent" has no part "claims".'),
        ),
        ("doc_status", "comparisons"): (
            uptake_request(both_readings) | {"intent": uptake_sheet},
            doc_status(
                UPTAKE_VERSION.handle,
                UPTAKE_DRAFT,
                STARTING,
                [],
                readings=both_readings,
                sheet=uptake_sheet,
            ),
        ),
        ("report", "comparisons"): (
            uptake_request(both_readings, format="markdown", intent=uptake_sheet),
            report(
                UPTAKE_VERSION.handle,
                UPTAKE_DRAFT,
                STARTING,
                [],
                "markdown",
                readings=both_readings,
                sheet=uptake_sheet,
            ),
        ),
        ("report", "comparisons-json"): (
            uptake_request(both_readings, format="json"),
            report(
                UPTAKE_VERSION.handle, UPTAKE_DRAFT, STARTING, [], "json", readings=both_readings
            ),
        ),
        ("report", "live-alternative-of-one-reading"): (
            uptake_request({"a1": uptake["reading"]}, format="markdown"),
            report(
                UPTAKE_VERSION.handle,
                UPTAKE_DRAFT,
                STARTING,
                [],
                "markdown",
                readings={"a1": uptake["reading"]},
            ),
        ),
        ("diff", "two-readings"): (
            diff_request(UPTAKE_DRAFT, STARTING, both_readings, "a1", "b1"),
            diff(UPTAKE_DRAFT, STARTING, both_readings, ("a1", "b1")),
        ),
        ("diff", "intent-sheet-and-a-reading"): (
            diff_request(
                UPTAKE_DRAFT, STARTING, both_readings, "intent", "b1", intent=uptake_sheet
            ),
            diff(UPTAKE_DRAFT, STARTING, both_readings, ("intent", "b1"), sheet=uptake_sheet),
        ),
        ("diff", "intent-sheet-as-the-second-side"): (
            diff_request(
                UPTAKE_DRAFT, STARTING, both_readings, "a1", "intent", intent=uptake_sheet
            ),
            diff(UPTAKE_DRAFT, STARTING, both_readings, ("a1", "intent"), sheet=uptake_sheet),
        ),
        ("diff", "reading-and-the-same-reading"): (
            diff_request(UPTAKE_DRAFT, STARTING, both_readings, "a1", "a1"),
            diff(UPTAKE_DRAFT, STARTING, both_readings, ("a1", "a1")),
        ),
        ("diff", "kinds-of-the-request"): (
            diff_request(
                UPTAKE_DRAFT, STARTING, both_readings, "a1", "b1", kinds=["THESIS", "ATTR", "BACK"]
            ),
            diff(
                UPTAKE_DRAFT,
                STARTING,
                both_readings,
                ("a1", "b1"),
                kinds=["THESIS", "ATTR", "BACK"],
            ),
        ),
        ("diff", "findings-with-decisions"): (
            diff_request(UPTAKE_DRAFT, STARTING, both_readings, "a1", "b1", log=diff_log),
            diff(UPTAKE_DRAFT, STARTING, both_readings, ("a1", "b1"), log=diff_log),
        ),
        ("diff", "reading-with-a-part-of-the-text"): (
            diff_request(UPTAKE_DRAFT, STARTING, part_readings, "a1", "b1"),
            diff(UPTAKE_DRAFT, STARTING, part_readings, ("a1", "b1")),
        ),
        ("diff", "readers-in-the-other-order"): (
            diff_request(UPTAKE_DRAFT, STARTING, both_readings, "b1", "a1"),
            diff(UPTAKE_DRAFT, STARTING, both_readings, ("b1", "a1")),
        ),
        ("diff", "two-fresh-readers-and-the-intent-sheet"): (
            diff_request(
                UPTAKE_DRAFT, STARTING, fresh_readings, "intent", "b1", intent=uptake_sheet
            ),
            diff(UPTAKE_DRAFT, STARTING, fresh_readings, ("intent", "b1"), sheet=uptake_sheet),
        ),
        ("diff", "reading-with-a-fault-of-its-form"): (
            diff_request(UPTAKE_DRAFT, STARTING, damaged_readings, "a1", "b1"),
            rejected(
                "bad-reading",
                'The reading of the reader "b1" has a fault of its form. Call report for its '
                "findings, and send the reading again with reading_put.",
            ),
        ),
        ("report", "flags-of-the-readers"): (
            uptake_request(fresh_readings, format="markdown", intent=uptake_sheet),
            report(
                UPTAKE_VERSION.handle,
                UPTAKE_DRAFT,
                STARTING,
                [],
                "markdown",
                readings=fresh_readings,
                sheet=uptake_sheet,
            ),
        ),
        ("report", "reading-with-a-fault-of-its-form"): (
            uptake_request(damaged_readings, format="json", intent=uptake_sheet),
            report(
                UPTAKE_VERSION.handle,
                UPTAKE_DRAFT,
                STARTING,
                [],
                "json",
                readings=damaged_readings,
                sheet=uptake_sheet,
            ),
        ),
        ("diff", "unknown-reader"): (
            diff_request(UPTAKE_DRAFT, STARTING, both_readings, "a1", "b7"),
            rejected(
                "unknown-reader",
                'There is no reading of the reader "b7". The readers with a reading are: a1, b1.',
            ),
        ),
        ("diff", "version-with-no-reading"): (
            diff_request(UPTAKE_DRAFT, STARTING, {}, "a1", "b1"),
            rejected(
                "unknown-reader",
                'There is no reading of the reader "a1". No reader has a reading.',
            ),
        ),
        ("diff", "version-with-no-intent-sheet"): (
            diff_request(UPTAKE_DRAFT, STARTING, both_readings, "intent", "b1"),
            rejected(
                "no-intent",
                "The version has no intent sheet. Call intent_put first, or compare the readings "
                "of two readers.",
            ),
        ),
        ("diff", "intent-sheet-and-the-intent-sheet"): (
            diff_request(
                UPTAKE_DRAFT, STARTING, both_readings, "intent", "intent", intent=uptake_sheet
            ),
            rejected(
                "bad-request",
                'The fields "a" and "b" must not both be "intent": compare the intent sheet with '
                "the reading of a reader.",
            ),
        ),
        ("diff", "modal-words"): (
            diff_request(MODAL_DRAFT, STARTING, modal_readings, "b1", "b2"),
            diff(MODAL_DRAFT, STARTING, modal_readings, ("b1", "b2")),
        ),
        ("diff", "modal-words-only"): (
            diff_request(MODAL_DRAFT, STARTING, modal_readings, "b1", "b2", kinds=["MODAL"]),
            diff(MODAL_DRAFT, STARTING, modal_readings, ("b1", "b2"), kinds=["MODAL"]),
        ),
        ("diff", "kind-of-no-list"): (
            diff_request(UPTAKE_DRAFT, STARTING, both_readings, "a1", "b1", kinds=["HEDGE"]),
            rejected(
                "bad-request",
                'The field "kinds[0]" must be "REF", "CONN", "ATTR", "QUEST", "SCOPE", "MODAL", '
                '"UNIT", "STEP", "THESIS", "STANCE", "PROM", "BACK", "QUANT", "NEGC", "TERM", '
                '"DEF", "CMP", "EX", "QUOTE", "CITE" or "RANGE".',
            ),
        ),
        ("diff", "no-second-side"): (
            without(diff_request(UPTAKE_DRAFT, STARTING, both_readings, "a1", "b1"), "b"),
            rejected("bad-request", 'The request has no field "b".'),
        ),
        ("diff", "reader-with-the-name-of-the-intent-sheet"): (
            diff_request(UPTAKE_DRAFT, STARTING, {"intent": uptake["reading"]}, "a1", "b1"),
            rejected(
                "bad-request",
                'The field "readings" has the name "intent", which is not the name of a reader: '
                "lower-case letters, digits and hyphens, with a letter first, such as "
                '"b1", and not the word "intent".',
            ),
        ),
        ("obligations", "worked-example"): (
            obligations_request(WORKED_DRAFT, STARTING),
            obligations(WORKED_DRAFT, STARTING),
        ),
        ("obligations", "modal-words-and-quantifiers"): (
            obligations_request(MODAL_DRAFT, STARTING),
            obligations(MODAL_DRAFT, STARTING),
        ),
        ("obligations", "each-kind"): (
            obligations_request(UPTAKE_DRAFT, STARTING),
            obligations(UPTAKE_DRAFT, STARTING),
        ),
        ("obligations", "paragraphs-of-the-request"): (
            obligations_request(UPTAKE_DRAFT, STARTING, paras=["p02", "p01"]),
            obligations(UPTAKE_DRAFT, STARTING, paras=["p02", "p01"]),
        ),
        ("obligations", "kinds-of-the-request"): (
            obligations_request(UPTAKE_DRAFT, STARTING, kinds=["QUEST", "REF"], paras=None),
            obligations(UPTAKE_DRAFT, STARTING, kinds=["QUEST", "REF"]),
        ),
        ("obligations", "no-obligation"): (
            obligations_request(WORKED_DRAFT, STARTING, kinds=["PROM", "BACK"]),
            obligations(WORKED_DRAFT, STARTING, kinds=["PROM", "BACK"]),
        ),
        ("obligations", "clauses"): (
            obligations_request(
                CLAUSES_DRAFT, STARTING, syntax={"s1": {"p01": clause_rows("SCONJ")}}
            ),
            obligations(CLAUSES_DRAFT, STARTING, annotations={"s1": {"p01": clause_rows("SCONJ")}}),
        ),
        ("obligations", "technical-terms"): (
            obligations_request(TERMS_DRAFT, TERMS_LEXICON),
            obligations(TERMS_DRAFT, TERMS_LEXICON),
        ),
        ("obligations", "technical-terms-of-a-later-paragraph"): (
            obligations_request(TERMS_DRAFT, TERMS_LEXICON, paras=["p03", "p02"]),
            obligations(TERMS_DRAFT, TERMS_LEXICON, paras=["p03", "p02"]),
        ),
        ("obligations", "term-by-its-lemma"): (
            obligations_request(TERMS_DRAFT, TERMS_LEXICON, syntax={"s1": {"p02": TERMS_ROWS}}),
            obligations(TERMS_DRAFT, TERMS_LEXICON, annotations={"s1": {"p02": TERMS_ROWS}}),
        ),
        ("obligations", "terms-only"): (
            obligations_request(TERMS_DRAFT, TERMS_LEXICON, kinds=["TERM"], paras=["p03"]),
            obligations(TERMS_DRAFT, TERMS_LEXICON, kinds=["TERM"], paras=["p03"]),
        ),
        ("obligations", "senses-of-a-term"): (
            obligations_request(TERMS_DRAFT, SENSES_LEXICON, kinds=["TERM"]),
            obligations(TERMS_DRAFT, SENSES_LEXICON, kinds=["TERM"]),
        ),
        ("obligations", "denials"): (
            obligations_request(DENIALS_DRAFT, STARTING),
            obligations(DENIALS_DRAFT, STARTING),
        ),
        ("obligations", "denials-only"): (
            obligations_request(DENIALS_DRAFT, STARTING, kinds=["NEGC"]),
            obligations(DENIALS_DRAFT, STARTING, kinds=["NEGC"]),
        ),
        ("obligations", "negation-as-a-clitic"): (
            obligations_request(CLITICS_DRAFT, STARTING),
            obligations(CLITICS_DRAFT, STARTING),
        ),
        ("obligations", "bare-plural-subject"): (
            obligations_request(PLURALS_DRAFT, STARTING, syntax={"s1": {"p01": PLURALS_ROWS}}),
            obligations(PLURALS_DRAFT, STARTING, annotations={"s1": {"p01": PLURALS_ROWS}}),
        ),
        ("obligations", "plural-subjects-with-no-annotation"): (
            obligations_request(PLURALS_DRAFT, STARTING),
            obligations(PLURALS_DRAFT, STARTING),
        ),
        ("obligations", "clauses-with-no-annotation"): (
            obligations_request(CLAUSES_DRAFT, STARTING),
            obligations(CLAUSES_DRAFT, STARTING),
        ),
        ("obligations", "annotations-of-two-readers"): (
            obligations_request(
                CLAUSES_DRAFT,
                STARTING,
                syntax={
                    "s2": {"p01": clause_rows("SCONJ")},
                    "parser": {"p01": clause_rows("PRON")},
                },
            ),
            obligations(
                CLAUSES_DRAFT,
                STARTING,
                annotations={
                    "s2": {"p01": clause_rows("SCONJ")},
                    "parser": {"p01": clause_rows("PRON")},
                },
            ),
        ),
        ("obligations", "stale-annotation"): (
            obligations_request(
                CLAUSES_CHANGED_DRAFT, STARTING, syntax={"s1": {"p01": clause_rows("SCONJ")}}
            ),
            obligations(
                CLAUSES_CHANGED_DRAFT,
                STARTING,
                annotations={"s1": {"p01": clause_rows("SCONJ")}},
            ),
        ),
        ("obligations", "triggers-of-three-documents"): (
            obligations_request(UPTAKE_DRAFT, TRIGGERED),
            obligations(UPTAKE_DRAFT, TRIGGERED),
        ),
        ("obligations", "markdown-blocks"): (
            obligations_request(BLOCKS_DRAFT, STARTING),
            obligations(BLOCKS_DRAFT, STARTING),
        ),
        ("obligations", "quotations"): (
            obligations_request(QUOTED_DRAFT, STARTING),
            obligations(QUOTED_DRAFT, STARTING),
        ),
        ("obligations", "paragraph-with-no-word"): (
            obligations_request(NO_WORDS_DRAFT, STARTING),
            obligations(NO_WORDS_DRAFT, STARTING),
        ),
        ("obligations", "unknown-kind"): (
            obligations_request(UPTAKE_DRAFT, STARTING, kinds=["REF", "HEDGE"]),
            rejected("bad-request", f'The field "kinds[1]" must be {KIND_NAMES}.'),
        ),
        ("obligations", "no-kind"): (
            obligations_request(UPTAKE_DRAFT, STARTING, kinds=[]),
            rejected("bad-request", 'The field "kinds" must name one kind at least.'),
        ),
        ("obligations", "repeated-kind"): (
            obligations_request(UPTAKE_DRAFT, STARTING, kinds=["REF", "UNIT", "REF"]),
            rejected("bad-request", 'The field "kinds[2]" repeats the kind "REF".'),
        ),
        ("obligations", "unknown-paragraph"): (
            obligations_request(UPTAKE_DRAFT, STARTING, paras=["p01", "p09"]),
            rejected("unknown-paragraph", no_paragraph),
        ),
        ("obligations", "no-lexicon"): (
            obligations_request(UPTAKE_DRAFT, None),
            rejected("bad-request", 'The request has no field "lexicon".'),
        ),
        ("obligations", "annotation-of-an-unknown-paragraph"): (
            obligations_request(
                CLAUSES_DRAFT, STARTING, syntax={"s1": {"p02": clause_rows("SCONJ")}}
            ),
            rejected(
                "unknown-paragraph",
                'The annotation "syntax.s1.p02" is for the paragraph "p02", and the version has '
                "no such paragraph. The paragraphs are: p01.",
            ),
        ),
        **state_cases(),
        **certificate_cases(),
        **job_cases(),
        **check_cases(),
        **validity_cases(),
        **modal_cases(),
        **modal_claim_cases(),
        **premise_cases(),
        **bridge_cases(),
        **sense_cases(),
        **strict_cases(),
        **clash_cases(),
        **drift_cases(),
        **formal_cases(),
        **review_cases(),
        **chosen_step_cases(),
        **alternative_cases(),
        **pointer_cases(),
        **claim_cases(),
        **inference_cases(),
        **supposition_cases(),
        **dialectic_cases(),
        **second_cases(),
        **probe_cases(),
        **scheme_cases(),
        **label_cases(),
    } | map_cases(whole)


def file_text(value: Json) -> str:
    """Return the text of a fixture file for a JSON value.

    A character that looks like a space or like the hyphen-minus is written as
    an escape, so that a reader of the file can see it.
    """
    text = json.dumps(value, indent=2, ensure_ascii=False)
    for char in HIDDEN:
        text = text.replace(char, f"\\u{ord(char):04x}")
    return text + "\n"


def write_golden() -> None:
    """Write the fixture files of each case."""
    for (subcommand, case), (request, response) in cases().items():
        directory = GOLDEN / subcommand
        directory.mkdir(parents=True, exist_ok=True)
        (directory / f"{case}.in.json").write_text(file_text(request), encoding="utf-8")
        (directory / f"{case}.out.json").write_text(file_text(response), encoding="utf-8")


if __name__ == "__main__":
    write_golden()
