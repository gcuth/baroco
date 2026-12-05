"""The lexicon files of the repository have the form of the schema."""

import json
from pathlib import Path
from typing import Any

import pytest

from baroco_mcp import JSON, procs
from tests.helpers import BINARY
from tests.schemas import faults, load_schemas

REPO = Path(__file__).resolve().parents[2]
SCHEMAS = load_schemas(REPO / "schema")
FILES = sorted((REPO / "lexicon").glob("*.json"))


def test_base_and_house_lexicon_exist() -> None:
    """The repository has the base lexicon, the starting triggers and the house lexicon."""
    assert {"base.json", "house.json", "triggers.json"} <= {path.name for path in FILES}


@pytest.mark.parametrize("path", FILES, ids=[path.name for path in FILES])
def test_lexicon_file_has_the_form_of_the_schema(path: Path) -> None:
    """A lexicon file is a valid lexicon document."""
    assert faults(SCHEMAS, "lexicon", json.loads(path.read_text(encoding="utf-8"))) == []


@pytest.mark.parametrize("path", FILES, ids=[path.name for path in FILES])
def test_lexicon_file_lists_no_form_twice_in_a_class(path: Path) -> None:
    """A class names each form once."""
    document = json.loads(path.read_text(encoding="utf-8"))
    for name, members in document["cls"].items():
        texts = [json.dumps(member) for member in members]
        assert len(texts) == len(set(texts)), f"the class {name} repeats a member"


# ---------------------------------------------------------------- the base lexicon

Member = str | list[str]
BASE: dict[str, dict[str, list[Member]]] = json.loads(
    (REPO / "lexicon" / "base.json").read_text(encoding="utf-8")
)

# Classes of single words where one word gives one finding: a word is in one of them at most.
WORD_CLASSES = [
    "certainty",
    "emphasis-adverb",
    "force-word",
    "grand-noun",
    "hype",
    "intensifier",
    "likelihood-vague",
    "obvious",
    "problem-noun",
    "sincerity",
    "stock",
]


def as_text(member: Member) -> str:
    """Return a member as it is written in a text: a clitic joins the word before it."""
    forms = [member] if isinstance(member, str) else member
    text = ""
    for form in forms:
        joins = form.startswith("'") or form == "n't"
        text += form if joins or not text else f" {form}"
    return text


@pytest.mark.anyio
async def test_each_member_of_the_base_lexicon_is_what_the_tokenizer_gives() -> None:
    """A form is one word and a multiword member is its words; another member can never match."""
    members = [
        member
        for name in sorted(BASE["cls"])
        for member in BASE["cls"][name]
        if isinstance(member, list) or "/" not in member
    ]
    # A word before each member: a member at the start of a line can be Markdown, as `---` is.
    text = "\n\n".join(f"x {as_text(member)}" for member in members)
    lexicon: dict[str, JSON] = {"base": {"schema": "baroco/0.1", "cls": {}}}
    response: dict[str, Any] = await procs.call(
        BINARY, "doc_open", {"text": text, "lexicon": lexicon}, timeout=60
    )
    tokenized = [
        [word["form"] for word in response["records"][f"{para['id']}.words"]["words"]]
        for para in response["paras"]
    ]
    assert tokenized == [
        ["x", member] if isinstance(member, str) else ["x", *member] for member in members
    ]


def test_a_word_is_in_one_word_class_at_most() -> None:
    """The classes whose members each give a finding do not share a word."""
    seen: dict[str, str] = {}
    for name in WORD_CLASSES:
        for member in BASE["cls"][name]:
            if isinstance(member, str):
                assert member not in seen, f"{member} is in {seen.get(member)} and in {name}"
                seen[member] = name


def test_base_lexicon_has_the_classes_of_the_rule_catalogue() -> None:
    """Each class that a rule of appendix A names is in the base lexicon."""
    named = {
        "abbreviation", "analogy", "animate", "attribution", "be", "candour", "certainty",
        "classroom",
        "conclusion", "confidence", "copula-substitute", "copula-verb", "decor", "denial", "do",
        "em-dash",
        "emphasis-adverb", "estimative-first", "estimative-second", "filler", "force-word",
        "grand-noun", "hype", "imagine", "intensifier", "light", "likelihood-vague", "nominal",
        "not",
        "obvious", "ordinal", "person", "plain-ly", "problem-noun", "scope", "significance",
        "significance-verb",
        "sincerity", "stock", "suspense", "throat", "trend", "vague", "weasel",
    }  # fmt: skip
    assert named <= set(BASE["cls"])


# ---------------------------------------------------------------- the starting triggers

TRIGGERS = json.loads((REPO / "lexicon" / "triggers.json").read_text(encoding="utf-8"))["trigger"]

APPENDIX_B = {
    "CONN": (
        "therefore, thus, hence, so, consequently, accordingly, it follows that, "
        "which shows that, this means that, because, since, for, as, given that, in view of, "
        "if, unless, only if, provided that, whether, otherwise, but, however, yet, although, "
        "though, whereas, while, nevertheless, still, even if, on the other hand, then, "
        "moreover, furthermore, also, that is, in other words, for example, before, after, until"
    ),
    "REF": (
        "he, him, his, she, her, hers, it, its, they, them, their, theirs, himself, herself, "
        "itself, themselves, this, these, those, such, the former, the latter, that, one"
    ),
    "ATTR": (
        "according to, argues, claims, holds, maintains, thinks, believes, suggests, objects, "
        "replies, on this view, on * 's account, one might think, it is often said, the thought is"
    ),
    "STANCE": (
        "surely, clearly, obviously, evidently, plainly, certainly, of course, no doubt, perhaps, "
        "presumably, seems, appears, apparently, arguably"
    ),
    "PROM": (
        "i will argue, i shall argue, i will show, below, in what follows, as we shall see, "
        "in section, later"
    ),
    "BACK": "above, as argued, as noted, as we saw, recall, earlier, to repeat",
    "SCOPE": (
        "something, someone, anything, anyone, everything, everyone, nothing, no one, not, n't, "
        "never, only, if, a, an, some"
    ),
    "MODAL": "must, may, might, can, could, should, ought, have to, has to, necessarily, possibly",
    "QUANT": "every, all, each, any, no, most, many, few, several, a few, almost all",
    "NEGC": "not, n't, never, no, but, rather, instead, \u2014, \u2013, ---, --, ;",
    "CMP": (
        "more, less, fewer, better, worse, greater, larger, smaller, higher, lower, stronger, "
        "weaker, easier, harder, simpler, than"
    ),
    "EX": "for example, such as, consider",
    "RANGE": "from, to",
}
"""The starting triggers of the specification, appendix B, for the kinds of this build. The
kind `SCOPE` has the word `not` as a clitic too: the tokenizer makes the word `n't` of it.
The appendix has no forms for the kind `NEGC`: its forms are the negations, and the
correction forms of the specification, section 8.2 and appendix A (`STY-S01`). It has none
for the kind `EX`: its forms are those of section 8.2. It has none for the kind `CMP`: its
forms are some frequent comparatives, and the word `than`. It has none for the kind `RANGE`:
its forms are the two words of the pattern of the rule `STY-S08` of appendix A."""

CORRECTIONS = ["but", "rather", "instead", "\u2014", "\u2013", "---", "--", ";"]
"""The correction forms of the kind `NEGC`: each other form of the kind is a negation."""

WEAK = ["a", "an", "some"]
"""The weak scope-bearing forms of appendix B."""

NARROW = {
    ("CONN", "for"): ["SCONJ", "CCONJ"],
    ("CONN", "as"): ["SCONJ", "CCONJ"],
    ("CONN", "before"): ["SCONJ", "CCONJ"],
    ("CONN", "after"): ["SCONJ", "CCONJ"],
    ("CONN", "until"): ["SCONJ", "CCONJ"],
    ("REF", "that"): ["PRON", "DET"],
    ("REF", "one"): ["PRON"],
}
"""The narrow forms of appendix B, each with the parts of speech that raise an obligation."""


def test_triggers_file_has_the_triggers_of_the_appendix() -> None:
    """The file has each trigger of appendix B for each kind of this build, and no other."""
    assert {kind: sorted(forms) for kind, forms in TRIGGERS.items()} == {
        kind: sorted(forms.split(", ")) for kind, forms in APPENDIX_B.items()
    }


def test_triggers_file_marks_the_narrow_forms() -> None:
    """The narrow forms of appendix B, and no other form, name parts of speech."""
    narrow = {
        (kind, form): properties["narrow"]
        for kind, forms in TRIGGERS.items()
        for form, properties in forms.items()
        if "narrow" in properties
    }
    assert narrow == NARROW


def test_triggers_file_marks_the_weak_forms() -> None:
    """The weak forms of appendix B, and no other form, have the property `weak`."""
    weak = {
        (kind, form): properties["weak"]
        for kind, forms in TRIGGERS.items()
        for form, properties in forms.items()
        if "weak" in properties
    }
    assert weak == {("SCOPE", form): True for form in WEAK}


def test_triggers_file_marks_the_correction_forms() -> None:
    """The correction forms, and no other form, have the property `correction`."""
    marked = {
        (kind, form): properties["correction"]
        for kind, forms in TRIGGERS.items()
        for form, properties in forms.items()
        if "correction" in properties
    }
    assert marked == {("NEGC", form): True for form in CORRECTIONS}


def test_triggers_file_marks_the_end_forms() -> None:
    """The end forms of a range and of a comparison, and no other form, have the property `end`."""
    marked = {
        (kind, form): properties["end"]
        for kind, forms in TRIGGERS.items()
        for form, properties in forms.items()
        if "end" in properties
    }
    assert marked == {("CMP", "than"): True, ("RANGE", "to"): True}


def test_each_connective_names_the_relations_that_it_can_signal() -> None:
    """A trigger of the kind `CONN` has one relation or more, and `none` is not one of them."""
    for form, properties in TRIGGERS["CONN"].items():
        assert properties["types"], form
        assert "none" not in properties["types"], form
    assert TRIGGERS["CONN"]["since"]["types"] == ["inference", "explanation", "temporal"]
    assert TRIGGERS["CONN"]["therefore"]["types"] == ["inference"]


@pytest.mark.anyio
async def test_each_trigger_is_what_the_tokenizer_gives() -> None:
    """The forms of a trigger are the words of its text, so the trigger can match a text."""
    texts = [
        form.replace("*", "kant").replace(" 's", "'s")
        for forms in TRIGGERS.values()
        for form in forms
    ]
    lexicon: dict[str, JSON] = {"base": {"schema": "baroco/0.1", "cls": {}}}
    response: dict[str, Any] = await procs.call(
        BINARY,
        "doc_open",
        {"text": "\n\n".join(f"x {text}" for text in texts), "lexicon": lexicon},
        timeout=60,
    )
    tokenized = [
        " ".join(word["form"] for word in response["records"][f"{block['id']}.words"]["words"][1:])
        for block in response["records"]["blocks"]["blocks"]
    ]
    assert tokenized == [text.replace("kant's", "kant 's") for text in texts]
