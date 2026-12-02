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
    """The repository has the base lexicon and the house lexicon."""
    assert {"base.json", "house.json"} <= {path.name for path in FILES}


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
