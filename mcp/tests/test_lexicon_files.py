"""The lexicon files of the repository have the form of the schema."""

import json
from pathlib import Path

import pytest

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
        assert len(members) == len(set(members)), f"the class {name} repeats a form"
