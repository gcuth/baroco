"""The profiles of the repository have the form of the schema.

A profile is a reader that a check assumes: its background terms, and the
sorts of ground that count as support (the specification, section 10.1). The
owner writes the background lists, so they are empty in the repository.
"""

import json
from pathlib import Path
from typing import Any

import pytest

from tests.schemas import faults, load_schemas

REPO = Path(__file__).resolve().parents[2]
SCHEMAS = load_schemas(REPO / "schema")
FILES = sorted((REPO / "profiles").glob("*.json"))
PROFILES: dict[str, dict[str, Any]] = {
    path.stem: json.loads(path.read_text(encoding="utf-8")) for path in FILES
}

STRICT = ["background", "defined", "argued", "sourced"]
"""The sorts of ground that the profile `sceptic` accepts: those of the specification."""


def test_the_three_profiles_of_the_specification_exist() -> None:
    """The repository has the profiles `specialist`, `layperson` and `sceptic`."""
    assert sorted(PROFILES) == ["layperson", "sceptic", "specialist"]


@pytest.mark.parametrize("path", FILES, ids=[path.name for path in FILES])
def test_profile_file_has_the_form_of_the_schema(path: Path) -> None:
    """A profile file is a valid profile document, and its name is the name of the file."""
    document = json.loads(path.read_text(encoding="utf-8"))
    assert faults(SCHEMAS, "profile", document) == []
    assert document["name"] == path.stem


def test_the_sceptic_accepts_no_bare_claim() -> None:
    """The sceptic accepts only what is background, defined, argued or sourced."""
    assert PROFILES["sceptic"]["accepts"] == STRICT


@pytest.mark.parametrize("name", ["specialist", "layperson"])
def test_the_other_readers_accept_a_bare_claim_and_an_example(name: str) -> None:
    """The specialist and the layperson also accept an example and the word of the author."""
    assert PROFILES[name]["accepts"] == [*STRICT, "exemplified", "bare"]


def test_no_reader_accepts_a_supposition_as_support() -> None:
    """A proposition that the text supposes is not established for a reader."""
    assert not any("supposed" in profile["accepts"] for profile in PROFILES.values())


@pytest.mark.parametrize("name", sorted(PROFILES))
def test_a_profile_names_each_term_and_each_ground_once(name: str) -> None:
    """A list of a profile has no item two times."""
    for part in ("background", "accepts"):
        assert len(set(PROFILES[name][part])) == len(PROFILES[name][part])
