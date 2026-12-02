"""Each file in `schema/` is a valid schema, and its examples show what it accepts."""

import json
from pathlib import Path
from typing import Any

import pytest
from jsonschema import Draft202012Validator

from baroco_mcp import procs
from tests.schemas import DIALECT, ID_PREFIX, faults, load_schemas

REPO = Path(__file__).resolve().parents[2]
SCHEMAS = load_schemas(REPO / "schema")
EXAMPLES = REPO / "fixtures" / "schema"

# The common definitions have no instance of their own.
WITH_EXAMPLES = sorted(name for name in SCHEMAS if name != "common")


def examples(kind: str) -> list[Any]:
    """Return one test parameter for each example file of the kind `valid` or `invalid`."""
    return [
        pytest.param(name, path, id=f"{name}/{path.name}")
        for name in WITH_EXAMPLES
        for path in sorted((EXAMPLES / name / kind).glob("*.json"))
    ]


def test_schema_files_exist() -> None:
    """The schema directory holds the formats of milestone M0."""
    assert {"common", "error", "guide.request", "guide.response", "blocks", "words"} <= set(SCHEMAS)


def test_server_uses_the_schema_id_of_the_schema_files() -> None:
    """The schema id that the server sends is the id that the schema files require."""
    assert SCHEMAS["common"]["$defs"]["schemaId"]["const"] == procs.SCHEMA


@pytest.mark.parametrize("name", sorted(SCHEMAS))
def test_schema_is_valid(name: str) -> None:
    """A schema file is a valid schema of the 2020-12 dialect with the expected id."""
    schema = SCHEMAS[name]
    Draft202012Validator.check_schema(schema)
    assert schema["$schema"] == DIALECT
    assert schema["$id"] == ID_PREFIX + name
    assert schema["title"]


@pytest.mark.parametrize("name", WITH_EXAMPLES)
def test_schema_has_examples(name: str) -> None:
    """A schema has at least two valid and two invalid examples."""
    for kind in ("valid", "invalid"):
        found = list((EXAMPLES / name / kind).glob("*.json"))
        assert len(found) >= 2, f"{name} has {len(found)} {kind} examples"  # noqa: PLR2004


def test_each_example_directory_has_a_schema() -> None:
    """No example directory is left behind for a schema that does not exist."""
    assert sorted(path.name for path in EXAMPLES.iterdir() if path.is_dir()) == WITH_EXAMPLES


@pytest.mark.parametrize(("name", "path"), examples("valid"))
def test_valid_example_is_accepted(name: str, path: Path) -> None:
    """The schema accepts each valid example."""
    assert faults(SCHEMAS, name, json.loads(path.read_text(encoding="utf-8"))) == []


@pytest.mark.parametrize(("name", "path"), examples("invalid"))
def test_invalid_example_is_rejected(name: str, path: Path) -> None:
    """The schema rejects each invalid example."""
    assert faults(SCHEMAS, name, json.loads(path.read_text(encoding="utf-8"))) != []
