"""Validation of JSON values against the schema files in `schema/`."""

import json
from collections.abc import Mapping
from pathlib import Path
from typing import Any, TypeAlias

from jsonschema import Draft202012Validator
from referencing import Registry, Resource

from baroco_mcp.procs import JSON

DIALECT = "https://json-schema.org/draft/2020-12/schema"
ID_PREFIX = "urn:baroco:schema:"

Schema: TypeAlias = dict[str, Any]
# The type that jsonschema gives to the contents of a registry.
SchemaContents: TypeAlias = bool | Mapping[str, Any]


def load_schemas(schema_dir: Path) -> dict[str, Schema]:
    """Return each schema in `schema_dir`, keyed by its file name without `.json`."""
    return {
        path.name.removesuffix(".json"): json.loads(path.read_text(encoding="utf-8"))
        for path in sorted(schema_dir.glob("*.json"))
    }


def validator_for(schemas: dict[str, Schema], name: str) -> Draft202012Validator:
    """Return a validator for the schema `name` that can follow references to the other schemas."""
    empty: Registry[SchemaContents] = Registry()
    registry = empty.with_resources(
        (schema["$id"], Resource[SchemaContents].from_contents(schema))
        for schema in schemas.values()
    )
    return Draft202012Validator(schemas[name], registry=registry)


def faults(schemas: dict[str, Schema], name: str, instance: JSON) -> list[str]:
    """Return one message for each way in which `instance` breaks the schema `name`."""
    # The stubs of jsonschema leave one overload of `iter_errors` without types.
    errors = validator_for(schemas, name).iter_errors(instance)  # pyright: ignore[reportUnknownMemberType]
    return sorted(f"{error.json_path}: {error.message}" for error in errors)
