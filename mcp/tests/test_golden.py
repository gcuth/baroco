"""Golden tests: each subcommand of the executable gives the recorded response.

The requests of the golden cases are also the examples of the request schemas:
a request that the executable rejects for its form must break its schema, and
each other request must have the form of its schema.
"""

import json
from typing import Any

import pytest

from baroco_mcp import procs
from tests.golden import (
    CASES,
    FORM_CODES,
    GOLDEN,
    MADE,
    SCHEMAS,
    expected,
    has_request_form,
    rejection_code,
    request_text,
    results,
    subcommands,
)
from tests.helpers import BINARY, REPO
from tests.schemas import faults

pytestmark = pytest.mark.anyio

MINIMUM = 2
"""The number of golden requests that a request schema must accept, and must reject."""


async def test_each_subcommand_has_golden_cases() -> None:
    """Each subcommand has a case with a result and a case with a rejection, and no more exist."""
    usage = (await procs.run([str(BINARY), "--help"], stdin="")).stdout
    listed = sorted(line.strip() for line in usage.split("subcommands:\n")[1].splitlines())
    assert subcommands() == listed
    for subcommand in listed:
        codes = [rejection_code(expected(name, case)) for name, case in CASES if name == subcommand]
        assert None in codes, f"{subcommand} has no golden case with a result"
        assert any(codes), f"{subcommand} has no golden case with a rejection"


def test_each_golden_file_belongs_to_a_case() -> None:
    """Each input has an output, and each output has an input."""
    inputs = {path.name.removesuffix(".in.json") for path in GOLDEN.glob("*/*.in.json")}
    outputs = {path.name.removesuffix(".out.json") for path in GOLDEN.glob("*/*.out.json")}
    others = [
        path for path in GOLDEN.glob("*/*") if not path.name.endswith((".in.json", ".out.json"))
    ]
    assert inputs == outputs
    assert others == []


@pytest.mark.parametrize(("subcommand", "case"), CASES, ids=[f"{s}/{c}" for s, c in CASES])
async def test_golden_case(subcommand: str, case: str) -> None:
    """The executable gives the expected response, and both sides have the form of the schemas."""
    request = request_text(subcommand, case)
    response = expected(subcommand, case)
    code = rejection_code(response)

    result = await procs.run([str(BINARY), subcommand], stdin=request)

    assert result.stderr == ""
    assert result.stdout.endswith("\n")
    assert result.stdout.count("\n") == 1, "the response is one line"
    given: dict[str, Any] = json.loads(result.stdout)
    made = MADE.get(subcommand) if code is None else None
    if made is not None:
        assert given[made]
        response = expected(subcommand, case, given[made])
    assert given == response
    assert result.returncode == (procs.EXIT_RESULT if code is None else procs.EXIT_REJECTED)

    response_schema = f"{subcommand}.response" if code is None else "error"
    assert faults(SCHEMAS, response_schema, given) == []
    assert has_request_form(subcommand, request) == (code not in FORM_CODES)


@pytest.mark.parametrize("subcommand", subcommands())
def test_request_schema_accepts_and_rejects_golden_requests(subcommand: str) -> None:
    """A request schema has two golden requests or more that it accepts, and two that it rejects."""
    forms = [
        has_request_form(name, request_text(name, case))
        for name, case in CASES
        if name == subcommand
    ]
    assert forms.count(True) >= MINIMUM
    assert forms.count(False) >= MINIMUM


@pytest.mark.parametrize("subcommand", subcommands())
async def test_subcommand_rejects_an_unknown_field(subcommand: str) -> None:
    """A request with a field that the subcommand does not have is rejected, as by its schema."""
    request = json.loads(request_text(subcommand, results(subcommand)[0])) | {"surplus": 1}

    assert faults(SCHEMAS, f"{subcommand}.request", request) != []
    with pytest.raises(
        procs.Rejected, match='The request has the unknown field "surplus"'
    ) as caught:
        await procs.call(BINARY, subcommand, request, timeout=30)
    assert caught.value.code == "bad-request"


def request_without(subcommand: str, field: str) -> dict[str, Any] | None:
    """Return a request of a subcommand that has no field `field` and the form of its schema.

    The request is that of a golden case with a result and with the field,
    without the field. So the field is a field of this kind of request. There
    is no such request if no golden case has the field, or if each request
    needs the field.
    """
    for case in results(subcommand):
        request: dict[str, Any] = json.loads(request_text(subcommand, case))
        if request.get(field) is None:
            continue
        rest = {name: value for name, value in request.items() if name != field}
        if not faults(SCHEMAS, f"{subcommand}.request", rest):
            return rest
    return None


def optional_fields() -> list[tuple[str, str]]:
    """Return each field that a request of a subcommand can lack: the subcommand and the field.

    The fields are the properties of the request schema, and those of each of
    its alternatives.
    """
    found: list[tuple[str, str]] = []
    for subcommand in subcommands():
        path = REPO / "schema" / f"{subcommand}.request.json"
        schema = json.loads(path.read_text(encoding="utf-8"))
        names: dict[str, None] = dict.fromkeys(schema.get("properties", {}))
        for branch in schema.get("oneOf", []):
            names |= dict.fromkeys(branch.get("properties", {}))
        found += [
            (subcommand, name) for name in names if request_without(subcommand, name) is not None
        ]
    return found


@pytest.mark.parametrize(
    ("subcommand", "field"), optional_fields(), ids=[f"{s}/{f}" for s, f in optional_fields()]
)
async def test_a_field_with_the_value_null_is_the_same_as_no_field(
    subcommand: str, field: str
) -> None:
    """An optional field of a request can be `null`, for the schema and for the executable.

    The request with `null` has the form of the request schema, and the
    executable gives the response that it gives for the request with no such
    field.
    """
    request = request_without(subcommand, field)
    assert request is not None
    with_null = request | {field: None}
    assert faults(SCHEMAS, f"{subcommand}.request", with_null) == []
    plain = await procs.run([str(BINARY), subcommand], stdin=json.dumps(request))
    given = await procs.run([str(BINARY), subcommand], stdin=json.dumps(with_null))
    assert (given.returncode, given.stdout) == (plain.returncode, plain.stdout)


def test_each_subcommand_with_an_optional_field_is_in_the_test_of_null() -> None:
    """The test above has cases: the fields `syntax`, `log` and `readings` are among them."""
    fields = optional_fields()
    assert {"syntax", "log", "readings", "intent", "packs", "paras", "topic"} <= {
        field for _, field in fields
    }
    assert ("report", "min_severity") in fields
    assert ("finding_set", "blame") in fields
    # A field that each request needs is no case.
    assert ("doc_revise", "doc") not in fields
    assert not any(field == "schema" for _, field in fields)
