"""Golden tests: each subcommand of the executable gives the recorded response.

The requests of the golden cases are also the examples of the request schemas:
a request that the executable rejects for its form must break its schema, and
each other request must have the form of its schema.
"""

import json

import pytest

from baroco_mcp import procs
from tests.golden import (
    CASES,
    FORM_CODES,
    GOLDEN,
    SCHEMAS,
    expected,
    has_request_form,
    rejection_code,
    request_text,
    results,
    subcommands,
)
from tests.helpers import BINARY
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
    assert json.loads(result.stdout) == response
    assert result.returncode == (procs.EXIT_RESULT if code is None else procs.EXIT_REJECTED)

    response_schema = f"{subcommand}.response" if code is None else "error"
    assert faults(SCHEMAS, response_schema, response) == []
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
