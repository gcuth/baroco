"""Golden tests: each subcommand of the executable gives the recorded response.

A case is a pair of files in `fixtures/golden/<subcommand>/`: `<case>.in.json`
holds the request and `<case>.out.json` holds the expected response. A response
with the field `error` means that the executable must reject the request.
"""

import json
from importlib.metadata import version
from pathlib import Path

import pytest

from baroco_mcp import JSON, procs
from tests.schemas import faults, load_schemas

pytestmark = pytest.mark.anyio

REPO = Path(__file__).resolve().parents[2]
BINARY = REPO / ".lake" / "build" / "bin" / "baroco"
GOLDEN = REPO / "fixtures" / "golden"
SCHEMAS = load_schemas(REPO / "schema")

# A request with one of these rejection codes does not have the form of its schema.
FORM_CODES = {"bad-json", "bad-request", "bad-schema"}

CASES = sorted(
    (path.parent.name, path.name.removesuffix(".in.json")) for path in GOLDEN.glob("*/*.in.json")
)


def subcommands() -> list[str]:
    """Return the names of the directories of golden cases."""
    return sorted(path.name for path in GOLDEN.iterdir() if path.is_dir())


def expected(subcommand: str, case: str) -> dict[str, JSON]:
    """Return the expected response of a case.

    In a fixture file, the text `{{version}}` stands for the version of the executable.
    """
    text = (GOLDEN / subcommand / f"{case}.out.json").read_text(encoding="utf-8")
    response: dict[str, JSON] = json.loads(text.replace("{{version}}", version("baroco-mcp")))
    return response


def rejection_code(response: dict[str, JSON]) -> str | None:
    """Return the code of a response that is a rejection, and `None` for a result."""
    error = response.get("error")
    return str(error["code"]) if isinstance(error, dict) else None


def has_request_form(subcommand: str, text: str) -> bool:
    """Say whether `text` is JSON that is valid for the request schema of the subcommand."""
    try:
        request = json.loads(text)
    except json.JSONDecodeError:
        return False
    return faults(SCHEMAS, f"{subcommand}.request", request) == []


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
    request_text = (GOLDEN / subcommand / f"{case}.in.json").read_text(encoding="utf-8")
    response = expected(subcommand, case)
    code = rejection_code(response)

    result = await procs.run([str(BINARY), subcommand], stdin=request_text)

    assert result.stderr == ""
    assert result.stdout.endswith("\n")
    assert result.stdout.count("\n") == 1, "the response is one line"
    assert json.loads(result.stdout) == response
    assert result.returncode == (procs.EXIT_RESULT if code is None else procs.EXIT_REJECTED)

    response_schema = f"{subcommand}.response" if code is None else "error"
    assert faults(SCHEMAS, response_schema, response) == []
    assert has_request_form(subcommand, request_text) == (code not in FORM_CODES)
