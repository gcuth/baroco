"""The golden cases: recorded requests and responses of the subcommands of the executable.

A case is a pair of files in `fixtures/golden/<subcommand>/`: `<case>.in.json`
holds the request and `<case>.out.json` holds the expected response. A response
with the field `error` means that the executable must reject the request.
"""

import json
from importlib.metadata import version

from baroco_mcp import JSON
from tests.helpers import REPO
from tests.schemas import faults, load_schemas

GOLDEN = REPO / "fixtures" / "golden"
SCHEMAS = load_schemas(REPO / "schema")

FORM_CODES = {"bad-json", "bad-request", "bad-schema"}
"""A request with one of these rejection codes does not have the form of its schema."""

MADE = {"certify": "cert"}
"""For a subcommand: the field of its result that no golden file has. The field of `certify`
holds the text of a Lean file, and Lean is the check of this text."""

CASES = sorted(
    (path.parent.name, path.name.removesuffix(".in.json")) for path in GOLDEN.glob("*/*.in.json")
)
"""Each case: the subcommand and the name of the case."""


def subcommands() -> list[str]:
    """Return the names of the directories of golden cases."""
    return sorted(path.name for path in GOLDEN.iterdir() if path.is_dir())


def request_text(subcommand: str, case: str) -> str:
    """Return the request of a case as the text of its file. The text can be no JSON."""
    return (GOLDEN / subcommand / f"{case}.in.json").read_text(encoding="utf-8")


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


def results(subcommand: str) -> list[str]:
    """Return the names of the cases of a subcommand where the executable gives a result."""
    return [
        case
        for name, case in CASES
        if name == subcommand and rejection_code(expected(name, case)) is None
    ]
