"""The decoder of the executable and the schema agree on each example of an intent sheet.

`fixtures/schema/intent` holds records of intent sheets: valid ones and
invalid ones. A schema test checks them against `schema/intent.json`. This
test sends each one to `intent_put` as the stored sheet of a version. The
executable must reject each invalid record for its form, and it must not
reject a valid record for its form.
"""

import json
from typing import Any

import pytest

from baroco_mcp import procs
from tests import oracle
from tests.helpers import BINARY, REPO

pytestmark = pytest.mark.anyio

EXAMPLES = REPO / "fixtures" / "schema" / "intent"


def examples(kind: str) -> list[Any]:
    """Return one test parameter for each example of the kind `valid` or `invalid`: its record."""
    return [
        pytest.param(json.loads(path.read_text(encoding="utf-8")), id=path.stem)
        for path in sorted((EXAMPLES / kind).glob("*.json"))
    ]


async def code_of(stored: dict[str, Any]) -> str | None:
    """Return the code with which `intent_put` rejects an example as a stored sheet.

    The sheet of the request has no part, so a fault of the form can only be a
    fault of the stored record. The result is `None` if the executable gives a
    result.
    """
    request = oracle.intent_request(oracle.WORKED_DRAFT, oracle.STARTING, {}, stored=stored)
    try:
        await procs.call(BINARY, "intent_put", request, timeout=30)
    except procs.Rejected as rejection:
        return rejection.code
    return None


@pytest.mark.parametrize("stored", examples("valid"))
async def test_the_executable_reads_a_valid_record(stored: dict[str, Any]) -> None:
    """A record that the schema accepts has no fault of its form for the executable."""
    assert await code_of(stored) is None


@pytest.mark.parametrize("stored", examples("invalid"))
async def test_the_executable_rejects_an_invalid_record(stored: dict[str, Any]) -> None:
    """A record that the schema rejects has a fault of its form for the executable."""
    assert await code_of(stored) == "bad-request"
