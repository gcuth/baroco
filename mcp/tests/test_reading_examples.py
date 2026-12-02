"""The decoder of the executable and the schema agree on each example of a reading.

`fixtures/schema/reading` holds records of readings: valid ones and invalid
ones. A schema test checks them against `schema/reading.json`. This test
sends each one to `reading_put` as the stored reading of its reader. The
executable must reject each invalid record for its form, and it must not
reject a valid record for its form.
"""

import json
from typing import Any, cast

import pytest

from baroco_mcp import JSON, procs
from tests import oracle
from tests.helpers import BINARY, REPO

pytestmark = pytest.mark.anyio

EXAMPLES = REPO / "fixtures" / "schema" / "reading"
READERS: dict[str, dict[str, JSON]] = {
    "b1": {"id": "b1", "role": "blind", "independence": "fresh", "saw": ["text", "words"]},
    "a1": {"id": "a1", "role": "author", "independence": "shared", "saw": ["text"]},
}
"""A correct record for each reader of the examples."""


def examples(kind: str) -> list[Any]:
    """Return one test parameter for each example of the kind `valid` or `invalid`: its record."""
    return [
        pytest.param(json.loads(path.read_text(encoding="utf-8")), id=path.stem)
        for path in sorted((EXAMPLES / kind).glob("*.json"))
    ]


async def code_of(stored: dict[str, Any]) -> str | None:
    """Return the code with which `reading_put` rejects an example as a stored reading.

    The request has a correct record of the reader of the example, so a fault
    of the form can only be a fault of the stored reading. The result is
    `None` if the executable gives a result.
    """
    reader: object = stored.get("reader")
    name = str(cast("dict[str, object]", reader).get("id")) if isinstance(reader, dict) else ""
    request = oracle.reading_request(
        oracle.WORKED_DRAFT,
        oracle.STARTING,
        {"reader": READERS.get(name, READERS["b1"])},
        stored=stored,
    )
    try:
        await procs.call(BINARY, "reading_put", request, timeout=30)
    except procs.Rejected as rejection:
        return rejection.code
    return None


@pytest.mark.parametrize("stored", examples("valid"))
async def test_the_executable_reads_a_valid_record(stored: dict[str, Any]) -> None:
    """A record that the schema accepts has no fault of its form for the executable."""
    assert await code_of(stored) != "bad-request"


@pytest.mark.parametrize("stored", examples("invalid"))
async def test_the_executable_rejects_an_invalid_record(stored: dict[str, Any]) -> None:
    """A record that the schema rejects has a fault of its form for the executable."""
    assert await code_of(stored) == "bad-request"
