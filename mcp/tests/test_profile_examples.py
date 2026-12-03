"""The decoder of the executable and the schema agree on each example of a profile.

`fixtures/schema/profile` holds profile documents: valid ones and invalid
ones. A schema test checks them against `schema/profile.json`. This test
sends each one to `reader_state` as the profile of the request. The
executable must reject each invalid document for its form, and it must not
reject a valid document for its form. The profiles of the repository are
valid examples too.
"""

import json
from typing import Any

import pytest

from baroco_mcp import procs
from tests import oracle
from tests.helpers import BINARY, PROFILES, REPO

pytestmark = pytest.mark.anyio

EXAMPLES = REPO / "fixtures" / "schema" / "profile"


def examples(kind: str) -> list[Any]:
    """Return one test parameter for each example of the kind `valid` or `invalid`."""
    return [
        pytest.param(json.loads(path.read_text(encoding="utf-8")), id=path.stem)
        for path in sorted((EXAMPLES / kind).glob("*.json"))
    ]


def shipped() -> list[Any]:
    """Return one test parameter for each profile of the repository."""
    return [
        pytest.param(json.loads(path.read_text(encoding="utf-8")), id=path.stem)
        for path in sorted(PROFILES.glob("*.json"))
    ]


async def code_of(profile: object) -> str | None:
    """Return the code with which `reader_state` rejects a request with a profile.

    The request is that of a golden case with a result, so a fault of the
    form can only be a fault of the profile. The result is `None` if the
    executable gives a result.
    """
    stored = oracle.reading_put(oracle.STATE_DRAFT, oracle.STATE_LEXICON, oracle.STATE_READING)
    request = oracle.reader_state_request(
        oracle.STATE_DRAFT,
        oracle.STATE_LEXICON,
        {"b1": stored["reading"]},
        reader="b1",
        profile=profile,
        at="u1",
    )
    try:
        await procs.call(BINARY, "reader_state", request, timeout=30)
    except procs.Rejected as rejection:
        return rejection.code
    return None


@pytest.mark.parametrize("profile", [*examples("valid"), *shipped()])
async def test_the_executable_reads_a_valid_profile(profile: object) -> None:
    """The executable gives a result for a profile that the schema accepts."""
    assert await code_of(profile) is None


@pytest.mark.parametrize("profile", examples("invalid"))
async def test_the_executable_rejects_an_invalid_profile(profile: object) -> None:
    """A profile that the schema rejects has a fault of its form for the executable."""
    assert await code_of(profile) == "bad-request"
