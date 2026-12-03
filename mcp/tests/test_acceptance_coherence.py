"""The acceptance of milestone M4: coherence.

The specification, section 18, gives two conditions. The first is the
threshold of M4 on the evaluation set E3. Its readers are model sessions, so
the owner measures it (`eval/README.md`). The second is that the background
probe lists the technical terms of a fixture exactly. This test is for the
second condition.
"""

import json
from pathlib import Path
from typing import Any, cast

import pytest
from mcp.client import Client

from baroco_mcp import server
from tests import oracle
from tests.helpers import BINARY, BLIND, PROFILES, complete_reading, settings

pytestmark = pytest.mark.anyio

Json = dict[str, Any]

TERMS = ["cause", "effect", "motive", "faculty"]
"""The technical terms of the fixture, in the order of their first uses in its text."""

BACKGROUND = ["faculty", "qualia", "effect", "cause", "motive", "supervenience"]
"""The background terms of the profile of the test: each term of the fixture, in another
order, and two terms that the text does not use."""


async def test_the_background_probe_lists_the_technical_terms_of_a_fixture(tmp_path: Path) -> None:
    """The probe lists each technical term that a text uses with no definition, and no other.

    The reader of the test takes each term of the text as known. The profile
    knows these terms and two more. The finding of the probe has the terms of
    the text in the order of their first uses, and the checks give no finding
    of a term: a reader with this background has what the text needs.
    """
    profiles = tmp_path / "profiles"
    profiles.mkdir()
    shipped = json.loads((PROFILES / "specialist.json").read_text(encoding="utf-8"))
    profile = shipped | {"background": BACKGROUND}
    (profiles / "specialist.json").write_text(json.dumps(profile), encoding="utf-8")
    chosen = settings(BINARY, tmp_path / "home", profiles=profiles)
    async with Client(server.build_server(chosen)) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.CIRCLE_DRAFT.source})
        handle = cast("Json", opened.structured_content)["doc"]
        register = {"register": dict.fromkeys(TERMS, "technical")}
        await client.call_tool("lexicon", {"op": "put", "entries": register, "reader": "b1"})
        listed = await client.call_tool("obligations", {"doc": handle})
        obligations = cast("list[Json]", cast("Json", listed.structured_content)["obligations"])
        units, answers = complete_reading(obligations)
        reading = {"reader": BLIND | {"id": "b1"}, "units": units, "answers": answers}
        put = await client.call_tool("reading_put", {"doc": handle, **reading})
        checked = await client.call_tool("check", {"doc": handle, "reader": "b1", "tiers": ["T3"]})
    assert cast("Json", put.structured_content)["open_total"] == 0
    # The text has a question of the kind `TERM` at the first use of each term.
    assert [item["term"] for item in obligations if item["kind"] == "TERM"] == TERMS
    content = cast("Json", checked.structured_content)
    assert (content["profile"], content["blocked"]) == ("specialist", [])
    probes = [item for item in content["findings"] if item["check"] == "READ-BACKGROUND"]
    (probe,) = probes
    assert probe["evidence"] == {"terms": TERMS}
    assert probe["severity"] == "note"
    assert "para" not in probe
    assert not any(item["check"].startswith("READ-TERM-") for item in content["findings"])
