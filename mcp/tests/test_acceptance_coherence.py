"""Acceptance tests for coherence (tier T3).

Coherence has two acceptance conditions. The first is the coherence threshold
on the evaluation set E3: definition, promise and supposition defects are
detected at a rate of at least 0.80. Its readers are model sessions, so the
owner measures it (`eval/README.md`). The second is that the background probe
lists the technical terms of a fixture exactly. These tests are for the
second condition, and for the time of the checks of the tier on a draft of
5,000 words.
"""

import json
import re
import time
from pathlib import Path
from typing import Any, cast

import pytest
from mcp.client import Client

from baroco_mcp import server
from tests import oracle
from tests.helpers import (
    BINARY,
    BLIND,
    PROFILES,
    WORDS,
    complete_reading,
    long_draft,
    settings,
)

pytestmark = pytest.mark.anyio

Json = dict[str, Any]

TERMS = ["cause", "effect", "motive", "faculty"]
"""The technical terms of the fixture, in the order of their first uses in its text."""

BACKGROUND = ["faculty", "qualia", "effect", "cause", "motive", "supervenience"]
"""The background terms of the profile of the test: each term of the fixture, in another
order, and two terms that the text does not use."""

SECONDS = 3.0
"""The time limit of the performance condition: `check` at tier T3 on 5,000 words."""

LONG_WORD = 9
"""The smallest number of letters of a word that the performance test gives the register
`technical`."""

ATTACK_EACH = 7
"""In the reading of the performance test, one step in this number attacks the step before
it."""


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


def mapped(units: list[Json]) -> tuple[list[Json], Json]:
    """Return the units of a reading with an argument map of them.

    Each unit expresses a proposition of its own. Each paragraph has a step
    from its first units to its last one, some steps attack the step before
    them, and the conclusion of the last step is the thesis.
    """
    given = [unit | {"props": [f"P{number}"]} for number, unit in enumerate(units)]
    props = {
        f"P{number}": {"gloss": f"What the unit {number} says."} for number in range(len(units))
    }
    steps: list[Json] = []
    for number, para in enumerate(dict.fromkeys(unit["para"] for unit in given)):
        *prems, concl = [unit["props"][0] for unit in given if unit["para"] == para]
        steps.append(
            {
                "id": f"s{number}",
                "prems": prems,
                "concl": concl,
                "mode": "defeasible",
                "marker": None,
                "ctx": "root",
                "scheme": "example",
            }
        )
    attacks = [
        {
            "id": f"a{number}",
            "src": steps[number]["id"],
            "tgt": steps[number - 1]["id"],
            "how": "rebut",
        }
        for number in range(1, len(steps), ATTACK_EACH)
    ]
    return given, {"props": props, "steps": steps, "attacks": attacks, "thesis": steps[-1]["concl"]}


async def test_the_checks_of_the_coherence_read_a_draft_of_5000_words_in_time(
    tmp_path: Path,
) -> None:
    """Each tool with the checks of tier T3 ends in time for a draft of more than 5,000 words.

    The lexicon has technical terms of the draft. Two readers give a complete
    reading with chains and with an argument map: a proposition for each
    unit, a step for each paragraph, attacks and a thesis. The tools are
    `check` for each profile, `reader_state` at the last unit, `doc_status`
    and `report`.
    """
    text = long_draft()
    words = set(re.findall(r"[a-z]+", text.lower()))
    terms = sorted(word for word in words if len(word) >= LONG_WORD)[:25]
    elapsed: dict[str, float] = {}
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:

        async def timed(name: str, tool: str, arguments: Json) -> Json:
            """Call a tool, keep its time under a name, and give its structured content."""
            started = time.monotonic()
            result = await client.call_tool(tool, arguments)
            elapsed[name] = time.monotonic() - started
            assert not result.is_error, result.content
            return cast("Json", result.structured_content)

        opened = cast(
            "Json", (await client.call_tool("doc_open", {"text": text})).structured_content
        )
        handle = str(opened["doc"])
        assert sum(para["words"] for para in opened["paras"]) >= WORDS
        register = {"register": dict.fromkeys(terms, "technical")}
        await client.call_tool("lexicon", {"op": "put", "entries": register, "reader": "b1"})
        listed = await client.call_tool("obligations", {"doc": handle})
        obligations = cast("list[Json]", cast("Json", listed.structured_content)["obligations"])
        assert sum(1 for item in obligations if item["kind"] == "TERM") == len(terms)
        units, answers = complete_reading(obligations)
        given, own = mapped(units)
        chains = [
            {
                "id": f"e{number}",
                "label": "a thing",
                "kind": "other",
                "mentions": [
                    {"para": unit["para"], "span": [unit["span"][0], unit["span"][0] + 1]}
                    for unit in units[number::40]
                ],
            }
            for number in range(40)
        ]
        for reader in ("b1", "b2"):
            reading = {
                "reader": BLIND | {"id": reader},
                "chains": chains,
                "units": given,
                "answers": answers,
                "map": own,
            }
            put = cast(
                "Json",
                (
                    await client.call_tool("reading_put", {"doc": handle, **reading})
                ).structured_content,
            )
            assert put["accepted"]
            assert put["open_total"] == 0
        for profile in ("specialist", "layperson", "sceptic"):
            arguments = {"doc": handle, "reader": "b1", "tiers": ["T3"], "profile": profile}
            checked = await timed(f"check for {profile}", "check", arguments)
            assert checked["blocked"] == []
            assert len(checked["steps"]) == len(own["steps"])
            assert checked["findings_total"] > len(terms)
        state = {"doc": handle, "reader": "b1", "profile": "sceptic", "at": given[-1]["id"]}
        await timed("reader_state", "reader_state", state)
        status = await timed("doc_status", "doc_status", {"doc": handle})
        report = await timed("report", "report", {"doc": handle, "format": "json"})
    tiers = {item["tier"]: item for item in status["tiers"]}
    assert tiers["T3"]["findings"] > 0
    assert [item["reader"] for item in report["report"]["coherence"]["readings"]] == ["b1", "b2"]
    slow = {name: f"{seconds:.2f}" for name, seconds in elapsed.items() if seconds >= SECONDS}
    assert not slow, f"seconds for a draft of 5,000 words: {slow}"
