"""The acceptance of milestone M5: appendix C of the specification, from the text to the report.

The specification, section 18, asks that the worked example of appendix C
gives the findings that the appendix states. This test goes the whole way
with the tools of the server and with Lean: it opens the text, gives the
reading of the reader `b1` with its argument map and its forms, runs the
checks of the tiers T3 and T4, and reads the report. The five findings of the
appendix are in the report, each with its check, its severity and its words.
"""

from pathlib import Path
from typing import Any, cast

import pytest
from mcp import Client
from mcp.types import CallToolResult, TextContent

from baroco_mcp import server
from tests import oracle
from tests.helpers import BINARY, settings

pytestmark = pytest.mark.anyio

Json = dict[str, Any]

READING: Json = oracle.WORKED_READING | {
    "units": oracle.WORKED_MAP_UNITS,
    "map": oracle.WORKED_MAP,
    "forms": oracle.WORKED_FORMS,
}
"""The reading of the reader `b1` (appendix C): the units, the answers, the argument map with
its two steps, the forms of the four propositions with the live alternative of the first
premise, and the gist."""

STATED = [
    ("LOG-GAP", "error", [(6, 7)]),
    ("LOG-ALT", "warn", [(0, 5)]),
    ("LOG-CIRCULAR", "note", [(7, 14)]),
    ("ARG-THESIS-OUT", "error", [(28, 33)]),
    ("READ-CLAIM-BARE", "warn", [(0, 5), (15, 26)]),
]
"""The findings of appendix C, in its order: the check, the severity, and the words of each
place. The fifth finding of the appendix has two places: the report has a finding for each."""

LIBERTIES = {
    "s1": ["tense-dropped"],
    "s2": ["tense-dropped", "donkey-as-universal", "conditional-as-material"],
}
"""The liberties that the verdict of each step rests on (appendix C)."""


def text_of(result: CallToolResult) -> str:
    """Return the text of a tool result."""
    (block,) = result.content
    assert isinstance(block, TextContent)
    return block.text


def places_of(findings: list[Json], check: str) -> list[tuple[str, tuple[int, int]]]:
    """Return the severity and the words of each finding of a check, in the order of the text."""
    return [
        (finding["severity"], (finding["span"][0], finding["span"][1]))
        for finding in findings
        if finding["check"] == check
    ]


async def test_appendix_c_gives_its_findings_from_the_text_to_the_report(tmp_path: Path) -> None:
    """The worked example of the specification has the five findings that appendix C states.

    The server runs Lean on the proof file of the second step: the step is
    valid by a proof of the tactic set. The first step has a countermodel with
    two things, and no countermodel with one thing.
    """
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.WORKED_EXAMPLE + "\n"})
        handle = str(opened.structured_content["doc"])
        put = await client.call_tool("reading_put", {"doc": handle, **READING})
        before = await client.call_tool("doc_status", {"doc": handle, "profile": "sceptic"})
        asked = {"doc": handle, "reader": "b1", "tiers": ["T3", "T4"], "profile": "sceptic"}
        checked = await client.call_tool("check", asked)
        after = await client.call_tool("doc_status", {"doc": handle, "profile": "sceptic"})
        report = await client.call_tool(
            "report", {"doc": handle, "format": "json", "profile": "sceptic"}
        )
        shown = await client.call_tool("report", {"doc": handle, "profile": "sceptic"})

    # The reading is accepted, and it leaves no obligation open.
    assert put.structured_content["accepted"]
    assert put.structured_content["open_total"] == 0
    # Before the checks of tier T4, the proof of the second step has no run: the next call is
    # `check`. After them, each finding is there, and the next call is `report`.
    assert before.structured_content["next"] == "check"
    assert after.structured_content["next"] == "report"

    # The verdicts (appendix C): the first step is not valid with the first reading of its
    # premise, and valid with the live alternative. The second step is valid.
    steps = {step["id"]: step for step in cast("list[Json]", checked.structured_content["steps"])}
    first, second = steps["s1"], steps["s2"]
    assert (first["verdict"], first["certificate"]) == ("invalid", "model")
    assert first["alternatives"] == [
        {"prop": "P1", "alt": 1, "verdict": "valid", "certificate": "table"}
    ]
    assert (second["verdict"], second["certificate"]) == ("valid", "script")
    assert {name: step["liberties"] for name, step in steps.items()} == LIBERTIES
    # The premises have a model, and so have the commitments of the author.
    assert first["consistency"] == second["consistency"] == "consistent"
    assert checked.structured_content["commitments"]["consistency"] == "consistent"
    # The server ran each proof file, and it keeps the run of the proof of the second step.
    assert not any(line.startswith("Proof files") for line in text_of(checked).splitlines())
    assert len(list((tmp_path / "docs").glob("*/proofs/*.json"))) == 1
    # The thesis rests on the first step, which is out.
    assert (first["label"], second["label"]) == ("out", "out")

    # The report has the five findings of the appendix.
    content = cast("Json", report.structured_content["report"])
    findings = [
        finding
        for paragraph in cast("list[Json]", content["paragraphs"])
        for finding in cast("list[Json]", paragraph["findings"])
    ]
    for check, severity, spans in STATED:
        assert places_of(findings, check) == [(severity, span) for span in spans], check
    # The report prints the situation with two events for the gap: no situation with one
    # thing refutes the step.
    (gap,) = [finding for finding in findings if finding["check"] == "LOG-GAP"]
    assert "The situation has 2 things: a and b." in gap["message"]
    assert "a is an event. b is an event." in gap["message"]
    # The step is valid with the reading that the reader gave as live, and the conclusion
    # then repeats the premise.
    (alternative,) = [finding for finding in findings if finding["check"] == "LOG-ALT"]
    assert "is valid if" in alternative["message"]
    (circular,) = [finding for finding in findings if finding["check"] == "LOG-CIRCULAR"]
    assert circular["message"].startswith("On the reading that makes the step s1 valid")
    (thesis,) = [finding for finding in findings if finding["check"] == "ARG-THESIS-OUT"]
    assert "the only step that concludes C1, s1, is out" in thesis["message"]
    # Each other finding of the report is the live alternative of the first sentence as the
    # reader gave it: a finding of tier T2 about the same words as the second finding.
    others = [
        finding for finding in findings if finding["check"] not in {name for name, *_ in STATED}
    ]
    assert [(finding["check"], finding["span"]) for finding in others] == [("DIFF-SCOPE", [0, 6])]
    assert content["document"] == []

    # The report says what tier T4 knows of the reading, and the text has each finding.
    (known,) = cast("list[Json]", content["validity"])
    assert (known["reader"], known["awaited"]) == ("b1", 0)
    lines = text_of(shown).splitlines()
    assert "- Tier T4: the readings of b1." in lines
    for check, severity, spans in STATED:
        for start, stop in spans:
            assert any(f" {check} {severity}, words [{start}, {stop}) " in line for line in lines)
