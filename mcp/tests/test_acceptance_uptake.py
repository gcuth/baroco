"""Acceptance tests for uptake (tier T2).

Uptake has two acceptance conditions. The first is the uptake threshold on
the evaluation set E3: reference and attribution defects are detected at a
rate of at least 0.60. Its readers are model sessions, so the owner measures
it (`eval/README.md`). The second is that a blind reader started from the
kit completes a document of 1,000 words without seeing any file. These
tests are for the second condition, and for the time of the checks of the
tier on a draft of 5,000 words.

A test cannot start a model. The blind reader of the test is a program that
has what a subagent of the kit has: the handle of the document, and the five
tools of its protocol. It reads the text of each result, and not the
structured content, because the documents of a client do not say that a model
gets the structured content. Its answers have the form of each kind and say
nothing about the words: the test shows that the tools and the texts are
enough to complete a reading, and not that a reading is correct.
"""

import json
import re
import time
from collections.abc import Awaitable, Callable
from pathlib import Path
from typing import Any, cast

import pytest
from mcp.client import Client
from mcp.types import TextContent

from baroco_mcp import server, store
from tests import oracle_state
from tests.helpers import (
    BINARY,
    BLIND,
    PROTOCOL_TOOLS,
    REPO,
    WORDS,
    complete_reading,
    long_draft,
    settings,
)

pytestmark = pytest.mark.anyio

Json = dict[str, Any]
Ask = Callable[[str, Json], Awaitable[str]]
"""A call of a tool by a blind reader: the name of the tool and its arguments. The result
is the text of the result of the tool, and nothing else."""

SECONDS = 2.0
"""The time limit of the performance condition: the same limit as for `doc_open`."""

LENGTH = 1000
"""The number of words of the document of the condition."""

RESULT_LIMIT = 40_000
"""The number of characters that a text for a subagent stays below (`test_kit.py`)."""

CANARY = "zebrafinch"
"""A word of the intent sheet that is in no passage: a blind reader must not see it."""

DOCUMENT = "".join(
    (REPO / "eval" / "corpora" / "e3" / f"{number:02d}.md").read_text(encoding="utf-8") + "\n"
    for number in range(1, 6)
)
"""Five passages of the evaluation set E3: ten paragraphs of argumentative prose."""

RECORD = "The record of the reader, for the argument reader of reading_put: "
"""The start of the line of a packet that has the record of the reader."""

OBLIGATION = re.compile(r"^(O:(p\d+):([A-Z]+):\d+) \[(\d+), (\d+)\) (.+)$", re.MULTILINE)
"""The line of an obligation in a packet: its id, its paragraph, its kind, its words and its
question."""

NEXT = re.compile(
    r'^The next packet: call blind_packet with the reader "([a-z0-9-]+)" and the paragraphs '
    r"(.+)\.$",
    re.MULTILINE,
)
"""The line of a packet that says how to get the next packet."""


async def read_as_a_blind_reader(ask: Ask, handle: str) -> None:
    """Read a document to its end with the tools of a blind reader.

    The reader has the handle and nothing else. It does what the protocol
    text says: it gets a packet, gives a unit for each sentence and an answer
    to each other obligation of the packet, gives each unit a proposition of
    the argument map, gets the next packet as the packet says, and gives the
    gist and the thesis of the map after the last paragraph.
    """
    forms = await ask("guide", {"topic": "usage", "section": "Readings"})
    assert '| `STANCE` | `{"support": [<unit ids>]}`' in forms
    assert '"map": {"props": {"P1": {"gloss": "Each event has some cause."' in forms
    packet = await ask("blind_packet", {"doc": handle})
    units: list[Json] = []
    while True:
        assert "# Protocol: read as a blind reader" in packet
        reader = json.loads(packet.split(RECORD, 1)[1].splitlines()[0])
        obligations = [
            {
                "id": name,
                "para": para,
                "kind": kind,
                "span": [int(start), int(stop)],
                "question": question,
            }
            for name, para, kind, start, stop, question in OBLIGATION.findall(packet)
        ]
        assert obligations
        bare, answers = complete_reading(obligations)
        given = [unit | {"props": [f"P_{unit['id']}"]} for unit in bare]
        props = {name: {"gloss": "What the unit says."} for unit in given for name in unit["props"]}
        units += given
        result = await ask(
            "reading_put",
            {
                "doc": handle,
                "reader": reader,
                "units": given,
                "answers": answers,
                "map": {"props": props},
            },
        )
        assert result.startswith(f"Accepted the reading of the reader {reader['id']}: ")
        assert re.search(r"^Obligations: \d+ \(.+\)\. Open: 0\.$", result, flags=re.MULTILINE)
        following = NEXT.search(packet)
        if following is None:
            break
        packet = await ask(
            "blind_packet",
            {"doc": handle, "reader": following[1], "paras": following[2].split(", ")},
        )
    gist = {"thesis": units[0]["id"], "supports": [units[1]["id"]], "unargued": []}
    thesis = {"thesis": units[0]["props"][0]}
    result = await ask(
        "reading_put", {"doc": handle, "reader": reader, "gist": gist, "map": thesis}
    )
    assert result.startswith(f"Accepted the reading of the reader {reader['id']}: ")


async def test_a_blind_reader_completes_a_document_of_1000_words(tmp_path: Path) -> None:
    """A reader with the handle and five tools reads a document to its end.

    The reader calls the tools of its protocol only. Each text that it gets is
    small enough for one result, and no text has a word of the intent sheet
    or the path of a file of the workspace.
    """
    workspace = tmp_path / "home"
    calls: list[str] = []
    texts: list[str] = []
    async with Client(server.build_server(settings(BINARY, workspace))) as client:
        opened = await client.call_tool("doc_open", {"text": DOCUMENT})
        content = cast("Json", opened.structured_content)
        handle = str(content["doc"])
        paras = [para["id"] for para in content["paras"]]
        assert sum(para["words"] for para in content["paras"]) >= LENGTH
        sheet = {"thesis": {"gloss": f"The {CANARY} sings."}, "terms": {CANARY: "a small bird"}}
        accepted = await client.call_tool("intent_put", {"doc": handle, **sheet})
        assert cast("Json", accepted.structured_content)["accepted"]

        async def ask(tool: str, arguments: Json) -> str:
            """Call a tool as the blind reader, and give the text of its result only."""
            calls.append(tool)
            result = await client.call_tool(tool, arguments)
            (block,) = result.content
            assert isinstance(block, TextContent)
            assert not result.is_error, block.text
            texts.append(block.text)
            return block.text

        await read_as_a_blind_reader(ask, handle)
        status = cast(
            "Json", (await client.call_tool("doc_status", {"doc": handle})).structured_content
        )
        listed = await client.call_tool("report", {"doc": handle, "format": "json"})
        report = cast("Json", listed.structured_content)["report"]

    # The reader used the tools of its protocol, and no other tool.
    assert set(calls) <= PROTOCOL_TOOLS["read-blind"]
    assert {"guide", "blind_packet", "reading_put"} <= set(calls)
    assert calls.count("blind_packet") > 1
    # Each text is small enough for one result. No text has a word of the intent sheet, the
    # path of the workspace or the name of a file of a record.
    assert max(len(text) for text in texts) < RESULT_LIMIT
    assert not any(CANARY in text for text in texts)
    assert not any(str(tmp_path) in text or ".json" in text for text in texts)
    # The reading is complete: the reader read each paragraph, and no obligation is open.
    (reader,) = report["readers"]
    assert reader == BLIND | {"id": "b1"}
    (reading,) = report["readings"]
    assert reading["scope"] == paras
    assert reading["stale"] == []
    assert not any(kind["open"] for kind in reading["obligations"])
    assert sum(kind["total"] for kind in reading["obligations"]) > len(paras)
    assert status["open_obligations"] == [{"reader": "b1", "open": 0}]
    assert all(para["layers"]["reading"] == {"b1": "current"} for para in status["paras"])
    # The reading has no fault of its form and no gap, and the reader gave a gist. The checks
    # of tier T3 read what the reading says about the text: the answers of this reader name
    # no unit, so a promise or a question of the text has a finding of that tier.
    found = [item for group in report["paragraphs"] for item in group["findings"]]
    checks = {item["check"] for item in [*found, *report["document"]]} - set(oracle_state.CHECKS)
    assert not any(check.startswith(("READ-", "OBL-")) for check in checks)
    stored = store.load_reading(workspace, handle, "b1")
    assert stored is not None
    assert cast("Json", stored["gist"])["thesis"] == "u_p01_0"
    # The reading has the argument map: a proposition for each unit, and the thesis.
    own = cast("Json", stored["map"])
    assert own["thesis"] == "P_u_p01_0"
    assert len(own["props"]) == len(cast("list[Json]", stored["units"]))


async def test_the_checks_of_the_tier_read_a_draft_of_5000_words_in_time(tmp_path: Path) -> None:
    """Each tool of the tier ends in time for a draft of more than 5,000 words.

    The tools are `obligations`, `reading_put` with a complete reading of the
    draft, and with the readings of two readers `diff`, `doc_status` and
    `report`.
    """
    elapsed: dict[str, float] = {}
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:

        async def timed(tool: str, arguments: Json) -> Json:
            """Call a tool, keep its time, and give its structured content."""
            started = time.monotonic()
            result = await client.call_tool(tool, arguments)
            elapsed[tool] = time.monotonic() - started
            assert not result.is_error, result.content
            return cast("Json", result.structured_content)

        opened = cast(
            "Json", (await client.call_tool("doc_open", {"text": long_draft()})).structured_content
        )
        handle = str(opened["doc"])
        assert sum(para["words"] for para in opened["paras"]) >= WORDS
        listed = await timed("obligations", {"doc": handle})
        units, answers = complete_reading(cast("list[Json]", listed["obligations"]))
        first = {"doc": handle, "reader": BLIND | {"id": "b1"}, "units": units, "answers": answers}
        second = first | {"reader": BLIND | {"id": "b2"}}
        assert (await client.call_tool("reading_put", second)).structured_content
        put = await timed("reading_put", first)
        assert put["accepted"]
        assert put["open_total"] == 0
        await timed("diff", {"doc": handle, "a": "b1", "b": "b2"})
        await timed("doc_status", {"doc": handle})
        report = await timed("report", {"doc": handle, "format": "json"})
    assert len(report["report"]["readings"]) == 2  # noqa: PLR2004 - the two readers
    assert set(elapsed) == {"obligations", "reading_put", "diff", "doc_status", "report"}
    slow = {tool: f"{seconds:.2f}" for tool, seconds in elapsed.items() if seconds >= SECONDS}
    assert not slow, f"seconds for a draft of 5,000 words: {slow}"
