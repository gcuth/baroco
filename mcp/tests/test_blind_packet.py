"""The blind packet, with the server and the real executable.

A blind reader gets what it may see of a document from `blind_packet`, and
nothing else (the specification, section 9.2). These tests show that a reader
can make a reading from a packet, that a packet of a long document is a part
of the document, that each new reader gets a new name, and that a packet
holds nothing of the drafting session: no intent sheet, no reading of
another reader, no finding, no decision, no earlier version, no comment of
the author and no path.
"""

import json
from pathlib import Path
from typing import Any, cast

import anyio
import pytest
from mcp import Client
from mcp.types import CallToolResult, TextContent

from baroco_mcp import server, store
from tests import oracle
from tests.helpers import BINARY, REPO, annotation_of, long_draft, settings

pytestmark = pytest.mark.anyio

PROTOCOL = (REPO / "kit" / "protocols" / "read-blind.md").read_text(encoding="utf-8")
"""The protocol text of a blind reader."""

RECORD_LINE = "The record of the reader, for the argument reader of reading_put: "
"""The start of the line of a packet that has the record of the reader."""

PACKET_LIMIT = 40_000
"""The number of characters that the packet of a request with no paragraph stays below."""


def text_of(result: CallToolResult) -> str:
    """Return the text of a tool result that has one text block."""
    (block,) = result.content
    assert isinstance(block, TextContent)
    return block.text


def content_of(result: CallToolResult) -> dict[str, Any]:
    """Return the structured content of a tool result."""
    assert not result.is_error, text_of(result)
    return cast("dict[str, Any]", result.structured_content)


async def test_a_blind_reader_makes_a_reading_from_a_packet(tmp_path: Path) -> None:
    """The packet has the protocol, the text, the words and the obligations of the document.

    The reader gives the record of the packet to `reading_put`, with a reading
    that it can make from the packet only.
    """
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.WORKED_EXAMPLE + "\n"})
        handle = content_of(opened)["doc"]
        packet = await client.call_tool("blind_packet", {"doc": handle})
        words = await client.call_tool("words", {"doc": handle, "paras": ["p01"]})
        obligations = await client.call_tool("obligations", {"doc": handle})
        record = content_of(packet)["reader"]
        put = await client.call_tool(
            "reading_put",
            {
                "doc": handle,
                "reader": record,
                "units": oracle.WORKED_UNITS,
                "chains": oracle.WORKED_CHAINS,
                "answers": oracle.WORKED_ANSWERS,
                "gist": oracle.WORKED_GIST,
            },
        )
        status = await client.call_tool("doc_status", {"doc": handle})
        report = await client.call_tool("report", {"doc": handle})
    content, text = content_of(packet), text_of(packet)
    assert record == {
        "id": "b1",
        "role": "blind",
        "independence": "fresh",
        "saw": ["text", "words"],
    }
    assert (content["level"], content["paras"]) == ("words", ["p01"])
    assert (content["before"], content["later"]) == ([], [])
    lines = text.splitlines()
    # The record is in the text too, for a reader that reads the text only.
    assert (
        json.loads(next(line for line in lines if line.startswith(RECORD_LINE))[len(RECORD_LINE) :])
        == record
    )
    assert PROTOCOL.strip() in text
    assert oracle.WORKED_EXAMPLE in lines
    # The packet has the word table that `words` gives and the obligations that `obligations`
    # gives.
    assert all(line in lines for line in text_of(words).splitlines()[1:])
    asked = text_of(obligations).splitlines()
    assert sum(1 for line in asked if line.startswith("O:")) == len(oracle.WORKED_ANSWERS) + 4
    assert all(line in lines for line in asked if line.startswith(("O:", "Obligations:")))
    # The reading of the reader of the packet is accepted, and it answers each obligation.
    assert (content_of(put)["accepted"], content_of(put)["open_total"]) == (True, 0)
    assert content_of(status)["paras"][0]["layers"]["reading"] == {"b1": "current"}
    assert "- b1: role blind, independence fresh; saw text, words." in text_of(report).splitlines()


async def test_a_new_reader_is_a_reader_of_the_version_before_its_first_reading(
    tmp_path: Path,
) -> None:
    """The workspace has an empty reading for a new reader, and each version keeps the name."""
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.UPTAKE_DRAFT.source})
        first = content_of(opened)["doc"]
        packet = await client.call_tool("blind_packet", {"doc": first, "level": "syntax"})
        status = await client.call_tool("doc_status", {"doc": first})
        changed = "\n\n".join(oracle.UPTAKE_CHANGED) + "\n"
        revised = await client.call_tool("doc_revise", {"doc": first, "text": changed})
        second = content_of(revised)["doc"]
        later = await client.call_tool("blind_packet", {"doc": second})
        old = await client.call_tool("blind_packet", {"doc": first})
    record = content_of(packet)["reader"]
    assert (record["id"], record["saw"]) == ("b1", ["text", "words", "syntax"])
    assert store.load_reading(tmp_path, first, "b1") == {
        "schema": "baroco/0.1",
        "paras": {},
        "reader": record,
        "chains": [],
        "units": [],
        "answers": {},
    }
    # The reading of the reader has no unit and no answer: this is no fault.
    lines = text_of(status).splitlines()
    assert "Layer reading of the reader b1: absent for p01, p02." in lines
    assert content_of(status).get("next") != "reading_put"
    # The next version has the reading, so its next blind reader gets another name.
    assert content_of(revised)["stale_readings"] == []
    assert content_of(later)["reader"]["id"] == "b2"
    assert sorted(store.load_readings(tmp_path, second)) == ["b1", "b2"]
    assert sorted(store.load_readings(tmp_path, first)) == ["b1"]
    # A packet is for the last version only.
    assert old.is_error
    assert "is not the last version of the document" in text_of(old)


async def test_new_readers_at_the_same_time_get_different_names(tmp_path: Path) -> None:
    """Two fresh agents can ask for a packet at the same time: each gets its own name."""
    results: list[CallToolResult] = []
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.WORKED_EXAMPLE + "\n"})
        handle = content_of(opened)["doc"]

        async def ask() -> None:
            results.append(await client.call_tool("blind_packet", {"doc": handle}))

        async with anyio.create_task_group() as group:
            for _ in range(4):
                group.start_soon(ask)
    names = sorted(content_of(result)["reader"]["id"] for result in results)
    assert names == ["b1", "b2", "b3", "b4"]
    assert sorted(store.load_readings(tmp_path, handle)) == names


async def test_a_reader_reads_a_long_document_in_more_than_one_packet(tmp_path: Path) -> None:
    """The first packet has the first paragraphs. The reader asks for the later ones by id."""
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": long_draft()})
        handle = content_of(opened)["doc"]
        sizes = {para["id"]: para["words"] for para in content_of(opened)["paras"]}
        first = await client.call_tool("blind_packet", {"doc": handle})
        start = content_of(first)
        reader = start["reader"]["id"]
        following = start["next"]
        second = await client.call_tool(
            "blind_packet", {"doc": handle, "reader": reader, "paras": following}
        )
        unknown = await client.call_tool(
            "blind_packet", {"doc": handle, "reader": "b9", "paras": following}
        )
    order = list(sizes)
    count = len(start["paras"])
    # The first packet has the paragraphs from the start that have 500 words or fewer together.
    assert start["paras"] == order[:count]
    assert start["later"] == order[count:]
    assert sum(sizes[para] for para in start["paras"]) <= 500  # noqa: PLR2004
    assert sum(sizes[para] for para in order[: count + 1]) > 500  # noqa: PLR2004
    assert len(text_of(first)) < PACKET_LIMIT
    # The packet names the paragraphs of the next packet, by the same rule.
    assert following == order[count : count + len(following)]
    assert sum(sizes[para] for para in following) <= 500  # noqa: PLR2004
    assert (
        f'The next packet: call blind_packet with the reader "{reader}" and the paragraphs '
        f"{', '.join(following)}."
    ) in text_of(first).splitlines()
    # The next packet is for the same reader. It starts at its first paragraph: the reader has
    # the text of the first packet, so a long document does not come again in each packet.
    more = content_of(second)
    assert more["reader"] == start["reader"]
    assert (more["paras"], more["before"]) == (following, [])
    assert more["later"] == order[count + len(following) :]
    assert f"## {order[0]} (para)" not in text_of(second)
    assert text_of(second).count("Words:") == len(following)
    assert len(text_of(second)) < PACKET_LIMIT
    # The workspace has one reader: one more packet makes no new reader.
    assert sorted(store.load_readings(tmp_path, handle)) == [reader]
    assert unknown.is_error
    assert (
        'There is no reader "b9" with a reading of this version. The readers with a reading '
        f"are: {reader}."
    ) in text_of(unknown)


FIRST = oracle.WORKED_EXAMPLE
SECOND = (
    "We delve into the matter, as <!-- xcanarycomment: the first argument --> noted above. "
    "Of course it holds."
)
REMOVED = "The word xcanaryearlier is in the first version only."
WAIVER = "<!-- baroco: allow STY-W02 because xcanarysource is the reason of the author -->"
DRAFT = f"{FIRST}\n\n{SECOND} {REMOVED}\n\n{WAIVER}\nWe delve again.\n"
REVISED = f"{FIRST}\n\n{SECOND}\n\n{WAIVER}\nWe delve again.\n"

CANARIES = (
    "xcanarycomment",
    "xcanaryearlier",
    "xcanarysource",
    "xcanarydecision",
    "xcanarysyntax",
    "xcanaryreading",
    "xcanarywhy",
    "xcanaryintent",
    "xcanarypath",
    "authorx",
    "parserx",
)
"""A word for each thing of the drafting session that a packet must not hold."""


async def test_a_packet_holds_nothing_of_the_drafting_session(tmp_path: Path) -> None:
    """A packet has no intent, no comment, no earlier text, no decision, no reading, no path.

    The workspace of the test has each of these things with a word that is in
    no other place. No packet has one of the words. The packets do have the
    text of the last version and the rows of the syntax annotation.
    """
    workspace = tmp_path / "xcanarypath"
    author = {"id": "authorx", "role": "author", "independence": "shared", "saw": ["intent"]}
    chains = [oracle.WORKED_CHAINS[0] | {"label": "xcanaryreading"}]
    answers = oracle.WORKED_ANSWERS | {
        "O:p01:REF:21": {
            "type": "chain",
            "chain": "e1",
            "alts": [{"type": "generic", "status": "live", "why": "xcanarywhy"}],
        },
        "O:p02:BACK:6": {"target": None},
    }
    async with Client(server.build_server(settings(BINARY, workspace))) as client:
        opened = await client.call_tool("doc_open", {"text": DRAFT})
        first = content_of(opened)["doc"]
        finding = content_of(opened)["findings"][0]["id"]
        await client.call_tool(
            "finding_set",
            {"doc": first, "finding": finding, "status": "waived", "reason": "xcanarydecision"},
        )
        table = await client.call_tool("words", {"doc": first, "paras": ["p01"]})
        rows = "# xcanarysyntax: a note of the reader\n" + annotation_of(
            content_of(table)["paras"][0]["words"]
        )
        annotated = await client.call_tool(
            "syntax_put", {"doc": first, "para": "p01", "reader": "parserx", "conllu": rows}
        )
        read = await client.call_tool(
            "reading_put",
            {
                "doc": first,
                "reader": author,
                "units": oracle.WORKED_UNITS,
                "chains": chains,
                "answers": answers,
            },
        )
        revised = await client.call_tool("doc_revise", {"doc": first, "text": REVISED})
        second = content_of(revised)["doc"]
        sheet = await client.call_tool(
            "intent_put",
            {
                "doc": second,
                "thesis": {"gloss": "xcanaryintent: the first cause exists."},
                "referents": {"O:p01:REF:21": {"para": "p01", "span": [16, 17]}},
            },
        )
        report = await client.call_tool("report", {"doc": second})
        packets = [
            await client.call_tool("blind_packet", {"doc": second}),
            await client.call_tool("blind_packet", {"doc": second, "level": "syntax"}),
            await client.call_tool(
                "blind_packet", {"doc": second, "reader": "b1", "paras": ["p02"], "level": "syntax"}
            ),
        ]
    # The workspace has each thing that a packet must not hold.
    assert content_of(annotated)["accepted"] is True
    assert content_of(read)["accepted"] is True
    assert content_of(sheet)["accepted"] is True
    stored = "".join(
        path.read_text(encoding="utf-8") for path in sorted(workspace.rglob("*")) if path.is_file()
    )
    assert all(word in stored + str(workspace) for word in CANARIES)
    # The report for the drafting session has the decision and the readers.
    assert all(word in text_of(report) for word in ("xcanarydecision", "authorx", "parserx"))
    for packet in packets:
        seen = text_of(packet) + json.dumps(content_of(packet), ensure_ascii=False)
        assert [word for word in CANARIES if word in seen] == []
        assert str(tmp_path) not in seen
        assert "@v0" not in seen
        assert "F-00" not in seen
        assert "reading" not in content_of(packet)
    # The readers of the packets are new readers.
    assert [content_of(packet)["reader"]["id"] for packet in packets] == ["b1", "b2", "b1"]
    # The packets have the text of the last version, without the comment of the author.
    whole = text_of(packets[1]).splitlines()
    assert FIRST in whole
    assert "We delve into the matter, as  noted above. Of course it holds." in whole
    assert 'O:p02:BACK:6 [6, 8) What does "as  noted" point at?' in whole
    assert "We delve again." in whole
    # At the level `syntax`, the packet has the rows of the annotation, and no comment of
    # its reader.
    assert "1\tEvery\tevery\tNOUN\t_\t_\t2\tnsubj\t_\t_" in whole
    assert "Syntax:" not in text_of(packets[0])
