"""The acceptance of milestone M1: words and lexical style.

The specification, section 18, gives the conditions. A session uses each tool
of the milestone on one document, the worked example of appendix C gives a
report, a draft of 5,000 words opens in less than 2 seconds, and the two
documents for a user describe each tool.
"""

import re
import time
from pathlib import Path
from typing import Any

import pytest
from mcp.client import Client
from mcp.types import TextContent

from baroco_mcp import procs, server
from tests import oracle
from tests.helpers import BINARY, PENDING_TOOLS, REPO, settings

pytestmark = pytest.mark.anyio

WORDS = 5000
"""The size of the draft of the performance condition, in words."""

SECONDS = 2.0
"""The time limit of the performance condition."""

TOOLS = {
    "guide",
    "doc_open",
    "doc_revise",
    "doc_status",
    "words",
    "style_check",
    "lexicon",
    "finding_set",
    "report",
}
"""The tools of the milestone."""


def long_draft() -> str:
    """Return a draft of more than 5,000 words: paragraphs of sentences of common words.

    The words are those of the README of the repository. A fixed rule chooses
    the next word, so the draft is the same in each run, and no two paragraphs
    are equal.
    """
    readme = (REPO / "README.md").read_text(encoding="utf-8")
    pool = sorted(set(re.findall(r"[a-z]{3,}", readme)))
    paragraphs: list[str] = []
    place, count = 0, 0
    while count < WORDS:
        sentences: list[str] = []
        for length in (12, 17, 9, 21, 14):
            words = [pool[(place + step * step * 7 + step) % len(pool)] for step in range(length)]
            place += 31 * length + 5
            count += length
            sentences.append(" ".join(words).capitalize() + ".")
        paragraphs.append(" ".join(sentences))
    return "\n\n".join(paragraphs) + "\n"


async def test_a_session_uses_each_tool_of_the_milestone(tmp_path: Path) -> None:
    """Each tool gives a result on one document, from the first version to the second."""
    draft = (
        "# The claim\n\nKripke says that supervenience is robust, and we delve into the claim.\n\n"
        "<!-- baroco: allow STY-W02 because the word is a quotation -->\n"
        "The reply is that the relation is robust in each of the cases that we know.\n"
    )
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        calls: list[tuple[str, dict[str, Any]]] = [
            ("guide", {}),
            ("doc_open", {"text": draft, "title": "Claim"}),
        ]
        results = {name: await client.call_tool(name, arguments) for name, arguments in calls}
        handle = results["doc_open"].structured_content["doc"]
        entries = {"register": {"kripke": "proper", "supervenience": "technical"}}
        later: list[tuple[str, dict[str, Any]]] = [
            ("doc_status", {"doc": handle}),
            ("words", {"doc": handle, "paras": ["p02"]}),
            ("style_check", {"doc": handle, "packs": ["tropes"]}),
            ("lexicon", {"op": "audit", "doc": handle}),
            ("lexicon", {"op": "put", "entries": entries, "reader": "owner"}),
            ("lexicon", {"op": "get", "cls": "stock"}),
            (
                "finding_set",
                {"doc": handle, "finding": "F-0001", "status": "waived", "reason": "r"},
            ),
            ("report", {"doc": handle}),
            ("doc_revise", {"doc": handle, "text": draft.replace("we delve into", "we read")}),
        ]
        for name, arguments in later:
            results[f"{name} {arguments.get('op', '')}".strip()] = await client.call_tool(
                name, arguments
            )
        tools = [tool.name for tool in (await client.list_tools()).tools]
    assert {name.split()[0] for name in results} == TOOLS
    assert set(tools) >= TOOLS
    assert not [name for name, result in results.items() if result.is_error]
    (report,) = results["report"].content
    assert isinstance(report, TextContent)
    assert "- kripke: proper, decided by owner" in report.text
    assert "- STY-W02 in p03 (comment in the source, 1 hit left out): the word is a quotation" in (
        report.text
    )
    revised = results["doc_revise"].structured_content
    assert [(para["id"], para["status"]) for para in revised["paras"]] == [
        ("p01", "unchanged"),
        ("p02", "changed"),
        ("p03", "unchanged"),
    ]


async def test_the_worked_example_gives_a_report(tmp_path: Path) -> None:
    """The worked example of appendix C opens with its 34 words and gives a report."""
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool(
            "doc_open", {"text": oracle.WORKED_EXAMPLE, "title": "Worked example"}
        )
        handle = opened.structured_content["doc"]
        table = await client.call_tool("words", {"doc": handle, "paras": ["p01"]})
        report = await client.call_tool("report", {"doc": handle, "format": "json"})
    assert len(table.structured_content["paras"][0]["words"]) == 34  # noqa: PLR2004
    content = report.structured_content["report"]
    assert (content["doc"], content["paras"], content["words"]) == (handle, 1, 29)
    assert [rule["id"] for rule in content["rules"]] == [rule["id"] for rule in oracle.catalogue()]
    assert content["counts"]["shown"] == len(opened.structured_content["findings"])


async def test_a_draft_of_5000_words_opens_in_less_than_two_seconds(tmp_path: Path) -> None:
    """`doc_open` cuts the draft, runs each rule of tier T0 and stores the version in time."""
    draft = long_draft()
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        await client.call_tool("guide", {})
        started = time.monotonic()
        opened = await client.call_tool("doc_open", {"text": draft})
        elapsed = time.monotonic() - started
    words = sum(para["words"] for para in opened.structured_content["paras"])
    assert words >= WORDS
    assert opened.structured_content["findings_total"] > 0
    assert elapsed < SECONDS, f"doc_open took {elapsed:.2f} seconds for {words} words"


@pytest.mark.parametrize("document", ["README.md", "kit/usage.md"])
async def test_the_documents_describe_each_tool(document: str) -> None:
    """The table of tools of each document has one row for each subcommand of the executable.

    The usage text of the kit describes the tools of the server. So it has no
    row for a subcommand whose tool is not yet written.
    """
    usage = (await procs.run([str(BINARY), "--help"], stdin="")).stdout
    subcommands = [line.strip() for line in usage.split("subcommands:\n")[1].splitlines()]
    text = (REPO / document).read_text(encoding="utf-8")
    rows = re.findall(r"^\| `([a-z_]+)` \|", text, flags=re.MULTILINE)
    pending: frozenset[str] = PENDING_TOOLS if document == "kit/usage.md" else frozenset()
    assert [name for name in subcommands if name not in rows and name not in pending] == []
    assert [name for name in rows if name in pending] == []
