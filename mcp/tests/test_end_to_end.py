"""The server and the real executable together, in one process and over stdio."""

import json
import re
import sys
from importlib.metadata import version
from pathlib import Path
from subprocess import PIPE
from typing import Any, cast

import anyio
import pytest
from anyio.streams.buffered import BufferedByteReceiveStream
from mcp import Client, StdioServerParameters
from mcp.types import (
    CLIENT_CAPABILITIES_META_KEY,
    CLIENT_INFO_META_KEY,
    PROTOCOL_VERSION_META_KEY,
    TextContent,
)

from baroco_mcp import procs, server, store
from tests import oracle, oracle_state
from tests.helpers import PENDING_TOOLS, PROTOCOL_TOOLS, settings, text_of
from tests.test_parser import stand_in

pytestmark = pytest.mark.anyio

REPO = Path(__file__).resolve().parents[2]
BINARY = REPO / ".lake" / "build" / "bin" / "baroco"
SERVER = Path(sys.executable).parent / "baroco-mcp"
PROTOCOL = "2026-07-28"


@pytest.fixture(autouse=True)
def built_binary() -> None:
    """Fail with a clear message when the executable is not built."""
    assert BINARY.is_file(), f"{BINARY} does not exist; run `lake build` before these tests"


# ---------------------------------------------------------------- one process


async def test_tools_are_the_subcommands_of_the_executable(tmp_path: Path) -> None:
    """The tool list and `baroco --help` name the same subcommands in the same order.

    A subcommand whose tool is not yet written is listed in `PENDING_TOOLS`.
    """
    usage = (await procs.run([str(BINARY), "--help"], stdin="")).stdout
    subcommands = [line.strip() for line in usage.split("subcommands:\n")[1].splitlines()]
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        tools = (await client.list_tools()).tools
    assert set(subcommands) >= PENDING_TOOLS
    assert [tool.name for tool in tools] == [
        name for name in subcommands if name not in PENDING_TOOLS
    ]


async def test_guide_lists_the_topics(tmp_path: Path) -> None:
    """With no topic, `guide` gives the topics and the first call."""
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        result = await client.call_tool("guide", {})
    assert not result.is_error
    assert result.structured_content["first_call"]["tool"] == "doc_open"
    topics = result.structured_content["topics"]
    assert [(topic["name"], topic["title"]) for topic in topics] == [
        ("usage", "Usage of baroco"),
        ("read-blind", "Protocol: read as a blind reader"),
        ("annotate-syntax", "Protocol: annotate the syntax of a document"),
        ("formalise", "Protocol: give the forms of the propositions"),
        ("review-forms", "Protocol: review the forms of another reader"),
        ("triage", "Protocol: decide about each finding"),
        ("revise", "Protocol: revise the text of a document"),
    ]
    # Each topic has the names of its sections: the headings of the second level of its text.
    assert [topic["sections"] for topic in topics] == [
        [name for name, _ in sections_of(text_of_topic(topic["name"]))] for topic in topics
    ]
    assert topics[1]["sections"] == ["What you can use", "How to read", "Rules of the reading"]


async def test_guide_serves_the_usage_text_of_the_kit(tmp_path: Path) -> None:
    """The topic `usage` is the text of `kit/usage.md`."""
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        result = await client.call_tool("guide", {"topic": "usage"})
    (block,) = result.content
    assert isinstance(block, TextContent)
    assert block.text == (REPO / "kit" / "usage.md").read_text(encoding="utf-8")


def text_of_topic(name: str) -> str:
    """Return the text of a topic of `guide`, from its file of the kit."""
    path = REPO / "kit" / ("usage.md" if name == "usage" else f"protocols/{name}.md")
    return path.read_text(encoding="utf-8")


def sections_of(text: str) -> list[tuple[str, str]]:
    """Return the sections of a text of the kit: the name and the text of each of them.

    A section starts at a heading of the second level and ends before the next
    one. A line of a fenced block is no heading. The text of a section has no
    empty line at its end.
    """
    found: list[tuple[str, list[str]]] = []
    fenced = False
    for line in text.split("\n"):
        if not fenced and line.startswith("## "):
            found.append((line[3:].strip(), [line]))
        elif found:
            found[-1][1].append(line)
        if line.startswith("```"):
            fenced = not fenced
    return [(name, "\n".join(lines).rstrip("\n") + "\n") for name, lines in found]


async def test_guide_serves_each_section_of_the_usage_text(tmp_path: Path) -> None:
    """With a topic and a section, `guide` gives the text of this section only."""
    usage = text_of_topic("usage")
    sections = sections_of(usage)
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        results = [
            await client.call_tool("guide", {"topic": "usage", "section": name})
            for name, _ in sections
        ]
        unknown = await client.call_tool("guide", {"topic": "usage", "section": "Style rules"})
    assert [result.structured_content["text"] for result in results] == [
        text for _, text in sections
    ]
    # The sections are the whole text after its first lines, in order.
    start = usage.index("## ")
    assert "\n".join(text for _, text in sections) == usage[start:]
    # A reader of one layer gets a part of the text: the two sections of a blind reader are
    # less than one third of it.
    sizes = {name: len(text) for name, text in sections}
    assert sizes["Readings"] + sizes["Obligations"] < len(usage) // 3
    assert unknown.is_error
    (block,) = unknown.content
    assert isinstance(block, TextContent)
    assert 'The topic "usage" has no section "Style rules". Its sections are: ' in block.text


@pytest.mark.parametrize(
    "name", ["read-blind", "annotate-syntax", "formalise", "review-forms", "triage", "revise"]
)
def test_each_protocol_text_names_sections_that_the_usage_text_has(name: str) -> None:
    """A protocol text sends its reader to sections of the usage text by their names."""
    sections = {section for section, _ in sections_of(text_of_topic("usage"))}
    protocol = text_of_topic(name)
    lists = re.findall(r"sections? ((?:`[^`]+`(?:, | and )?)+)", protocol)
    named = {section for found in lists for section in re.findall(r"`([^`]+)`", found)}
    assert named
    assert named <= sections


def test_each_protocol_file_of_the_kit_has_its_tools() -> None:
    """The protocol texts of the kit are those of the list above, and no other text."""
    files = {path.stem for path in (REPO / "kit" / "protocols").glob("*.md")}
    assert files == set(PROTOCOL_TOOLS)


@pytest.mark.parametrize("name", sorted(PROTOCOL_TOOLS))
async def test_guide_serves_each_protocol_text_of_the_kit(tmp_path: Path, name: str) -> None:
    """A topic of `guide` is the text of its file in `kit/protocols`, and it names its tools.

    The first line of a protocol text is a title that starts with `Protocol:`.
    A name in code marks that is the name of a tool is a tool of the role.
    """
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        result = await client.call_tool("guide", {"topic": name})
    (block,) = result.content
    assert isinstance(block, TextContent)
    protocol = (REPO / "kit" / "protocols" / f"{name}.md").read_text(encoding="utf-8")
    assert block.text == protocol
    assert protocol.startswith("# Protocol: ")
    assert set(re.findall(r"`([a-z_]+)`", protocol)) & set(server.TOOLS) == PROTOCOL_TOOLS[name]


async def test_an_unknown_topic_is_an_error_that_lists_the_topics(tmp_path: Path) -> None:
    """The error text says which topics exist."""
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        result = await client.call_tool("guide", {"topic": "style"})
    (block,) = result.content
    assert result.is_error
    assert isinstance(block, TextContent)
    assert block.text.endswith(
        'There is no topic "style". The topics are: usage, read-blind, annotate-syntax, '
        "formalise, review-forms, triage, revise."
    )


async def test_doc_open_makes_the_first_version_of_a_document(tmp_path: Path) -> None:
    """The tool gives the handle and the word counts, and the workspace has the layers."""
    text = "It doesn't follow.\n\nNaïve café — 3.14!\n"
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        result = await client.call_tool("doc_open", {"text": text})
    assert not result.is_error
    assert result.structured_content["doc"] == "doc-56f3@v001"
    assert result.structured_content["paras"] == [
        {"id": "p01", "kind": "para", "words": 4},
        {"id": "p02", "kind": "para", "words": 3},
    ]
    assert "records" not in result.structured_content
    assert store.load_source(tmp_path, "doc-56f3@v001") == text
    words = store.load_record(tmp_path, "doc-56f3@v001", "p01.words")["words"]
    assert isinstance(words, list)
    assert len(words) == 5  # noqa: PLR2004


async def test_source_put_registers_a_text_for_the_rule_of_the_quotations(tmp_path: Path) -> None:
    """A registered source text is in the workspace, and `STY-Q02` reads it for each document."""
    draft = 'Smith says "the result is not robust" [@smith2020, p. 4].\n'
    source = "We ran the test two times. The result is robust in each run.\n"
    file = tmp_path / "smith.txt"
    file.write_text(source, encoding="utf-8")
    workspace = tmp_path / "workspace"
    async with Client(server.build_server(settings(BINARY, workspace))) as client:
        before = await client.call_tool("doc_open", {"text": draft, "packs": ["scholarly"]})
        first = await client.call_tool("doc_status", {"doc": before.structured_content["doc"]})
        put = await client.call_tool("source_put", {"key": "smith2020", "path": str(file)})
        other = await client.call_tool("source_put", {"key": "lee2019", "text": "One view.\n"})
        opened = await client.call_tool("doc_open", {"text": draft, "packs": ["scholarly"]})
        handle = opened.structured_content["doc"]
        checked = await client.call_tool("style_check", {"doc": handle, "packs": ["scholarly"]})
        status = await client.call_tool("doc_status", {"doc": handle})
        report = await client.call_tool("report", {"doc": handle, "format": "json"})
        again = {"text": draft.replace("not robust", "robust"), "packs": ["scholarly"]}
        revised = await client.call_tool("doc_revise", {"doc": handle} | again)
    # Without a source text, the rule does not run.
    absent = [rule["id"] for rule in before.structured_content["rules"] if "needs" in rule]
    assert absent == ["STY-Q01", "STY-Q02"]
    assert before.structured_content["findings"] == []
    # The result of the tool has the number of the words, and the workspace has the text.
    assert put.structured_content == oracle.source_put("smith2020", [source.rstrip("\n")])
    assert other.structured_content == oracle.source_put("lee2019", ["One view."])
    assert store.load_sources(workspace) == {"lee2019": "One view.\n", "smith2020": source}
    # With the text of the cited source, the rule finds the words that are not in it.
    for result in (opened, checked):
        (finding,) = result.structured_content["findings"]
        assert (finding["check"], finding["span"], finding["quote"]) == (
            "STY-Q02",
            [3, 8],
            "the result is not robust",
        )
    (earlier,), (tier,) = first.structured_content["tiers"], status.structured_content["tiers"]
    assert tier["findings"] == earlier["findings"] + 1
    (para,) = report.structured_content["report"]["paragraphs"]
    assert "STY-Q02" in [item["check"] for item in para["findings"]]
    # The next version has the words of the source, and the finding goes.
    assert revised.structured_content["findings"] == []


async def test_source_put_keeps_no_text_that_the_executable_rejects(tmp_path: Path) -> None:
    """A text with no word, a key that is no citation key and two texts are errors."""
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        empty = await client.call_tool("source_put", {"key": "smith2020", "text": "...\n"})
        named = await client.call_tool("source_put", {"key": "../x", "text": "One.\n"})
        both = await client.call_tool(
            "source_put", {"key": "smith2020", "text": "One.\n", "path": "x.txt"}
        )
        neither = await client.call_tool("source_put", {"key": "smith2020"})
    assert empty.is_error
    assert text_of(empty).endswith(
        'The text of the source has no word. Give the text of the source in the field "text".'
    )
    assert named.is_error
    assert "must be the citation key of a source" in text_of(named)
    assert text_of(both).endswith("Give the text of the source or the path of its file, not both.")
    assert text_of(neither).endswith("Give the text of the source or the path of its file.")
    assert store.load_sources(tmp_path) == {}


async def test_syntax_parse_stores_the_rows_of_the_parser(tmp_path: Path) -> None:
    """The parser gets the words of a paragraph, and its rows are an annotation of a reader."""
    workspace = tmp_path / "workspace"
    command = stand_in(tmp_path, "rows")
    async with Client(server.build_server(settings(BINARY, workspace, parser=command))) as client:
        opened = await client.call_tool("doc_open", {"text": "It follows. So what?\n"})
        handle = opened.structured_content["doc"]
        parsed = await client.call_tool("syntax_parse", {"doc": handle, "para": "p01"})
        named = await client.call_tool(
            "syntax_parse", {"doc": handle, "para": "p01", "reader": "ud-1"}
        )
        unknown = await client.call_tool("syntax_parse", {"doc": handle, "para": "p09"})
    # The result is that of `syntax_put` for the rows of the parser, and it has no field
    # that is for the server.
    assert parsed.structured_content["accepted"] is True
    assert (parsed.structured_content["reader"], parsed.structured_content["rows"]) == ("parser", 6)
    assert "parse" not in parsed.structured_content
    assert "annotation" not in parsed.structured_content
    # The rows have the forms of the words, and the labels of the parser.
    stored = store.load_annotations(workspace, handle)
    assert set(stored) == {"parser", "ud-1"}
    rows = cast("dict[str, str]", stored["parser"])["p01"].splitlines()
    assert rows[0] == "1\tIt\tit\tX\t_\t_\t0\troot\t_\t_"
    assert rows[3:5] == ["", "1\tSo\tso\tX\t_\t_\t0\troot\t_\t_"]
    assert named.structured_content["reader"] == "ud-1"
    # A request that the executable rejects starts no parser.
    assert unknown.is_error


async def test_syntax_parse_needs_a_parser_that_gives_rows(tmp_path: Path) -> None:
    """A server with no parser, and a parser with an error, give an error and store nothing."""
    workspace = tmp_path / "workspace"
    async with Client(server.build_server(settings(BINARY, workspace))) as client:
        opened = await client.call_tool("doc_open", {"text": "It follows.\n"})
        handle = opened.structured_content["doc"]
        absent = await client.call_tool("syntax_parse", {"doc": handle, "para": "p01"})
    failing = settings(BINARY, workspace, parser=stand_in(tmp_path, "fail"))
    async with Client(server.build_server(failing)) as client:
        failed = await client.call_tool("syntax_parse", {"doc": handle, "para": "p01"})
    wrong = settings(BINARY, workspace, parser=stand_in(tmp_path, "wrong"))
    async with Client(server.build_server(wrong)) as client:
        rejected = await client.call_tool("syntax_parse", {"doc": handle, "para": "p01"})
    assert absent.is_error
    assert "The server has no parser. Set the environment variable BAROCO_PARSER" in text_of(absent)
    assert failed.is_error
    assert text_of(failed).endswith("The parser ended with the exit code 3: no model")
    # The checks of an annotation reject rows with an error, as they reject those of a reader.
    assert not rejected.is_error
    assert rejected.structured_content["accepted"] is False
    assert store.load_annotations(workspace, handle) == {}


async def test_doc_open_rejects_a_text_with_no_paragraph(tmp_path: Path) -> None:
    """The correction of the executable is the error text of the tool."""
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        result = await client.call_tool("doc_open", {"text": " \n"})
    (block,) = result.content
    assert result.is_error
    assert isinstance(block, TextContent)
    assert block.text.endswith(
        'The text has no paragraph. Give the text of the draft in the field "text".'
    )
    assert not (tmp_path / "docs").exists()


async def test_words_gives_the_word_tables_of_a_document(tmp_path: Path) -> None:
    """After `doc_open`, `words` gives the numbered words of the paragraphs that are named."""
    text = "It doesn't follow.\n\nNaïve café — 3.14!\n"
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": text})
        handle = opened.structured_content["doc"]
        result = await client.call_tool("words", {"doc": handle, "paras": ["p02", "p01"]})
        unknown = await client.call_tool("words", {"doc": handle, "paras": ["p07"]})
    (block,) = result.content
    assert isinstance(block, TextContent)
    assert block.text == (
        "p02\n0\tNaïve\n1\tcafé\n2\t—\n3\t3.14\n4\t!\n"
        "\n"
        "p01\n0\tIt\n1\tdoes\n2\tn't\n3\tfollow\n4\t.\n"
    )
    assert result.structured_content["paras"][1] == {
        "id": "p01",
        "words": ["It", "does", "n't", "follow", "."],
    }
    (problem,) = unknown.content
    assert unknown.is_error
    assert isinstance(problem, TextContent)
    assert problem.text.endswith('There is no paragraph "p07". The paragraphs are: p01, p02.')


TWO_FINDINGS = "We delve into the question, and the result of the work is robust."
"""A text with two words of stock vocabulary, in one sentence of more than 8 words."""


async def test_doc_open_and_style_check_give_the_same_findings(tmp_path: Path) -> None:
    """The base lexicon of the repository bans `delve`, and both tools report it with its quote."""
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        text = "We delve into the question of what the argument shows."
        opened = await client.call_tool("doc_open", {"text": text})
        checked = await client.call_tool("style_check", {"doc": opened.structured_content["doc"]})
    assert opened.structured_content["findings"] == checked.structured_content["findings"]
    (finding,) = checked.structured_content["findings"]
    assert (finding["check"], finding["para"], finding["span"], finding["quote"]) == (
        "STY-W02",
        "p01",
        [1, 2],
        "delve",
    )
    (block,) = checked.content
    assert isinstance(block, TextContent)
    rules = checked.structured_content["rules"]
    refined = {
        layer: ", ".join(rule["id"] for rule in rules if layer in rule.get("without", []))
        for layer in ("syntax", "reading")
    }
    off = [rule["id"] for rule in rules if rule["status"] == "off"]
    absent = {
        layer: [rule["id"] for rule in rules if rule.get("needs") == layer]
        for layer in ("syntax", "reading", "sources")
    }
    ran = len(rules) - len(off) - sum(len(names) for names in absent.values())
    assert block.text.splitlines() == [
        f"Style: 1 finding from {ran} rules.",
        'F-0001 STY-W02 error p01 [1, 2) "delve": Stock vocabulary (class stock).',
        f"Off: {', '.join(off)}.",
        f"Not run, because the layer syntax is absent: {', '.join(absent['syntax'])}.",
        f"Not run, because the layer reading is absent: {', '.join(absent['reading'])}.",
        f"Not run, because the layer sources is absent: {', '.join(absent['sources'])}.",
        f"Run without the layer syntax: {refined['syntax']}.",
        f"Run without the layer reading: {refined['reading']}.",
        "1 lexicon entry with a part of speech did not apply: it needs the layer syntax.",
    ]
    assert off == ["STY-F05"]
    assert "STY-W09" in absent["syntax"]
    assert absent["reading"] == [
        "STY-S01",
        "STY-S08",
        *(f"STY-C0{number}" for number in range(3, 7)),
        *(f"STY-P0{number}" for number in range(4, 7)),
        "STY-Q01",
    ]
    assert absent["sources"] == ["STY-Q02"]
    assert "STY-W04" in refined["syntax"]
    assert "STY-T05" in refined["reading"]


async def test_a_markdown_draft_keeps_its_blocks_in_the_workspace(tmp_path: Path) -> None:
    """The record of the blocks of a Markdown draft is stored, and each later call reads it."""
    text = (
        "# A title\n\nWe delve into the ground with a spade and with care.\n\n"
        "> A quotation\n> of some words.\n\n| a | b |\n|---|---|\n"
    )
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": text, "title": "Blocks"})
        handle = opened.structured_content["doc"]
        tables = await client.call_tool("words", {"doc": handle, "paras": ["p01", "p03"]})
        checked = await client.call_tool("style_check", {"doc": handle})
        report = await client.call_tool("report", {"doc": handle})
    assert [(para["id"], para["kind"]) for para in opened.structured_content["paras"]] == [
        ("p01", "heading"),
        ("p02", "para"),
        ("p03", "quote"),
    ]
    assert opened.structured_content["other_blocks"] == {"code": 0, "comment": 0, "unsupported": 1}
    assert [item["check"] for item in opened.structured_content["findings"]] == [
        "STY-W02",
        "SRC-UNSUPPORTED",
    ]
    # The markers `#` and `>` are no words.
    assert tables.structured_content["paras"] == [
        {"id": "p01", "words": ["A", "title"]},
        {"id": "p03", "words": ["A", "quotation", "of", "some", "words", "."]},
    ]
    # `style_check` gives the findings of the style rules; the report has each finding.
    assert [item["id"] for item in checked.structured_content["findings"]] == ["F-0001"]
    (block,) = report.content
    assert isinstance(block, TextContent)
    assert "- F-0002 SRC-UNSUPPORTED warn. The source has a table at the bytes" in block.text


async def test_a_comment_in_the_source_waives_a_rule_for_a_block(tmp_path: Path) -> None:
    """A waiver before a block takes the hits of its rule in the block out."""
    reason = "the word is a term of the field"
    text = (
        f"<!-- baroco: allow STY-W02 because {reason} -->\n"
        f"{TWO_FINDINGS}\n\nThe second part of the text is robust in each of its many parts.\n"
    )
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": text})
        handle = opened.structured_content["doc"]
        checked = await client.call_tool("style_check", {"doc": handle})
        report = await client.call_tool("report", {"doc": handle, "format": "json"})
    for result in (opened, checked):
        (block,) = result.content
        assert isinstance(block, TextContent)
        assert [item["para"] for item in result.structured_content["findings"]] == ["p02"]
        assert "Waived in the source: STY-W02 in p01." in block.text.splitlines()
        waived = [rule for rule in result.structured_content["rules"] if "waived" in rule]
        assert [(rule["id"], rule["waived"]) for rule in waived] == [("STY-W02", ["p01"])]
    assert report.structured_content["report"]["waivers"] == [
        {"by": "source", "rule": "STY-W02", "para": "p01", "reason": reason, "hits": 2}
    ]


SECOND_PART = "The second part of the text is robust in each of its many parts."
"""A paragraph with one word of stock vocabulary."""


async def test_doc_revise_makes_the_next_version(tmp_path: Path) -> None:
    """A paragraph keeps its id in the next version, and a finding keeps its id and decision."""
    first = f"{TWO_FINDINGS}\n\n{SECOND_PART}\n"
    second = (
        "A new first paragraph comes before the others in this version.\n\n"
        f"{TWO_FINDINGS}\n\n{SECOND_PART.replace('robust', 'strong')}\n"
    )
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": first, "title": "Essay"})
        handle = opened.structured_content["doc"]
        waiver = {"doc": handle, "finding": "F-0001", "status": "waived", "reason": "A term."}
        await client.call_tool("finding_set", waiver)
        revised = await client.call_tool("doc_revise", {"doc": handle, "text": second})
        later = revised.structured_content["doc"]
        checked = await client.call_tool("style_check", {"doc": later})
        table = await client.call_tool("words", {"doc": later, "paras": ["p03"]})
        report = await client.call_tool("report", {"doc": later, "format": "json"})
    assert later == handle.replace("@v001", "@v002")
    content = revised.structured_content
    assert [(para["id"], para["status"]) for para in content["paras"]] == [
        ("p03", "new"),
        ("p01", "unchanged"),
        ("p02", "changed"),
    ]
    assert content["removed"] == []
    assert "records" not in content
    assert "append" not in content
    # The finding with the waiver keeps its id and its decision. The word `robust` of the
    # second paragraph is no more, so its finding is no more.
    for result in (revised, checked):
        found = result.structured_content["findings"]
        assert [(item["id"], item["para"], item["status"]) for item in found] == [
            ("F-0001", "p01", "waived"),
            ("F-0002", "p01", "open"),
        ]
    assert table.structured_content["paras"][0]["words"][:3] == ["A", "new", "first"]
    assert report.structured_content["report"]["waivers"] == [
        {"by": "tool", "finding": "F-0001", "reason": "A term."}
    ]
    (block,) = revised.content
    assert isinstance(block, TextContent)
    assert block.text.splitlines()[:5] == [
        f"Revised {handle} to {later}: 3 paragraphs, 38 words.",
        "Paragraphs: 1 unchanged, 1 changed, 1 new, 0 removed.",
        "p03 (new): 11 words",
        "p01: 13 words",
        "p02 (changed): 14 words",
    ]
    version = tmp_path / "docs" / later.split("@")[0] / "v002"
    assert (version / "source.md").read_text(encoding="utf-8") == second
    assert sorted(path.name for path in version.glob("*.words.json")) == [
        "p01.words.json",
        "p02.words.json",
        "p03.words.json",
    ]


async def test_doc_revise_takes_the_last_version_only(tmp_path: Path) -> None:
    """A version that has a later version cannot be revised, and the error names the last."""
    draft = tmp_path / "draft.md"
    draft.write_text(f"{TWO_FINDINGS}\n\n{SECOND_PART}\n", encoding="utf-8")
    async with Client(server.build_server(settings(BINARY, tmp_path / "work"))) as client:
        opened = await client.call_tool("doc_open", {"text": TWO_FINDINGS})
        handle = opened.structured_content["doc"]
        revised = await client.call_tool("doc_revise", {"doc": handle, "path": str(draft)})
        again = await client.call_tool("doc_revise", {"doc": handle, "text": TWO_FINDINGS})
        both = await client.call_tool("doc_revise", {"doc": handle, "text": "a", "path": "b"})
        unknown = await client.call_tool("doc_revise", {"doc": "essay-0000@v001", "text": "a"})
        empty = await client.call_tool(
            "doc_revise", {"doc": revised.structured_content["doc"], "text": "\n"}
        )
    later = revised.structured_content["doc"]
    assert [para["status"] for para in revised.structured_content["paras"]] == ["unchanged", "new"]
    for result, expected in (
        (again, f'is not the last version of the document. The last version is "{later}".'),
        (both, "Give the text of the draft or the path of its file, not both."),
        (unknown, 'There is no document "essay-0000". Call doc_open first.'),
        (empty, "The text has no paragraph."),
    ):
        assert result.is_error
        (problem,) = result.content
        assert isinstance(problem, TextContent)
        assert expected in problem.text
    # A call with an error makes no version.
    document = tmp_path / "work" / "docs" / later.split("@")[0]
    assert sorted(path.name for path in document.iterdir()) == ["meta.json", "v001", "v002"]


async def test_doc_status_gives_the_layers_the_findings_and_the_next_call(tmp_path: Path) -> None:
    """The status follows the work: decisions about findings, and the records of the workspace."""
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": f"{TWO_FINDINGS}\n\n{SECOND_PART}\n"})
        handle = opened.structured_content["doc"]
        first = await client.call_tool("doc_status", {"doc": handle})
        for finding in ("F-0001", "F-0002", "F-0003"):
            decision = {"doc": handle, "finding": finding, "status": "waived", "reason": "A term."}
            await client.call_tool("finding_set", decision)
        decided = await client.call_tool("doc_status", {"doc": handle})
        (tmp_path / "docs" / handle.split("@")[0] / "v001" / "p02.words.json").unlink()
        damaged = await client.call_tool("doc_status", {"doc": handle})
        unknown = await client.call_tool("doc_status", {"doc": "essay-0000@v001"})
    assert first.structured_content["tiers"] == [{"tier": "T0", "findings": 3, "open": 3}]
    assert first.structured_content["next"] == "report"
    assert [para["layers"] for para in first.structured_content["paras"]] == [
        {"words": "current", "syntax": {}, "reading": {}},
        {"words": "current", "syntax": {}, "reading": {}},
    ]
    assert decided.structured_content["tiers"] == [{"tier": "T0", "findings": 3, "open": 0}]
    assert "next" not in decided.structured_content
    assert damaged.structured_content["next"] == "doc_revise"
    (block,) = damaged.content
    assert isinstance(block, TextContent)
    assert block.text.splitlines() == [
        f"Status of {handle}: 2 paragraphs, 27 words.",
        "Layer words: absent for p02.",
        "Layer syntax: no annotation.",
        "Layer reading: no reading.",
        "Intent sheet: none.",
        "Tier T0: 3 findings, 0 open.",
        (
            "Next: call doc_revise with the text of the draft. The next version has a current "
            "record for each paragraph."
        ),
    ]
    assert unknown.is_error
    # The status reads the workspace and writes nothing to it.
    log = tmp_path / "docs" / handle.split("@")[0] / "v001" / "findings.jsonl"
    assert len(log.read_text(encoding="utf-8").splitlines()) == 6  # noqa: PLR2004


async def test_lexicon_shows_the_classes_of_the_three_documents(tmp_path: Path) -> None:
    """The tool reads the base lexicon, the house lexicon and the local lexicon of the workspace."""
    local = {
        "schema": "baroco/0.1",
        "cls": {"term": ["supervenience"]},
        "register": {"kant": "proper"},
    }
    (tmp_path / "lexicon").mkdir()
    (tmp_path / "lexicon" / "local.json").write_text(json.dumps(local), encoding="utf-8")
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        merged = await client.call_tool("lexicon", {"op": "get"})
        stock = await client.call_tool("lexicon", {"op": "get", "cls": "stock"})
        unknown = await client.call_tool("lexicon", {"op": "get", "cls": "buzz"})
    classes = merged.structured_content["classes"]
    assert classes["term"] == ["supervenience"]
    assert "delve" in classes["stock"]
    assert merged.structured_content["register"] == {"kant": "proper"}
    assert list(stock.structured_content["classes"]) == ["stock"]
    (block,) = stock.content
    assert isinstance(block, TextContent)
    assert block.text.startswith(f"Class stock: {len(classes['stock'])} members.\n")
    assert "delve" in block.text.splitlines()[1].split(", ")
    assert unknown.is_error
    (problem,) = unknown.content
    assert isinstance(problem, TextContent)
    assert 'The lexicon has no class "buzz". The classes are: ' in problem.text


async def test_lexicon_audit_lists_the_words_that_nobody_classified(tmp_path: Path) -> None:
    """The audit reads the list of common words of the repository and the local lexicon."""
    text = "Kripke says that supervenience is a relation of two well-known sets of facts.\n"
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": text})
        handle = opened.structured_content["doc"]
        first = await client.call_tool("lexicon", {"op": "audit", "doc": handle})
        local = {"schema": "baroco/0.1", "cls": {}, "register": {"kripke": "proper"}}
        (tmp_path / "lexicon").mkdir()
        (tmp_path / "lexicon" / "local.json").write_text(json.dumps(local), encoding="utf-8")
        second = await client.call_tool("lexicon", {"op": "audit", "doc": handle})
        no_document = await client.call_tool("lexicon", {"op": "audit"})
        other = await client.call_tool("lexicon", {"op": "get", "doc": handle})
    assert first.structured_content["undecided"] == [
        {"word": "kripke", "count": 1, "para": "p01", "span": [0, 1]},
        {"word": "supervenience", "count": 1, "para": "p01", "span": [3, 4]},
    ]
    assert [word["word"] for word in second.structured_content["undecided"]] == ["supervenience"]
    (block,) = second.content
    assert isinstance(block, TextContent)
    assert block.text.splitlines() == [
        f"Audit of {handle}: 1 word is not in the list of common words and has no register.",
        "supervenience: 1 place, first in p01 [3, 4)",
        "It needs a register in the local lexicon: technical, proper, rare or plain.",
        (
            "The audit of the verbs and of the nouns needs the layer syntax: no paragraph has an "
            "annotation in force."
        ),
    ]
    for result, expected in (
        (no_document, "The operation audit needs the handle of a document in the argument doc."),
        (other, "Only the operation audit takes a document. Leave out the argument doc."),
    ):
        assert result.is_error
        (problem,) = result.content
        assert isinstance(problem, TextContent)
        assert problem.text.endswith(expected)


async def test_lexicon_put_records_the_decisions_of_a_reader(tmp_path: Path) -> None:
    """A decision goes to the local lexicon of the workspace, and the next audit reads it."""
    text = "Kripke says that supervenience is a relation of two well-known sets of facts.\n"
    entries = {"register": {"kripke": "proper", "supervenience": "technical"}}
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": text})
        handle = opened.structured_content["doc"]
        put = await client.call_tool("lexicon", {"op": "put", "entries": entries, "reader": "b1"})
        audit = await client.call_tool("lexicon", {"op": "audit", "doc": handle})
        again = await client.call_tool(
            "lexicon", {"op": "put", "entries": {"register": {"kripke": "plain"}}, "reader": "b2"}
        )
        no_reader = await client.call_tool("lexicon", {"op": "put", "entries": entries})
    assert put.structured_content["decisions"] == [
        {"word": "kripke", "register": "proper", "reader": "b1"},
        {"word": "supervenience", "register": "technical", "reader": "b1"},
    ]
    assert "local" not in put.structured_content
    assert audit.structured_content["undecided"] == []
    assert again.structured_content["decisions"] == [
        {"word": "kripke", "register": "plain", "reader": "b2", "before": "proper"}
    ]
    stored = json.loads((tmp_path / "lexicon" / "local.json").read_text(encoding="utf-8"))
    assert stored == {
        "schema": "baroco/0.1",
        "cls": {},
        "register": {"kripke": "plain", "supervenience": "technical"},
        "decided": {"kripke": "b2", "supervenience": "b1"},
    }
    assert no_reader.is_error
    (problem,) = no_reader.content
    assert isinstance(problem, TextContent)
    assert problem.text.endswith('The request has no field "reader".')


async def test_lexicon_put_adds_members_to_classes(tmp_path: Path) -> None:
    """A member that a reader adds is in the local lexicon, and the audit then has its decision."""
    stored = oracle.LEMMAS_AUDITED_STORED["s1"]["p01"]
    entries = {
        "cls": {"animate": ["read"], "nominal": ["payment"]},
        "register": {"leverage": "plain"},
    }
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.LEMMAS_AUDITED_SOURCE})
        handle = opened.structured_content["doc"]
        await client.call_tool(
            "syntax_put", {"doc": handle, "para": "p01", "reader": "s1", "conllu": stored}
        )
        put = await client.call_tool("lexicon", {"op": "put", "entries": entries, "reader": "b1"})
        audit = await client.call_tool("lexicon", {"op": "audit", "doc": handle})
        multiword = await client.call_tool(
            "lexicon", {"op": "put", "entries": {"cls": {"stock": [["it", "is"]]}}, "reader": "b1"}
        )
    assert put.structured_content["decisions"] == [
        {"word": "leverage", "register": "plain", "reader": "b1"},
        {"cls": "animate", "member": "read", "reader": "b1"},
        {"cls": "nominal", "member": "payment", "reader": "b1"},
    ]
    local = json.loads((tmp_path / "lexicon" / "local.json").read_text(encoding="utf-8"))
    assert local == {
        "schema": "baroco/0.1",
        "cls": {"animate": ["read"], "nominal": ["payment"]},
        "added": {"animate": {"read": "b1"}, "nominal": {"payment": "b1"}},
        "register": {"leverage": "plain"},
        "decided": {"leverage": "b1"},
    }
    # Each verb has a decision now, and the noun `government` only has none.
    assert audit.structured_content["verbs"] == []
    assert [word["word"] for word in audit.structured_content["nouns"]] == ["government"]
    assert multiword.is_error


async def test_a_call_can_name_the_packs_that_run(tmp_path: Path) -> None:
    """With `packs`, `doc_open` and `style_check` run the rules of the named packs only."""
    text = "We delve into the question \u2192 and the result of the work is robust."
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": text, "packs": ["format"]})
        handle = opened.structured_content["doc"]
        tropes = await client.call_tool("style_check", {"doc": handle, "packs": ["tropes"]})
        every = await client.call_tool("style_check", {"doc": handle})
        unknown = await client.call_tool("style_check", {"doc": handle, "packs": ["style"]})
    assert [item["check"] for item in opened.structured_content["findings"]] == ["STY-F03"]
    assert opened.structured_content["packs"] == ["format"]
    assert [item["check"] for item in tropes.structured_content["findings"]] == ["STY-W02"] * 2
    # A finding keeps the id that it got in the first call that gave it.
    assert [(item["check"], item["id"]) for item in every.structured_content["findings"]] == [
        ("STY-W02", "F-0002"),
        ("STY-F03", "F-0001"),
        ("STY-W02", "F-0003"),
    ]
    (block,) = unknown.content
    assert unknown.is_error
    assert isinstance(block, TextContent)
    assert 'The field "packs[0]" must be "tropes", "clarity", "format"' in block.text


async def test_a_call_can_name_the_paragraphs_of_the_findings(tmp_path: Path) -> None:
    """With `paras`, `style_check` lists the findings of the named paragraphs only."""
    text = f"{TWO_FINDINGS}\n\nThe second part of the text is robust in each of its many parts."
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": text})
        handle = opened.structured_content["doc"]
        second = await client.call_tool("style_check", {"doc": handle, "paras": ["p02"]})
        unknown = await client.call_tool("style_check", {"doc": handle, "paras": ["p05"]})
    assert [item["para"] for item in opened.structured_content["findings"]] == ["p01", "p01", "p02"]
    assert [(item["para"], item["id"]) for item in second.structured_content["findings"]] == [
        ("p02", "F-0003")
    ]
    (block,) = second.content
    assert isinstance(block, TextContent)
    assert block.text.splitlines()[0].startswith("Style: 1 finding in p02 from ")
    (problem,) = unknown.content
    assert unknown.is_error
    assert isinstance(problem, TextContent)
    assert 'There is no paragraph "p05". The paragraphs are: p01, p02.' in problem.text


async def test_a_decision_about_a_finding_stays_with_the_finding(tmp_path: Path) -> None:
    """After `finding_set`, the finding has its status in each later result and in the log."""
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": TWO_FINDINGS})
        handle = opened.structured_content["doc"]
        decided = await client.call_tool(
            "finding_set",
            {"doc": handle, "finding": "F-0002", "status": "waived", "reason": "A quoted word."},
        )
        checked = await client.call_tool("style_check", {"doc": handle})
        unknown = await client.call_tool(
            "finding_set", {"doc": handle, "finding": "F-0007", "status": "fixed"}
        )
        no_reason = await client.call_tool(
            "finding_set", {"doc": handle, "finding": "F-0001", "status": "waived"}
        )
    assert decided.structured_content["record"] == {
        "finding": "F-0002",
        "status": "waived",
        "blame": "text",
        "reason": "A quoted word.",
    }
    assert [(item["id"], item["status"]) for item in checked.structured_content["findings"]] == [
        ("F-0001", "open"),
        ("F-0002", "waived"),
    ]
    log = store.load_log(tmp_path, handle)
    assert len(log) == 3  # noqa: PLR2004
    assert log[-1] == decided.structured_content["record"]
    for result, expected in (
        (unknown, 'There is no finding "F-0007". The findings have the ids F-0001 to F-0002.'),
        (no_reason, "A waiver needs a reason."),
    ):
        (block,) = result.content
        assert result.is_error
        assert isinstance(block, TextContent)
        assert expected in block.text


async def test_report_gives_every_finding_with_its_decision(tmp_path: Path) -> None:
    """The report names the version, quotes the words of each finding, and lists the waivers."""
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": TWO_FINDINGS})
        handle = opened.structured_content["doc"]
        await client.call_tool(
            "finding_set",
            {"doc": handle, "finding": "F-0002", "status": "waived", "reason": "A quoted word."},
        )
        markdown = await client.call_tool("report", {"doc": handle})
        structured = await client.call_tool("report", {"doc": handle, "format": "json"})
        unknown = await client.call_tool("report", {"doc": handle, "format": "html"})
    (block,) = markdown.content
    assert isinstance(block, TextContent)
    lines = block.text.splitlines()
    assert lines[0] == f"# Report for {handle}"
    assert lines[2].startswith(f"baroco {version('baroco-mcp')}. Source SHA-256 ")
    assert lines[4] == "Findings: 2 (2 error, 0 warn, 0 note). Open: 1."
    assert (
        '- F-0001 STY-W02 error, words [1, 2) "delve". Stock vocabulary (class stock). '
        "Repair: Use a plain word, or remove the word."
    ) in lines
    assert "- F-0002: A quoted word." in lines
    content = structured.structured_content["report"]
    assert content["counts"] == {
        "shown": 2,
        "hidden": 0,
        "error": 2,
        "warn": 0,
        "note": 0,
        "open": 1,
    }
    assert content["waivers"] == [{"by": "tool", "finding": "F-0002", "reason": "A quoted word."}]
    assert unknown.is_error


async def test_a_technical_term_of_the_local_lexicon_is_exempt(tmp_path: Path) -> None:
    """A word that the local lexicon registers as technical is not a grand noun any more."""
    text = "The framework explains the paradigm that the first part of the text gives."
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        before = await client.call_tool("doc_open", {"text": text})
        local = tmp_path / "lexicon" / "local.json"
        local.parent.mkdir()
        local.write_text(
            json.dumps({"schema": "baroco/0.1", "cls": {}, "register": {"framework": "technical"}}),
            encoding="utf-8",
        )
        after = await client.call_tool("style_check", {"doc": before.structured_content["doc"]})
    assert [item["quote"] for item in before.structured_content["findings"]] == [
        "framework",
        "paradigm",
    ]
    assert [item["quote"] for item in after.structured_content["findings"]] == ["paradigm"]
    assert after.structured_content["findings"][0]["id"] == "F-0002"


# ---------------------------------------------------------------- syntax annotations


def annotations(workspace: Path, handle: str) -> dict[str, str]:
    """Return the text of each annotation of a version, by its path under `syntax`."""
    directory = store.version_dir(workspace, handle) / "syntax"
    return {
        str(path.relative_to(directory)): path.read_text(encoding="utf-8")
        for path in directory.rglob("*.conllu")
    }


async def test_lexicon_audit_reads_the_annotations_of_the_workspace(tmp_path: Path) -> None:
    """With an annotation of a paragraph, the audit reads lemmas and lists the verbs to decide."""
    stored = oracle.LEMMAS_AUDITED_STORED["s1"]["p01"]
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.LEMMAS_AUDITED_SOURCE})
        handle = opened.structured_content["doc"]
        before = await client.call_tool("lexicon", {"op": "audit", "doc": handle})
        put = await client.call_tool(
            "syntax_put", {"doc": handle, "para": "p01", "reader": "s1", "conllu": stored}
        )
        after = await client.call_tool("lexicon", {"op": "audit", "doc": handle})
    assert put.structured_content["accepted"] is True
    assert (before.structured_content["verbs"], before.structured_content["in_force"]) == ([], [])
    content = after.structured_content
    assert content["in_force"] == [{"para": "p01", "reader": "s1"}]
    # The base lexicon of the repository has `delve` and `leverage/VERB` in the class `stock`,
    # and no entry for `read`. The noun `government` is a common word with no entry, so it
    # needs a decision on the class `nominal`.
    assert [word["word"] for word in content["verbs"]] == ["read"]
    assert [word["word"] for word in content["nouns"]] == ["payment", "leverage", "government"]
    assert "zeno" in [word["word"] for word in content["undecided"]]


async def test_syntax_put_stores_an_accepted_annotation(tmp_path: Path) -> None:
    """An accepted annotation is a file of the version.

    Its warnings and its notes are findings of the log. The same annotation
    again changes nothing.
    """
    arguments = {"para": "p01", "reader": "s1", "conllu": oracle.REMARKED}
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.SYNTAX_DRAFT.source})
        handle = opened.structured_content["doc"]
        first = await client.call_tool("syntax_put", {"doc": handle, **arguments})
        log = store.load_log(tmp_path, handle)
        second = await client.call_tool("syntax_put", {"doc": handle, **arguments})
    content = first.structured_content
    assert (content["accepted"], content["sentences"], content["rows"]) == (True, 2, 6)
    assert [item["check"] for item in content["findings"]] == [
        "SYN-LABEL",
        "SYN-FEAT",
        "SYN-ESCAPE",
    ]
    assert all(item["readers"] == ["s1"] for item in content["findings"])
    assert "annotation" not in content
    assert "append" not in content
    assert annotations(tmp_path, handle) == {"s1/p01.conllu": oracle.REMARKED}
    recorded = [record["id"] for record in log if isinstance(record, dict) and "id" in record]
    assert [item["id"] for item in content["findings"]] == recorded[-3:]
    assert second.structured_content == content
    assert store.load_log(tmp_path, handle) == log


async def test_syntax_put_stores_no_annotation_with_an_error(tmp_path: Path) -> None:
    """An annotation with an error is a result that names the rows to correct.

    The workspace takes the corrected annotation, with line feeds and with no
    blank line at its end.
    """
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.SYNTAX_DRAFT.source})
        handle = opened.structured_content["doc"]
        log = store.load_log(tmp_path, handle)
        refused = await client.call_tool(
            "syntax_put", {"doc": handle, "para": "p02", "reader": "s1", "conllu": oracle.UNSPLIT}
        )
        nothing = (annotations(tmp_path, handle), store.load_log(tmp_path, handle))
        corrected = await client.call_tool(
            "syntax_put", {"doc": handle, "para": "p02", "reader": "s1", "conllu": oracle.RANGED}
        )
    assert not refused.is_error
    content = refused.structured_content
    assert content["accepted"] is False
    assert [(item["check"], item["span"], item["quote"]) for item in content["findings"]] == [
        ("SYN-COVER", [1, 2], "does"),
        ("SYN-ECHO", [2, 3], "n't"),
    ]
    assert all("id" not in item for item in content["findings"])
    (block,) = refused.content
    assert isinstance(block, TextContent)
    assert block.text.startswith("Rejected the annotation of p02 by the reader s1: 2 errors.")
    assert nothing == ({}, log)
    assert corrected.structured_content["accepted"] is True
    stored = annotations(tmp_path, handle)["s1/p02.conllu"]
    assert stored == oracle.RANGED.replace("\r\n", "\n").rstrip("\n") + "\n"
    assert stored.startswith("# text = It doesn't follow.\n1\tIt\t")


async def test_syntax_put_refuses_what_it_cannot_validate(tmp_path: Path) -> None:
    """A call that the server cannot use is an error, and the workspace stores nothing.

    The cases are a text that is not CoNLL-U text, a paragraph that the
    document does not have, a name that is not the name of a reader, and a
    version that is not the last one.
    """
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.SYNTAX_DRAFT.source})
        handle = opened.structured_content["doc"]
        good = {"doc": handle, "para": "p01", "reader": "s1", "conllu": oracle.ANNOTATED}
        results = [
            await client.call_tool("syntax_put", good | {"conllu": oracle.NOT_CONLLU}),
            await client.call_tool("syntax_put", good | {"para": "p09"}),
            await client.call_tool("syntax_put", good | {"reader": "Reader 1"}),
        ]
        revised = await client.call_tool(
            "doc_revise", {"doc": handle, "text": oracle.SYNTAX_DRAFT.source + "\nOne more.\n"}
        )
        results.append(await client.call_tool("syntax_put", good))
        later = revised.structured_content["doc"]
        accepted = await client.call_tool("syntax_put", good | {"doc": later})
    expected = [
        'The field "conllu" is not correct CoNLL-U text. Lines with a fault: 5.\nLine 1: ',
        'There is no paragraph "p09". The paragraphs are: p01, p02.',
        'The field "reader" must be the name of a reader',
        f'is not the last version of the document. The last version is "{later}".',
    ]
    for result, text in zip(results, expected, strict=True):
        assert result.is_error
        (problem,) = result.content
        assert isinstance(problem, TextContent)
        assert text in problem.text
    assert annotations(tmp_path, handle) == {}
    assert accepted.structured_content["accepted"] is True
    assert annotations(tmp_path, later) == {"s1/p01.conllu": oracle.ANNOTATED}


async def test_doc_revise_takes_the_annotations_to_the_next_version(tmp_path: Path) -> None:
    """The next version has the annotations of the paragraphs that it keeps.

    An annotation of a paragraph with other words is stale. An annotation of a
    paragraph with new markup and the same words is not.
    """
    second = oracle.SYNTAX_SECOND_SOURCE
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.SYNTAX_DRAFT.source})
        handle = opened.structured_content["doc"]
        for para, reader, text in (
            ("p01", "s1", oracle.ANNOTATED),
            ("p02", "s1", oracle.RANGED),
            ("p02", "parser", oracle.RANGED),
        ):
            put = await client.call_tool(
                "syntax_put", {"doc": handle, "para": para, "reader": reader, "conllu": text}
            )
            assert put.structured_content["accepted"] is True
        before = annotations(tmp_path, handle)
        revised = await client.call_tool("doc_revise", {"doc": handle, "text": second})
    content = revised.structured_content
    later = content["doc"]
    assert [(para["id"], para["status"]) for para in content["paras"]] == [
        ("p01", "changed"),
        ("p02", "changed"),
        ("p03", "new"),
    ]
    assert content["stale"] == [
        {"reader": "parser", "para": "p02"},
        {"reader": "s1", "para": "p02"},
    ]
    assert "annotations" not in content
    (block,) = revised.content
    assert isinstance(block, TextContent)
    assert "Stale annotations: parser for p02; s1 for p02." in block.text
    assert annotations(tmp_path, later) == before
    assert annotations(tmp_path, handle) == before


async def test_doc_status_follows_the_annotations_of_a_reader(tmp_path: Path) -> None:
    """The status has the state of the annotation of each paragraph for each reader.

    A gap in the layer of syntax is the next call, until the reader gave a
    correct annotation of each paragraph.
    """
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.SYNTAX_DRAFT.source})
        handle = opened.structured_content["doc"]
        none = await client.call_tool("doc_status", {"doc": handle})
        put = {"doc": handle, "reader": "s1"}
        await client.call_tool("syntax_put", put | {"para": "p01", "conllu": oracle.ANNOTATED})
        partial = await client.call_tool("doc_status", {"doc": handle})
        await client.call_tool("syntax_put", put | {"para": "p02", "conllu": oracle.RANGED})
        complete = await client.call_tool("doc_status", {"doc": handle})
        path = store.version_dir(tmp_path, handle) / "syntax" / "s1" / "p02.conllu"
        path.write_text(oracle.UNSPLIT, encoding="utf-8")
        edited = await client.call_tool("doc_status", {"doc": handle})
    states = [
        [para["layers"]["syntax"] for para in result.structured_content["paras"]]
        for result in (none, partial, complete, edited)
    ]
    assert states == [
        [{}, {}],
        [{"s1": "current"}, {"s1": "absent"}],
        [{"s1": "current"}, {"s1": "current"}],
        [{"s1": "current"}, {"s1": "stale"}],
    ]
    calls = [result.structured_content["next"] for result in (none, partial, complete, edited)]
    assert calls == ["report", "syntax_put", "report", "syntax_put"]
    (block,) = partial.content
    assert isinstance(block, TextContent)
    assert "Layer syntax of the reader s1: absent for p02." in block.text.splitlines()


async def test_style_rules_read_the_annotation_of_a_reader(tmp_path: Path) -> None:
    """With an annotation, the rules read its sentences, and its warnings are findings.

    The annotation gives the two provisional sentences of the first paragraph
    as one sentence. So the finding of the short sentence is no more, and the
    paragraph of one short sentence is a finding that names the reader.
    """
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.SYNTAX_DRAFT.source})
        handle = opened.structured_content["doc"]
        before = await client.call_tool("style_check", {"doc": handle})
        await client.call_tool(
            "syntax_put", {"doc": handle, "para": "p01", "reader": "s1", "conllu": oracle.JOINED}
        )
        after = await client.call_tool("style_check", {"doc": handle})
        status = await client.call_tool("doc_status", {"doc": handle})
        report = await client.call_tool("report", {"doc": handle})

    def in_first(result: Any) -> list[tuple[str, list[int], list[str]]]:  # noqa: ANN401
        """Return the check, the span and the readers of each finding in the first paragraph."""
        return [
            (item["check"], item["span"], item["readers"])
            for item in result.structured_content["findings"]
            if item.get("para") == "p01"
        ]

    assert ("STY-P01", [3, 6], []) in in_first(before)
    assert before.structured_content["in_force"] == []
    assert in_first(after) == [
        ("STY-P01", [0, 6], ["s1"]),
        ("SYN-FEAT", [1, 2], ["s1"]),
    ]
    assert after.structured_content["in_force"] == [{"para": "p01", "reader": "s1"}]
    (block,) = after.content
    assert isinstance(block, TextContent)
    assert "Syntax in force: s1 for p01." in block.text.splitlines()
    assert any(
        line.startswith("Run without the layer syntax for p02: ")
        for line in block.text.splitlines()
    )
    tiers = {tier["tier"]: tier["findings"] for tier in status.structured_content["tiers"]}
    assert tiers["T1"] == 1
    (text,) = report.content
    assert isinstance(text, TextContent)
    assert "- Syntax in force: s1 for p01." in text.text.splitlines()
    assert "- No syntax annotation is in force for p02." in text.text.splitlines()
    assert "SYN-FEAT warn, words [1, 2)" in text.text


async def test_obligations_gives_the_questions_of_the_worked_example(tmp_path: Path) -> None:
    """The specification, appendix C: 15 obligations, and 3 silent places.

    The server reads the triggers of the repository, which are those of
    appendix B. A call can name paragraphs and kinds.
    """
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.WORKED_EXAMPLE + "\n"})
        handle = opened.structured_content["doc"]
        whole = await client.call_tool("obligations", {"doc": handle})
        some = await client.call_tool(
            "obligations", {"doc": handle, "paras": ["p01"], "kinds": ["CONN", "REF"]}
        )
        unknown = await client.call_tool("obligations", {"doc": handle, "kinds": ["HEDGE"]})
        report = await client.call_tool("report", {"doc": handle})
        as_json = await client.call_tool("report", {"doc": handle, "format": "json"})
    (report_text,) = report.content
    assert isinstance(report_text, TextContent)
    found = whole.structured_content["obligations"]
    assert [(item["kind"], item["span"][0]) for item in found] == [
        ("UNIT", 0),
        ("SCOPE", 0),
        ("QUANT", 0),
        ("UNIT", 6),
        ("CONN", 6),
        ("SCOPE", 6),
        ("QUANT", 12),
        ("UNIT", 15),
        ("CONN", 15),
        ("SCOPE", 15),
        ("QUANT", 18),
        ("REF", 21),
        ("UNIT", 27),
        ("CONN", 27),
        ("SCOPE", 27),
    ]
    assert found[1] == {
        "id": "O:p01:SCOPE:0",
        "kind": "SCOPE",
        "para": "p01",
        "span": [0, 6],
        "question": 'Which takes scope over which: "Every" (0), "a" (3)?',
        "answer_type": "order",
        "source": "sentence",
        "items": [[0, 1], [3, 4]],
    }
    assert found[11] == {
        "id": "O:p01:REF:21",
        "kind": "REF",
        "para": "p01",
        "span": [21, 22],
        "question": 'What does "it" refer to?',
        "answer_type": "reference",
        "source": "trigger",
        "trigger": "it",
    }
    assert whole.structured_content["silent"] == [
        {"kind": "REF", "trigger": "that", "count": 1},
        {"kind": "CONN", "trigger": "before", "count": 2},
    ]
    assert whole.structured_content == oracle.obligations(oracle.WORKED_DRAFT, oracle.STARTING)
    # The report counts the obligations, and the places where a narrow form raised none.
    assert (
        "- Obligations: 15 (UNIT 4, REF 1, CONN 3, SCOPE 4, QUANT 3)."
        in report_text.text.splitlines()
    )
    assert (
        "- Places where a narrow form raised no obligation: 3 (REF that 1, CONN before 2)."
        in report_text.text.splitlines()
    )
    assert as_json.structured_content["report"]["obligations"] == {
        "counts": {
            "UNIT": 4,
            "REF": 1,
            "CONN": 3,
            "ATTR": 0,
            "STANCE": 0,
            "QUEST": 0,
            "PROM": 0,
            "BACK": 0,
            "SCOPE": 4,
            "MODAL": 0,
            "QUANT": 3,
            "NEGC": 0,
            "TERM": 0,
            "DEF": 0,
            "CMP": 0,
            "EX": 0,
            "QUOTE": 0,
            "CITE": 0,
            "RANGE": 0,
        },
        "silent": whole.structured_content["silent"],
    }
    assert [item["id"] for item in some.structured_content["obligations"]] == [
        "O:p01:CONN:6",
        "O:p01:CONN:15",
        "O:p01:REF:21",
        "O:p01:CONN:27",
    ]
    (text,) = some.content
    assert isinstance(text, TextContent)
    assert text.text.splitlines()[0] == "Obligations: 4 (REF 1, CONN 3)."
    assert unknown.is_error


async def test_a_denial_asks_who_put_the_denied_claim_forward(tmp_path: Path) -> None:
    """A negation with a correction form after it raises a question, and a reading answers it.

    The server reads the negations and the correction forms of the repository.
    A reader that names a second answer as a live alternative gives a finding
    of the report.
    """
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.DENIALS_DRAFT.source})
        handle = opened.structured_content["doc"]
        asked = await client.call_tool("obligations", {"doc": handle, "kinds": ["NEGC"]})
        put = await client.call_tool("reading_put", {"doc": handle, **oracle.DENIALS_READING})
        report = await client.call_tool("report", {"doc": handle})
    found = asked.structured_content["obligations"]
    assert [(item["id"], item["span"], item["trigger"]) for item in found] == [
        ("O:p01:NEGC:11", [11, 16], "not"),
        ("O:p01:NEGC:21", [21, 24], "n't"),
        ("O:p01:NEGC:30", [30, 34], "not"),
    ]
    assert found[1]["question"] == (
        'Was the claim that the text denies with "n\u2019t", before "\u2014", put forward, '
        "and where?"
    )
    assert put.structured_content["accepted"] is True
    tallies = {item["kind"]: item for item in put.structured_content["obligations"]}
    assert tallies["NEGC"] == {"kind": "NEGC", "total": 3, "na": 1, "open": 0}
    (text,) = report.content
    assert isinstance(text, TextContent)
    assert any(
        line.startswith("- F-")
        and 'DIFF-NEGC warn, words [21, 24) "n\u2019t compute \u2014".' in line
        and (
            "a denial of a claim that nobody puts forward; or a denial of a claim that the "
            "unit u1 puts forward."
        )
        in line
        for line in text.text.splitlines()
    )


async def test_the_first_use_of_a_technical_term_asks_for_its_sense(tmp_path: Path) -> None:
    """A word that a reader registers as technical raises a question at its first use.

    The first use is a fact about the document: the obligations of a later
    paragraph have no question for a term of an earlier paragraph.
    """
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.TERMS_DRAFT.source})
        handle = opened.structured_content["doc"]
        before = await client.call_tool("obligations", {"doc": handle, "kinds": ["TERM"]})
        registered = await client.call_tool(
            "lexicon",
            {
                "op": "put",
                "reader": "b1",
                "entries": {"register": {"supervenience": "technical", "premise": "technical"}},
            },
        )
        whole = await client.call_tool("obligations", {"doc": handle, "kinds": ["TERM"]})
        later = await client.call_tool(
            "obligations", {"doc": handle, "kinds": ["TERM"], "paras": ["p03"]}
        )
        put = await client.call_tool("reading_put", {"doc": handle, **oracle.TERMS_READING})
    assert before.structured_content["obligations"] == []
    assert not registered.is_error
    found = whole.structured_content["obligations"]
    assert [(item["id"], item["source"], item["term"]) for item in found] == [
        ("O:p01:TERM:0", "term", "supervenience"),
        ("O:p03:TERM:6", "term", "premise"),
    ]
    assert [item["id"] for item in later.structured_content["obligations"]] == ["O:p03:TERM:6"]
    assert put.structured_content["accepted"] is True
    tallies = {item["kind"]: item for item in put.structured_content["obligations"]}
    assert tallies["TERM"] == {"kind": "TERM", "total": 2, "na": 0, "open": 0}


async def test_a_term_with_senses_asks_for_its_sense_at_each_use(tmp_path: Path) -> None:
    """A reader records the senses of a term, and each use of the term then has a question.

    An answer names one of the senses. A sense that the lexicon does not give
    to the term rejects the reading.
    """
    senses = {"supervenience": ["strong", "weak"]}
    registers = {"supervenience": "technical", "premise": "technical"}
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.TERMS_DRAFT.source})
        handle = opened.structured_content["doc"]
        no_term = await client.call_tool(
            "lexicon", {"op": "put", "reader": "b1", "entries": {"sense": senses}}
        )
        recorded = await client.call_tool(
            "lexicon",
            {"op": "put", "reader": "b1", "entries": {"register": registers, "sense": senses}},
        )
        shown = await client.call_tool("lexicon", {"op": "get"})
        asked = await client.call_tool("obligations", {"doc": handle, "kinds": ["TERM"]})
        put = await client.call_tool("reading_put", {"doc": handle, **oracle.SENSES_READING})
        wrong = await client.call_tool(
            "reading_put",
            {
                "doc": handle,
                "reader": oracle.SENSES_READING["reader"],
                "answers": {"O:p03:TERM:1": {"type": "sense", "sense": "global"}},
            },
        )
    # Only a technical term has senses: the first call names the fault, and stores nothing.
    assert no_term.is_error
    (block,) = no_term.content
    assert isinstance(block, TextContent)
    assert 'does not have the register "technical"' in block.text
    assert not recorded.is_error
    assert shown.structured_content["sense"] == senses
    found = asked.structured_content["obligations"]
    assert [(item["id"], item.get("senses")) for item in found] == [
        ("O:p01:TERM:0", ["strong", "weak"]),
        ("O:p03:TERM:1", ["strong", "weak"]),
        ("O:p03:TERM:6", None),
    ]
    assert found[1]["question"] == (
        'In which sense does the text use the term "supervenience": strong or weak?'
    )
    assert put.structured_content["accepted"] is True
    assert wrong.structured_content["accepted"] is False
    assert [item["check"] for item in wrong.structured_content["findings"]] == ["OBL-SENSE"]


async def test_a_syntax_annotation_adds_obligations(tmp_path: Path) -> None:
    """With an annotation, each clause has a unit and a narrow form reads its part of speech."""
    rows = oracle.clause_rows("SCONJ")
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.CLAUSES_DRAFT.source})
        handle = opened.structured_content["doc"]
        before = await client.call_tool("obligations", {"doc": handle})
        put = await client.call_tool(
            "syntax_put", {"doc": handle, "para": "p01", "reader": "s1", "conllu": rows}
        )
        after = await client.call_tool("obligations", {"doc": handle})

    def ids(result: Any) -> list[str]:  # noqa: ANN401
        """Return the ids of the obligations of a result."""
        return [item["id"] for item in result.structured_content["obligations"]]

    assert put.structured_content["accepted"] is True
    assert before.structured_content["in_force"] == []
    assert after.structured_content["in_force"] == [{"para": "p01", "reader": "s1"}]
    # `syntax_put` gives the obligations that the annotation adds.
    assert put.structured_content["in_force"] == [{"para": "p01", "reader": "s1"}]
    assert sorted(item["id"] for item in put.structured_content["obligations"]) == sorted(
        set(ids(after)) - set(ids(before))
    )
    (put_text,) = put.content
    assert isinstance(put_text, TextContent)
    assert "Obligations that the annotation adds: 6 (UNIT 4, REF 1, CONN 1)." in put_text.text
    # The annotation adds the units of the five clauses, `one` as a pronoun and `before` as a
    # conjunction. It removes no question of a trigger.
    assert sorted(set(ids(after)) - set(ids(before))) == sorted(
        [
            "O:p01:UNIT:1",
            "O:p01:UNIT:4",
            "O:p01:REF:8",
            "O:p01:UNIT:9",
            "O:p01:CONN:10",
            "O:p01:UNIT:12",
        ]
    )
    assert set(ids(before)) <= set(ids(after))
    clauses = [
        item["span"]
        for item in after.structured_content["obligations"]
        if item["source"] == "clause"
    ]
    assert clauses == [[1, 2], [4, 5], [6, 7], [9, 10], [12, 13]]
    assert [item["trigger"] for item in after.structured_content["silent"]] == ["that"]


async def test_reading_put_takes_the_forms_of_the_propositions(tmp_path: Path) -> None:
    """A reader gives the forms of the worked example, and the workspace keeps them."""
    sections = oracle.WORKED_READING | {"units": oracle.WORKED_MAP_UNITS, "map": oracle.WORKED_MAP}
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.WORKED_EXAMPLE + "\n"})
        handle = opened.structured_content["doc"]
        await client.call_tool("reading_put", {"doc": handle, **sections})
        put = await client.call_tool(
            "reading_put", {"doc": handle, "reader": oracle.B1, "forms": oracle.WORKED_FORMS}
        )
        stored = store.load_reading(tmp_path, handle, "b1")
    content = put.structured_content
    assert content["accepted"]
    assert content["counts"]["forms"] == len(oracle.WORKED_FORMS["props"])
    (text,) = put.content
    assert isinstance(text, TextContent)
    assert ", the forms of 4 propositions, a gist." in text.text.splitlines()[0]
    assert stored is not None
    forms = cast("dict[str, Any]", stored["forms"])
    assert list(forms["props"]) == ["C1", "C2", "P1", "P2"]
    assert forms["props"]["P1"]["form"] == "all e. Event(e) -> ex c. Causes(c, e)"
    assert forms["sig"]["preds"]["Causes"] == {"arity": 2, "say": "{0} caused {1}"}


async def test_reading_put_keeps_the_reading_of_a_reader(tmp_path: Path) -> None:
    """A reader sends a reading of the worked example in two calls, and corrects a fault.

    The first call has the units, and the response lists the obligations that
    are still open. The second call has the rest. The same call again changes
    nothing, and a call with an error changes nothing.
    """
    reader = oracle.B1
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.WORKED_EXAMPLE + "\n"})
        handle = opened.structured_content["doc"]
        first = await client.call_tool(
            "reading_put", {"doc": handle, "reader": reader, "units": oracle.WORKED_UNITS}
        )
        rest = {
            "doc": handle,
            "reader": reader,
            "chains": oracle.WORKED_CHAINS,
            "answers": oracle.WORKED_ANSWERS,
            "gist": oracle.WORKED_GIST,
        }
        second = await client.call_tool("reading_put", rest)
        again = await client.call_tool("reading_put", rest)
        stored = store.load_reading(tmp_path, handle, "b1")
        wrong = await client.call_tool(
            "reading_put",
            {"doc": handle, "reader": reader, "units": [oracle.unit_at("u5", 30, 40)]},
        )
        no_item = await client.call_tool(
            "reading_put",
            {"doc": handle, "reader": reader, "answers": {"O:p01:SCOPE:0": {"order": [0, 4]}}},
        )
        removed = await client.call_tool(
            "reading_put", {"doc": handle, "reader": reader, "remove": ["O:p01:REF:21"]}
        )
        malformed = await client.call_tool(
            "reading_put", {"doc": handle, "reader": reader | {"role": "critic"}}
        )
    # The first call: the units answer the four obligations of the kind `UNIT`.
    content = first.structured_content
    assert (content["accepted"], content["changed"]) == (True, True)
    assert [item["id"] for item in content["open"]] == [
        "O:p01:SCOPE:0",
        "O:p01:QUANT:0",
        "O:p01:CONN:6",
        "O:p01:SCOPE:6",
        "O:p01:QUANT:12",
        "O:p01:CONN:15",
        "O:p01:SCOPE:15",
        "O:p01:QUANT:18",
        "O:p01:REF:21",
        "O:p01:CONN:27",
        "O:p01:SCOPE:27",
    ]
    assert "reading" not in content
    # The second call: each obligation has its answer, and the record is that of the oracle.
    whole = oracle.reading_put(oracle.WORKED_DRAFT, oracle.STARTING, oracle.WORKED_READING)
    assert second.structured_content["open_total"] == 0
    assert second.structured_content["counts"] == whole["counts"]
    assert stored == whole["reading"]
    (text,) = second.content
    assert isinstance(text, TextContent)
    assert text.text.splitlines() == [
        "Accepted the reading of the reader b1: 1 chain, 4 units, 11 answers, a gist.",
        "The reading has units or answers for each paragraph.",
        "Obligations: 15 (UNIT 4, REF 1, CONN 3, SCOPE 4, QUANT 3). Open: 0.",
        "Reading: 0 findings.",
    ]
    # The same call again changes nothing.
    assert again.structured_content["changed"] is False
    # A reading with an error is a result, and the stored reading stays.
    assert wrong.structured_content["accepted"] is False
    assert [item["check"] for item in wrong.structured_content["findings"]] == ["READ-WF-SPAN"]
    # An order of scope names items of its sentence: the word 4 is no scope-bearing item.
    assert no_item.structured_content["accepted"] is False
    assert [item["check"] for item in no_item.structured_content["findings"]] == ["OBL-ORDER"]
    # A call can remove an answer: its obligation is open again.
    assert [item["id"] for item in removed.structured_content["open"]] == ["O:p01:REF:21"]
    after = store.load_reading(tmp_path, handle, "b1")
    assert after is not None
    assert "O:p01:REF:21" not in cast("dict[str, Any]", after["answers"])
    # A record of a reader with a fault of its form is an error of the tool.
    assert malformed.is_error


async def test_reading_put_keeps_the_argument_map_of_a_reader(tmp_path: Path) -> None:
    """A reader sends the map of the worked example in two calls, and corrects a fault.

    The record of the workspace has the map. A step that names a proposition
    of no map is an error, and the stored reading stays. A map with no step
    for an inference is a finding of the report.
    """
    reader = oracle.B1
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.WORKED_EXAMPLE + "\n"})
        handle = opened.structured_content["doc"]
        await client.call_tool("reading_put", {"doc": handle, **oracle.WORKED_READING})
        first = await client.call_tool(
            "reading_put",
            {
                "doc": handle,
                "reader": reader,
                "units": oracle.WORKED_MAP_UNITS,
                "map": oracle.WORKED_MAP | {"steps": oracle.WORKED_MAP["steps"][1:]},
            },
        )
        open_step = await client.call_tool("report", {"doc": handle})
        second = await client.call_tool(
            "reading_put", {"doc": handle, "reader": reader, "map": oracle.WORKED_MAP}
        )
        stored = store.load_reading(tmp_path, handle, "b1")
        wrong = await client.call_tool(
            "reading_put",
            {
                "doc": handle,
                "reader": reader,
                "map": {
                    "steps": [
                        {
                            "id": "s9",
                            "prems": ["P9"],
                            "concl": "C2",
                            "mode": "deductive",
                            "marker": None,
                            "ctx": "root",
                        }
                    ]
                },
            },
        )
        done = await client.call_tool("report", {"doc": handle})
    # The first call has the step of one inference only: the report names the other one.
    assert first.structured_content["accepted"] is True
    assert first.structured_content["counts"]["steps"] == 1
    (text,) = open_step.content
    assert isinstance(text, TextContent)
    assert any(
        line.startswith("- F-")
        and 'READ-INFER-NOSTEP error, words [27, 28) "Therefore".' in line
        and " Readers: b1. " in line
        for line in text.text.splitlines()
    )
    # The second call has the two steps, and the record is that of the oracle.
    whole = oracle.reading_put(
        oracle.WORKED_DRAFT,
        oracle.STARTING,
        oracle.WORKED_READING | {"units": oracle.WORKED_MAP_UNITS, "map": oracle.WORKED_MAP},
    )
    assert second.structured_content["counts"] == whole["counts"]
    assert stored == whole["reading"]
    (text,) = second.content
    assert isinstance(text, TextContent)
    assert text.text.splitlines()[0] == (
        "Accepted the reading of the reader b1: 1 chain, 4 units, 11 answers, a map with "
        "4 propositions, 2 steps and 0 attacks, a gist."
    )
    # A map with an error is a result, and the stored reading stays.
    assert wrong.structured_content["accepted"] is False
    assert [item["check"] for item in wrong.structured_content["findings"]] == ["READ-WF-RESOLVE"]
    assert store.load_reading(tmp_path, handle, "b1") == stored
    (text,) = done.content
    assert isinstance(text, TextContent)
    assert "READ-INFER-NOSTEP" not in text.text


async def test_reader_state_gives_the_state_of_a_reader_for_a_profile(tmp_path: Path) -> None:
    """A session asks for the state of a reader after a unit, for two profiles.

    The reader registers a technical term, and gives a reading with a map.
    The state at the last unit has the definition of the term, the promise
    that the text does not keep, and each commitment with its ground. The two
    profiles accept different grounds. The tool writes nothing to the
    workspace.
    """
    grounds = ["exemplified", "bare", "supposed", "supposed", "argued"]
    grounds += ["bare", "bare", "defined", "bare", "argued"]
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.STATE_DRAFT.source})
        handle = opened.structured_content["doc"]
        entries = {"register": {"machine": "technical"}}
        await client.call_tool("lexicon", {"op": "put", "entries": entries, "reader": "b1"})
        put = await client.call_tool("reading_put", {"doc": handle, **oracle.STATE_READING})
        log = store.load_log(tmp_path, handle)
        sceptic = await client.call_tool(
            "reader_state", {"doc": handle, "reader": "b1", "profile": "sceptic", "at": "u11"}
        )
        specialist = await client.call_tool(
            "reader_state", {"doc": handle, "reader": "b1", "profile": "specialist", "at": "u11"}
        )
        no_unit = await client.call_tool(
            "reader_state", {"doc": handle, "reader": "b1", "profile": "sceptic", "at": "u12"}
        )
        no_profile = await client.call_tool(
            "reader_state", {"doc": handle, "reader": "b1", "profile": "expert", "at": "u11"}
        )
    assert put.structured_content["accepted"] is True
    content = cast("dict[str, Any]", sceptic.structured_content)
    assert (content["reader"], content["profile"], content["at"]) == ("b1", "sceptic", "u11")
    assert (content["para"], content["span"]) == ("p02", [36, 43])
    assert content["quote"] == "So the mind is not a machine"
    state = content["state"]
    assert state["defined"] == ["machine"]
    assert state["chains"] == ["m1", "k1"]
    assert [commit["ground"] for commit in state["commits"]] == grounds
    assert (state["path"], state["questions"], state["objections"]) == ([], [], [])
    assert state["promises"] == ["O:p02:PROM:16"]
    assert content["added"]["commits"] == [state["commits"][-1]]
    assert content["removed"]["questions"] == ["O:p02:QUEST:0"]
    assert content["removed"]["promises"] == ["O:p02:PROM:13"]
    assert content["removed"]["objections"] == [{"prop": "N", "unit": "u7"}]
    # The sceptic accepts a definition and an argument. The specialist accepts an example
    # and the word of a holder too. No reader accepts a supposition.
    assert [commit["accepted"] for commit in state["commits"]] == [
        ground in {"defined", "argued"} for ground in grounds
    ]
    wider = cast("dict[str, Any]", specialist.structured_content)["state"]["commits"]
    assert [commit["accepted"] for commit in wider] == [ground != "supposed" for ground in grounds]
    (text,) = sceptic.content
    assert isinstance(text, TextContent)
    head = (
        'State after the unit u11 of the reading of b1: p02 [36, 43) "So the mind is not a '
        'machine" (assert, author).'
    )
    assert text.text.splitlines()[:2] == [
        head,
        "Profile: sceptic (accepts: background, defined, argued, sourced).",
    ]
    assert '- commitment u11 author: N "The mind is not a machine." (argued by s4)' in text.text
    assert text.text == content["text"]
    # A unit of no reading and a profile of no file are errors that say what to give.
    (text,) = no_unit.content
    assert no_unit.is_error
    assert isinstance(text, TextContent)
    assert text.text.endswith(
        ': The reading of the reader "b1" has no unit "u12". The last unit of the reading is '
        '"u11": give it for the state at the end of the text.'
    )
    (text,) = no_profile.content
    assert no_profile.is_error
    assert isinstance(text, TextContent)
    assert text.text.endswith(
        ': There is no profile "expert". The profiles are: layperson, sceptic, specialist.'
    )
    # The tool gives no finding: the findings log is as it was.
    assert store.load_log(tmp_path, handle) == log


async def test_check_gives_the_findings_of_the_technical_terms(tmp_path: Path) -> None:
    """A session runs tier T3 on a reading, completes the reading, and decides a finding.

    A paragraph with an open obligation has no finding of the tier. When the
    reader gives the answer, the findings of the paragraph are there. A
    finding has an id of the findings log, and a decision about it stays.
    The profile `specialist` is the profile of a call with no profile.
    """
    answers = dict(oracle.CIRCLE_READING["answers"])
    late = {"O:p02:TERM:16": answers.pop("O:p02:TERM:16")}
    asked = {"reader": "b1", "tiers": ["T3"]}
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.CIRCLE_DRAFT.source})
        handle = opened.structured_content["doc"]
        entries = oracle.CIRCLE_LEXICON["local"]
        await client.call_tool(
            "lexicon",
            {
                "op": "put",
                "entries": {"register": entries["register"], "sense": entries["sense"]},
                "reader": "b1",
            },
        )
        reading = {"doc": handle, **oracle.CIRCLE_READING}
        await client.call_tool("reading_put", reading | {"answers": answers})
        blocked = await client.call_tool("check", {"doc": handle, **asked})
        await client.call_tool("reading_put", {"doc": handle, "reader": oracle.B1, "answers": late})
        whole = await client.call_tool("check", {"doc": handle, **asked})
        found = cast("dict[str, Any]", whole.structured_content)["findings"]
        await client.call_tool(
            "finding_set", {"doc": handle, "finding": found[0]["id"], "status": "fixed"}
        )
        again = await client.call_tool("check", {"doc": handle, **asked, "profile": "sceptic"})
        other = await client.call_tool("check", {"doc": handle, **asked, "tiers": ["T5"]})
    first = cast("dict[str, Any]", blocked.structured_content)
    assert (first["reader"], first["profile"], first["tiers"]) == ("b1", "specialist", ["T3"])
    assert first["blocked"] == [{"para": "p02", "open": 1}]
    assert [(item["check"], item["para"]) for item in first["findings"]] == [
        ("READ-TERM-CIRC", "p01"),
        ("READ-TERM-LATE", "p01"),
    ]
    # With each answer, the tier reads the second paragraph too.
    assert cast("dict[str, Any]", whole.structured_content)["blocked"] == []
    assert [(item["id"], item["check"], item["para"], item["quote"]) for item in found] == [
        ("F-0001", "READ-TERM-CIRC", "p01", "A cause is what produces an effect"),
        ("F-0002", "READ-TERM-LATE", "p01", "effect"),
        ("F-0003", "READ-TERM-REDEF", "p02", "A motive is a goal"),
        ("F-0004", "READ-TERM-UNDEF", "p02", "faculty"),
    ]
    assert all(item["readers"] == ["b1"] and item["repairs"] for item in found)
    # The findings do not depend on the name of the profile here: the two profiles know no
    # term. A finding keeps its id and its decision.
    last = cast("dict[str, Any]", again.structured_content)
    assert last["profile"] == "sceptic"
    assert [(item["id"], item["status"]) for item in last["findings"]] == [
        ("F-0001", "fixed"),
        ("F-0002", "open"),
        ("F-0003", "open"),
        ("F-0004", "open"),
    ]
    (text,) = again.content
    assert isinstance(text, TextContent)
    assert text.text.splitlines()[:4] == [
        "Checks of tier T3 on the reading of b1, for the profile sceptic.",
        "The reading has units or answers for each paragraph.",
        f"Checks: {', '.join(oracle_state.CHECKS)}.",
        "Found: 4 findings; 3 open.",
    ]
    assert "sceptic" in last["findings"][3]["message"]
    # The findings log has each finding one time.
    log = cast("list[dict[str, Any]]", store.load_log(tmp_path, handle))
    assert [record["id"] for record in log if "id" in record] == [
        "F-0001",
        "F-0002",
        "F-0003",
        "F-0004",
    ]
    # A tier of a later build is an error that names the tier of this build.
    (text,) = other.content
    assert other.is_error
    assert isinstance(text, TextContent)
    assert text.text.endswith(': The field "tiers[0]" must be "T3" or "T4".')


async def test_the_status_and_the_report_have_the_findings_of_tier_3(tmp_path: Path) -> None:
    """The report and the status of a version give the findings of the coherence checks.

    They compute the findings for the profile of the call, or for the profile
    `specialist`. A finding has the id that `check` gave it, and a paragraph
    with an open obligation is in the report as a paragraph that the tier
    does not read.
    """
    answers = dict(oracle.CIRCLE_READING["answers"])
    late = {"O:p02:TERM:16": answers.pop("O:p02:TERM:16")}
    entries = oracle.CIRCLE_LEXICON["local"]
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.CIRCLE_DRAFT.source})
        handle = opened.structured_content["doc"]
        await client.call_tool(
            "lexicon",
            {
                "op": "put",
                "entries": {"register": entries["register"], "sense": entries["sense"]},
                "reader": "b1",
            },
        )
        reading = {"doc": handle, **oracle.CIRCLE_READING}
        await client.call_tool("reading_put", reading | {"answers": answers})
        blocked = await client.call_tool("report", {"doc": handle})
        await client.call_tool("reading_put", {"doc": handle, "reader": oracle.B1, "answers": late})
        checked = await client.call_tool(
            "check", {"doc": handle, "reader": "b1", "tiers": ["T3"], "profile": "sceptic"}
        )
        status = await client.call_tool("doc_status", {"doc": handle, "profile": "sceptic"})
        whole = await client.call_tool(
            "report", {"doc": handle, "format": "json", "profile": "sceptic"}
        )
    (text,) = blocked.content
    assert isinstance(text, TextContent)
    assert "- Tier T3: the profile specialist; the readings of b1." in text.text
    assert (
        "- Paragraphs that tier T3 does not read: b1 for p02 (1 open obligation). An "
        "obligation with no answer blocks the tier for its paragraph." in text.text
    )
    assert "READ-TERM-CIRC error" in text.text
    assert "READ-TERM-UNDEF" not in text.text
    # The status counts the findings of the tier, and names the profile.
    content = cast("dict[str, Any]", status.structured_content)
    assert content["profile"] == "sceptic"
    assert content["tiers"][-1] == {"tier": "T3", "findings": 4, "open": 4}
    (text,) = status.content
    assert isinstance(text, TextContent)
    assert "Tier T3, for the profile sceptic: 4 findings, 4 open." in text.text
    # The report has the findings of the tier with the ids of the findings log.
    report = cast("dict[str, Any]", whole.structured_content)["report"]
    assert report["coherence"] == {
        "profile": "sceptic",
        "readings": [{"reader": "b1", "blocked": []}],
    }
    found = [item for group in report["paragraphs"] for item in group["findings"]]
    by_check = {item["check"]: item["id"] for item in found if item["check"].startswith("READ-T")}
    assert by_check == {
        item["check"]: item["id"]
        for item in cast("dict[str, Any]", checked.structured_content)["findings"]
    }
    assert len(by_check) == 4  # noqa: PLR2004 - the four checks of the terms


async def test_the_status_and_the_report_read_the_readings(tmp_path: Path) -> None:
    """A reading with an open obligation is in the status, in the report and in the log.

    The status names the paragraph and the next call. The report has the open
    obligation as a finding of tier T2, with the name of the reader. When the
    reader gives the answer, the finding is no more. The reader names a second
    order of scope for the first sentence as a live alternative: this finding
    of tier T2 stays.
    """
    reader = oracle.B1
    answers = dict(oracle.WORKED_ANSWERS)
    late = {"O:p01:REF:21": answers.pop("O:p01:REF:21")}
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.WORKED_EXAMPLE + "\n"})
        handle = opened.structured_content["doc"]
        await client.call_tool(
            "reading_put",
            {"doc": handle, "reader": reader, "units": oracle.WORKED_UNITS, "answers": answers},
        )
        status = await client.call_tool("doc_status", {"doc": handle})
        report = await client.call_tool("report", {"doc": handle})
        as_json = await client.call_tool("report", {"doc": handle, "format": "json"})
        await client.call_tool("reading_put", {"doc": handle, "reader": reader, "answers": late})
        done = await client.call_tool("doc_status", {"doc": handle})
        after = await client.call_tool("report", {"doc": handle, "format": "json"})
    content = status.structured_content
    assert content["paras"][0]["layers"]["reading"] == {"b1": "open"}
    assert content["open_obligations"] == [{"reader": "b1", "open": 1}]
    assert content["next"] == "reading_put"
    assert {"tier": "T2", "findings": 2, "open": 2} in content["tiers"]
    (text,) = report.content
    assert isinstance(text, TextContent)
    lines = text.text.splitlines()
    assert any(
        line.startswith("- F-")
        and 'OBL-OPEN error, words [21, 22) "it".' in line
        and " Readers: b1. " in line
        for line in lines
    )
    assert any(
        line.startswith("- F-")
        and 'DIFF-SCOPE warn, words [0, 6) "Every event has a cause.".' in line
        and 'the order "Every" (0), "a" (3); or the order "a" (3), "Every" (0).' in line
        and " Readers: b1. " in line
        for line in lines
    )
    assert "- Tier T2: the readings of b1." in lines
    assert (
        "- Reading of b1: each paragraph. Obligations: 15; open: 1 (REF 1); reasons for no "
        "answer: 0."
    ) in lines
    assert "- b1: role blind, independence fresh; saw text, words." in lines
    details = as_json.structured_content["report"]
    assert details["readers"] == [reader]
    assert details["readings"][0]["scope"] == ["p01"]
    found = [item for group in details["paragraphs"] for item in group["findings"]]
    assert [item["check"] for item in found if item["check"].startswith("OBL-")] == ["OBL-OPEN"]
    # The answer discharges the obligation: the reading is current, and the finding is no more.
    assert done.structured_content["paras"][0]["layers"]["reading"] == {"b1": "current"}
    assert {"tier": "T2", "findings": 1, "open": 1} in done.structured_content["tiers"]
    later = [
        item
        for group in after.structured_content["report"]["paragraphs"]
        for item in group["findings"]
    ]
    assert not [item for item in later if item["check"].startswith("OBL-")]


async def test_doc_revise_takes_the_readings_to_the_next_version(tmp_path: Path) -> None:
    """The next version has the reading of each reader, without the items of a changed paragraph.

    The reading of the first version stays as it is. In the next version the
    obligations of the changed paragraph are open again, and the reader sends
    the items for it.
    """
    changed = "\n\n".join(oracle.UPTAKE_CHANGED) + "\n"
    reading = oracle.UPTAKE_READING
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.UPTAKE_DRAFT.source})
        first = opened.structured_content["doc"]
        put = await client.call_tool("reading_put", {"doc": first, **reading})
        revised = await client.call_tool("doc_revise", {"doc": first, "text": changed})
        second = revised.structured_content["doc"]
        again = await client.call_tool("reading_put", {"doc": second, "reader": reading["reader"]})
        old = await client.call_tool("reading_put", {"doc": first, "reader": reading["reader"]})
    assert put.structured_content["open_total"] == 0
    assert revised.structured_content["stale_readings"] == [{"reader": "a1", "para": "p02"}]
    assert "readings" not in revised.structured_content
    (text,) = revised.content
    assert isinstance(text, TextContent)
    assert (
        "Stale readings: a1 for p02. The items for these paragraphs are removed: send them "
        "again with reading_put."
    ) in text.text.splitlines()
    before = store.load_reading(tmp_path, first, "a1")
    after = store.load_reading(tmp_path, second, "a1")
    assert before is not None
    assert after is not None
    units = cast("list[dict[str, Any]]", after["units"])
    assert [unit["id"] for unit in cast("list[dict[str, Any]]", before["units"])] == [
        "a1",
        "a2",
        "c1",
        "c2",
        "c3",
    ]
    assert [unit["id"] for unit in units] == ["a1", "a2"]
    assert list(cast("dict[str, Any]", after["paras"])) == ["p01"]
    # In the next version, the stored reading has no stale paragraph. It reads the first
    # paragraph only, so the reader sends the items for the changed paragraph again.
    content = again.structured_content
    assert (content["accepted"], content["changed"], content["stale"]) == (True, False, [])
    assert (content["scope"], content["open_total"]) == (["p01"], 0)
    (status,) = again.content
    assert isinstance(status, TextContent)
    assert "The reading has units or answers for 1 of 2 paragraphs: p01." in status.text
    # A reading is for the last version only.
    assert old.is_error


async def test_intent_put_keeps_the_sheet_of_the_author(tmp_path: Path) -> None:
    """The author gives the intent sheet of the worked example, and corrects a fault.

    The sheet of a call is the whole sheet. The same sheet again changes
    nothing, and a sheet with an error changes nothing.
    """
    sheet = oracle.WORKED_SHEET
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.WORKED_EXAMPLE + "\n"})
        handle = opened.structured_content["doc"]
        first = await client.call_tool("intent_put", {"doc": handle, **sheet})
        again = await client.call_tool("intent_put", {"doc": handle, **sheet})
        stored = store.load_intent(tmp_path, handle)
        wrong = await client.call_tool(
            "intent_put",
            {"doc": handle, "referents": {"O:p01:REF:10": {"para": "p01", "span": [9, 10]}}},
        )
        kept = store.load_intent(tmp_path, handle)
        shorter = await client.call_tool(
            "intent_put", {"doc": handle, "thesis": {"gloss": "Another thesis."}}
        )
        malformed = await client.call_tool(
            "intent_put", {"doc": handle, "terms": {"First Cause": "a note"}}
        )
    content = first.structured_content
    assert (content["accepted"], content["changed"]) == (True, True)
    assert content["counts"] == {
        "thesis": True,
        "claims": 3,
        "referents": 1,
        "opponents": 1,
        "terms": 2,
    }
    assert "intent" not in content
    (text,) = first.content
    assert isinstance(text, TextContent)
    assert text.text == (
        "Accepted the intent sheet: a thesis, 3 claims, 1 referent, 1 opponent, 2 terms."
    )
    # The record has the sheet and the stamp of the paragraph whose words the sheet names.
    assert stored is not None
    assert stored["thesis"] == sheet["thesis"]
    assert stored["referents"] == sheet["referents"]
    assert list(cast("dict[str, Any]", stored["paras"])) == ["p01"]
    assert again.structured_content["changed"] is False
    # A sheet with an error is a result, and the stored sheet stays.
    assert wrong.structured_content["accepted"] is False
    assert [item["check"] for item in wrong.structured_content["findings"]] == [
        "READ-INTENT-RESOLVE"
    ]
    assert kept == stored
    # The sheet of a call is the whole sheet: the earlier parts are no more.
    assert shorter.structured_content["counts"]["claims"] == 0
    after = store.load_intent(tmp_path, handle)
    assert after is not None
    assert (after["thesis"], after["claims"]) == ({"gloss": "Another thesis."}, [])
    assert malformed.is_error


async def test_doc_revise_takes_the_intent_sheet_to_the_next_version(tmp_path: Path) -> None:
    """The next version has the sheet, without its places in a paragraph with another text.

    The status and the report of each version say what the sheet has.
    """
    changed = "\n\n".join(oracle.UPTAKE_CHANGED) + "\n"
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.UPTAKE_DRAFT.source})
        first = opened.structured_content["doc"]
        bare = await client.call_tool("doc_status", {"doc": first})
        await client.call_tool("intent_put", {"doc": first, **oracle.UPTAKE_SHEET})
        status = await client.call_tool("doc_status", {"doc": first})
        revised = await client.call_tool("doc_revise", {"doc": first, "text": changed})
        second = revised.structured_content["doc"]
        later = await client.call_tool("doc_status", {"doc": second})
        report = await client.call_tool("report", {"doc": second})
    assert bare.structured_content["intent_sheet"] == {"state": "absent"}
    counts = {"thesis": True, "claims": 2, "referents": 2, "opponents": 1, "terms": 1}
    assert status.structured_content["intent_sheet"] == {
        "state": "current",
        "counts": counts,
        "stale": [],
    }
    # The second paragraph has another text: the thesis loses its place, and the two
    # referents with a word in this paragraph are no more.
    assert revised.structured_content["stale_intent"] == ["p02"]
    assert "intent" not in revised.structured_content
    (text,) = revised.content
    assert isinstance(text, TextContent)
    assert (
        "Stale paragraphs of the intent sheet: p02. The sheet has no place in this paragraph "
        "now: send the sheet again with intent_put."
    ) in text.text.splitlines()
    before = store.load_intent(tmp_path, first)
    after = store.load_intent(tmp_path, second)
    assert before is not None
    assert after is not None
    assert before["thesis"] == oracle.UPTAKE_SHEET["thesis"]
    assert after["thesis"] == {"gloss": oracle.UPTAKE_SHEET["thesis"]["gloss"]}
    assert (after["referents"], list(cast("dict[str, Any]", after["paras"]))) == ({}, ["p01"])
    # The record of the next version has the stamps of its text, so the sheet is current.
    assert later.structured_content["intent_sheet"] == {
        "state": "current",
        "counts": counts | {"referents": 0},
        "stale": [],
    }
    (rendered,) = report.content
    assert isinstance(rendered, TextContent)
    assert (
        "- Intent sheet: a thesis, 2 claims, 0 referents, 1 opponent, 1 term."
    ) in rendered.text.splitlines()


async def test_diff_compares_the_intent_sheet_and_two_readings(tmp_path: Path) -> None:
    """The drafting session gives a sheet, two readers read, and `diff` gives the findings.

    A finding has its id from the findings log, so a decision stays with it. A
    corrected reading removes its finding.
    """
    author, blind = oracle.UPTAKE_READING, oracle.UPTAKE_BLIND
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.UPTAKE_DRAFT.source})
        handle = opened.structured_content["doc"]
        early = await client.call_tool("diff", {"doc": handle, "a": "intent", "b": "b1"})
        await client.call_tool("intent_put", {"doc": handle, **oracle.UPTAKE_SHEET})
        await client.call_tool("reading_put", {"doc": handle, **author})
        await client.call_tool("reading_put", {"doc": handle, **blind})
        readers = await client.call_tool("diff", {"doc": handle, "a": "a1", "b": "b1"})
        sheet = await client.call_tool("diff", {"doc": handle, "a": "b1", "b": "intent"})
        finding = sheet.structured_content["findings"][0]
        await client.call_tool(
            "finding_set",
            {"doc": handle, "finding": finding["id"], "status": "reading-error"},
        )
        decided = await client.call_tool("diff", {"doc": handle, "a": "intent", "b": "b1"})
        report = await client.call_tool("report", {"doc": handle, "format": "json"})
        status = await client.call_tool("doc_status", {"doc": handle})
        corrected = {"O:p02:REF:3": {"type": "discourse", "range": oracle.place_at(3, 8)}}
        await client.call_tool(
            "reading_put", {"doc": handle, "reader": blind["reader"], "answers": corrected}
        )
        later = await client.call_tool("diff", {"doc": handle, "a": "intent", "b": "b1"})
    # A comparison needs its two sides.
    assert early.is_error
    (problem,) = early.content
    assert isinstance(problem, TextContent)
    assert "The version has no intent sheet." in problem.text
    # The two readers do not agree in six places, and the reader `a1` has a live alternative:
    # this finding rests on its reading alone.
    content = readers.structured_content
    assert (content["a"], content["b"]) == ("a1", "b1")
    assert [(item["check"], item["readers"]) for item in content["findings"]] == [
        ("DIFF-ATTR", ["a1", "b1"]),
        ("DIFF-ATTR", ["a1", "b1"]),
        ("DIFF-UNIT", ["a1", "b1"]),
        ("DIFF-REF", ["a1", "b1"]),
        ("DIFF-REF", ["a1"]),
        ("DIFF-THESIS", ["a1", "b1"]),
        ("DIFF-QUEST", ["a1", "b1"]),
    ]
    assert {"kind": "CONN", "compared": 2, "agreed": 2} in content["rates"]
    # The sheet is the first side, and its findings rest on the reading of the reader only.
    content = sheet.structured_content
    assert (content["a"], content["b"]) == ("intent", "b1")
    assert [(item["check"], item["quote"]) for item in content["findings"]] == [
        ("DIFF-REF", "this"),
        ("DIFF-THESIS", "I will argue below that they are right"),
    ]
    assert finding["readers"] == ["b1"]
    assert finding["id"] not in {item["id"] for item in readers.structured_content["findings"]}
    # The decision stays with the finding.
    again = decided.structured_content["findings"]
    assert [(item["id"], item["status"]) for item in again] == [
        (finding["id"], "reading-error"),
        (again[1]["id"], "open"),
    ]
    (text,) = decided.content
    assert isinstance(text, TextContent)
    assert "Contested: 2 findings; 1 open." in text.text.splitlines()
    # The report has the findings of each comparison of the version, with the same ids and
    # decisions, and the agreement of each comparison.
    details = report.structured_content["report"]
    listed = {
        item["id"]: item["status"] for group in details["paragraphs"] for item in group["findings"]
    }
    known = {item["id"] for item in readers.structured_content["findings"]} | {
        item["id"] for item in again
    }
    assert known <= set(listed)
    assert listed[finding["id"]] == "reading-error"
    assert [(item["a"], item["b"]) for item in details["comparisons"]] == [
        ("intent", "a1"),
        ("intent", "b1"),
        ("a1", "b1"),
    ]
    compared = [
        item
        for group in details["paragraphs"]
        for item in group["findings"]
        if item["check"].startswith("DIFF-")
    ]
    tiers = {item["tier"]: item for item in status.structured_content["tiers"]}
    assert tiers["T2"]["findings"] == len(compared)
    assert tiers["T2"]["open"] == len(compared) - 1
    # With the corrected answer, the reader and the sheet agree about the word.
    assert [item["check"] for item in later.structured_content["findings"]] == ["DIFF-THESIS"]
    assert {"kind": "REF", "compared": 2, "agreed": 2} in later.structured_content["rates"]


async def test_findings_have_the_flags_of_the_independence_of_their_readers(
    tmp_path: Path,
) -> None:
    """A finding of the drafting session is not independent, and two fresh readers corroborate.

    The flags are in the report and in the result of `diff`.
    """
    blind = oracle.UPTAKE_BLIND
    second = blind | {"reader": blind["reader"] | {"id": "b2"}}
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.UPTAKE_DRAFT.source})
        handle = opened.structured_content["doc"]
        await client.call_tool("intent_put", {"doc": handle, **oracle.UPTAKE_SHEET})
        await client.call_tool("reading_put", {"doc": handle, **oracle.UPTAKE_READING})
        await client.call_tool("reading_put", {"doc": handle, **blind})
        alone = await client.call_tool("diff", {"doc": handle, "a": "intent", "b": "b1"})
        await client.call_tool("reading_put", {"doc": handle, **second})
        both = await client.call_tool("diff", {"doc": handle, "a": "intent", "b": "b1"})
        author = await client.call_tool("diff", {"doc": handle, "a": "intent", "b": "a1"})
        report = await client.call_tool("report", {"doc": handle})
    # One fresh reader has no partner. A second fresh reader with the same findings
    # corroborates them, and the findings keep their ids.
    before = alone.structured_content["findings"]
    after = both.structured_content["findings"]
    assert [item["flags"] for item in before] == [[], []]
    assert [(item["id"], item["flags"]) for item in after] == [
        (before[0]["id"], ["corroborated"]),
        (before[1]["id"], ["corroborated"]),
    ]
    # The reading of the author has the independence `shared`.
    shared = author.structured_content["findings"]
    assert shared
    assert all(item["flags"] == ["not-independent"] for item in shared)
    (text,) = report.content
    assert isinstance(text, TextContent)
    lines = text.text.splitlines()
    backed = [line for line in lines if " Readers: b1. Flags: corroborated. " in line]
    assert sum(1 for line in backed if " DIFF-" in line) == len(after)
    # A finding of a style rule that rests on a reading has the flag too: the two fresh
    # readers take the question as rhetorical.
    assert sum(1 for line in backed if " STY-S03 " in line) == 1
    assert any(" Readers: a1. Flags: not-independent. " in line for line in lines)
    assert "- a1: role author, independence shared; saw text, words, intent." in lines


def of_rules(findings: list[Any]) -> list[tuple[str, str, list[str]]]:
    """Return the findings of the rules `STY-S03` and `STY-T05` among some findings.

    Each finding is its check, its severity and its readers.
    """
    return [
        (item["check"], item["severity"], item["readers"])
        for item in findings
        if item["check"] in {"STY-S03", "STY-T05"}
    ]


async def test_style_rules_read_the_reading_of_each_reader(tmp_path: Path) -> None:
    """A rule that a reading refines gives the finding of each reader, in each tool.

    The draft has the words `Of course` and a question at its end. The reader
    `a1` finds no support for the claim that the words mark, and the reader
    `b1` finds a unit that supports it. The reader `b1` takes the question as
    rhetorical, and the reader `a1` does not.
    """
    source = oracle.UPTAKE_DRAFT.source
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": source})
        handle = opened.structured_content["doc"]
        alone = await client.call_tool("style_check", {"doc": handle})
        await client.call_tool("reading_put", {"doc": handle, **oracle.UPTAKE_READING})
        author = await client.call_tool("style_check", {"doc": handle})
        await client.call_tool("reading_put", {"doc": handle, **oracle.UPTAKE_BLIND})
        both = await client.call_tool("style_check", {"doc": handle})
        report = await client.call_tool("report", {"doc": handle, "format": "json"})
        revised = await client.call_tool("doc_revise", {"doc": handle, "text": source})
    # With no reading, the words are a warning, and the two rules ran without the layer.
    assert of_rules(alone.structured_content["findings"]) == [("STY-T05", "warn", [])]
    states = {rule["id"]: rule.get("without", []) for rule in alone.structured_content["rules"]}
    assert (states["STY-S03"], states["STY-T05"]) == (["syntax", "reading"], ["reading"])
    # For the one reader of the version, the words are a ban: the warning is no finding.
    assert of_rules(author.structured_content["findings"]) == [("STY-T05", "error", ["a1"])]
    (banned,) = [item for item in author.structured_content["findings"] if item["readers"]]
    assert banned["flags"] == ["not-independent"]
    # The second reader keeps the hit of the words, so the warning is a finding again, with
    # the id that it had. The question is a finding of the reader who takes it as rhetorical.
    assert of_rules(both.structured_content["findings"]) == [
        ("STY-T05", "warn", []),
        ("STY-T05", "error", ["a1"]),
        ("STY-S03", "error", ["b1"]),
    ]
    ids = {
        name: [item["id"] for item in result.structured_content["findings"]]
        for name, result in (("alone", alone), ("author", author), ("both", both))
    }
    warning = ids["alone"][0]
    assert warning not in ids["author"]
    assert ids["both"][:2] == [warning, banned["id"]]
    # The text of a result names the reader and the flag of a finding that rests on a reading.
    (text,) = both.content
    assert isinstance(text, TextContent)
    lines = [line for line in text.text.splitlines() if re.match(r"F-\d+ STY-(S03|T05) ", line)]
    assert [line.rsplit(").", 1)[1] for line in lines] == [
        "",
        " Readers: a1. Flags: not-independent.",
        " Readers: b1.",
    ]
    # The layer is present for each paragraph with a word, so the rules ran with it.
    states = {rule["id"]: rule.get("without", []) for rule in both.structured_content["rules"]}
    assert (states["STY-S03"], states["STY-T05"]) == (["syntax"], [])
    # The report and the next version have the same findings of the two rules.
    listed = [
        (item["id"], item["check"], item["readers"])
        for group in report.structured_content["report"]["paragraphs"]
        for item in group["findings"]
        if item["check"].startswith("STY-")
    ]
    assert listed == [
        (item["id"], item["check"], item["readers"]) for item in both.structured_content["findings"]
    ]
    assert of_rules(revised.structured_content["findings"]) == of_rules(
        both.structured_content["findings"]
    )


async def test_executable_has_the_version_of_the_package() -> None:
    """`baroco --version` prints the version of the Python package."""
    result = await procs.run([str(BINARY), "--version"], stdin="")
    assert result.stdout == f"baroco {version('baroco-mcp')}\n"


# ---------------------------------------------------------------- stdio


async def test_a_client_lists_the_tools_over_stdio(tmp_path: Path) -> None:
    """Acceptance of milestone M0: a client starts the server and lists the tools."""
    parameters = StdioServerParameters(
        command=str(SERVER), env={"BAROCO_HOME": str(tmp_path / "workspace")}, cwd=str(tmp_path)
    )
    async with Client(parameters) as client:
        tools = (await client.list_tools()).tools
        result = await client.call_tool("guide", {})
    assert [tool.name for tool in tools] == list(server.TOOLS)
    assert not result.is_error
    assert (tmp_path / "workspace" / "log" / "calls.jsonl").is_file()


def request(number: int, method: str, params: dict[str, Any]) -> bytes:
    """Return one JSON-RPC request of the protocol revision, as a line of bytes."""
    meta = {
        PROTOCOL_VERSION_META_KEY: PROTOCOL,
        CLIENT_INFO_META_KEY: {"name": "baroco-test", "version": "0"},
        CLIENT_CAPABILITIES_META_KEY: {},
    }
    message = {
        "jsonrpc": "2.0",
        "id": number,
        "method": method,
        "params": {**params, "_meta": meta},
    }
    return json.dumps(message).encode() + b"\n"


async def test_results_on_the_wire_have_the_fields_of_the_revision(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Each result has `resultType`; a list result has `ttlMs` and `cacheScope` (section 6.3)."""
    monkeypatch.setenv("BAROCO_HOME", str(tmp_path / "workspace"))
    exchanges: list[tuple[str, dict[str, Any]]] = [
        ("server/discover", {}),
        ("tools/list", {}),
        ("tools/call", {"name": "guide", "arguments": {"topic": "usage"}}),
    ]
    results: list[dict[str, Any]] = []
    with anyio.fail_after(60):
        async with await anyio.open_process(
            [str(SERVER)], stdin=PIPE, stdout=PIPE, stderr=None, cwd=tmp_path
        ) as process:
            assert process.stdin is not None
            assert process.stdout is not None
            lines = BufferedByteReceiveStream(process.stdout)
            for number, (method, params) in enumerate(exchanges):
                await process.stdin.send(request(number, method, params))
                response = json.loads(await lines.receive_until(b"\n", 1_000_000))
                assert response["id"] == number
                results.append(response["result"])
            await process.stdin.aclose()
            assert await process.wait() == 0
    discover, listing, call = results
    assert PROTOCOL in discover["supportedVersions"]
    assert "tools" in discover["capabilities"]
    assert discover["instructions"] == server.INSTRUCTIONS
    assert [tool["name"] for tool in listing["tools"]] == list(server.TOOLS)
    assert (listing["ttlMs"], listing["cacheScope"]) == (0, "private")
    assert {discover["resultType"], listing["resultType"], call["resultType"]} == {"complete"}
    assert call["structuredContent"]["topic"] == "usage"
    assert call["content"][0]["text"] == call["structuredContent"]["text"]
