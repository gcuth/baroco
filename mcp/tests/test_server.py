"""The MCP server: its tools, its results, its errors and its call log."""

import json
import stat
import sys
from collections.abc import Callable
from pathlib import Path
from typing import cast

import pytest
from mcp import Client
from mcp.types import CallToolResult, TextContent

from baroco_mcp import JSON, prover, server, store
from tests.golden import CASES, expected
from tests.helpers import LEXICON, settings
from tests.schemas import faults, load_schemas

pytestmark = pytest.mark.anyio

REPO = Path(__file__).resolve().parents[2]
SCHEMAS = load_schemas(REPO / "schema")

Stub = Callable[[str], Path]

# A stand-in for `baroco` that gives its subcommand and its request back.
ECHO = """
import json, sys
request = json.load(sys.stdin)
text = f"{sys.argv[1]}: {json.dumps(request, sort_keys=True)}"
append = [{"finding": "F-0001", "status": "fixed", "blame": "text", "reason": sys.argv[1]}]
response = {"schema": "baroco/0.1", "text": text, "request": request, "append": append}
print(json.dumps(response))
"""

# A stand-in for `baroco` that rejects each request.
REJECT = """
import json
error = {"code": "unknown-topic", "message": "The topics are: usage."}
print(json.dumps({"schema": "baroco/0.1", "error": error}))
raise SystemExit(2)
"""


@pytest.fixture
def stub(tmp_path: Path) -> Stub:
    """Return a function that writes an executable Python script and returns its path."""

    def make(code: str) -> Path:
        path = tmp_path / "baroco-stub"
        path.write_text(f"#!{sys.executable}\n{code}", encoding="utf-8")
        path.chmod(path.stat().st_mode | stat.S_IXUSR)
        return path

    return make


@pytest.fixture
def workspace(tmp_path: Path) -> Path:
    """Return the workspace directory of a test."""
    return tmp_path / ".baroco"


def text_of(result: CallToolResult) -> str:
    """Return the text of a tool result that has one text block."""
    (block,) = result.content
    assert isinstance(block, TextContent)
    return block.text


def call_log(workspace: Path) -> list[dict[str, JSON]]:
    """Return the records of the call log."""
    lines = (workspace / "log" / "calls.jsonl").read_text(encoding="utf-8").splitlines()
    return [json.loads(line) for line in lines]


# ---------------------------------------------------------------- tools


async def test_server_lists_the_tools_in_a_fixed_order(stub: Stub, workspace: Path) -> None:
    """The tool list is the list of `server.TOOLS`, and each tool says what it does."""
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        tools = (await client.list_tools()).tools
    assert [tool.name for tool in tools] == list(server.TOOLS)
    assert server.TOOLS == (
        "guide",
        "doc_open",
        "doc_revise",
        "doc_status",
        "words",
        "style_check",
        "lexicon",
        "finding_set",
        "report",
        "syntax_put",
        "syntax_parse",
        "obligations",
        "blind_packet",
        "reading_put",
        "intent_put",
        "source_put",
        "diff",
        "check",
        "reader_state",
        "certify",
        "job",
    )
    for tool in tools:
        assert tool.description
        assert tool.input_schema["type"] == "object"


async def test_guide_takes_an_optional_topic(stub: Stub, workspace: Path) -> None:
    """The input of `guide` is one optional string."""
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        guide = (await client.list_tools()).tools[0]
    assert list(guide.input_schema["properties"]) == ["topic", "section"]
    assert "required" not in guide.input_schema


async def test_tool_result_has_the_text_and_the_response(stub: Stub, workspace: Path) -> None:
    """A result has the text for the reader and the whole response as structured content."""
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        result = await client.call_tool("guide", {"topic": "usage", "section": "Words"})
    request = {"schema": "baroco/0.1", "topic": "usage", "section": "Words"}
    assert not result.is_error
    assert text_of(result) == f"guide: {json.dumps(request, sort_keys=True)}"
    assert result.structured_content == {
        "schema": "baroco/0.1",
        "text": text_of(result),
        "request": request,
    }


async def test_an_argument_that_is_not_given_is_not_sent(stub: Stub, workspace: Path) -> None:
    """A request has no field for an optional argument that the caller left out."""
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        result = await client.call_tool("guide", {})
    assert result.structured_content["request"] == {"schema": "baroco/0.1"}


# ---------------------------------------------------------------- errors


async def test_a_rejected_request_is_a_tool_error_with_the_correction(
    stub: Stub, workspace: Path
) -> None:
    """The error text of the tool is the correction that `baroco` gave."""
    async with Client(server.build_server(settings(stub(REJECT), workspace))) as client:
        result = await client.call_tool("guide", {"topic": "style"})
    assert result.is_error
    assert text_of(result).endswith("The topics are: usage.")


async def test_a_fault_of_the_executable_is_a_tool_error(tmp_path: Path, workspace: Path) -> None:
    """A missing executable gives an error that says what to do."""
    async with Client(server.build_server(settings(tmp_path / "missing", workspace))) as client:
        result = await client.call_tool("guide", {})
    assert result.is_error
    assert "lake build" in text_of(result)


async def test_an_argument_of_the_wrong_type_is_a_tool_error(stub: Stub, workspace: Path) -> None:
    """The server rejects an argument that does not fit the input schema."""
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        result = await client.call_tool("guide", {"topic": ["usage"]})
    assert result.is_error
    assert "topic" in text_of(result)


# ---------------------------------------------------------------- call log


async def test_each_call_is_in_the_call_log(stub: Stub, workspace: Path) -> None:
    """A result and an error each give one record with the tool and the duration."""
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        await client.call_tool("guide", {})
        await client.call_tool("guide", {"topic": ["usage"]})
        await client.list_tools()
    first, second = call_log(workspace)
    assert (first["tool"], first["outcome"]) == ("guide", "result")
    assert (second["tool"], second["outcome"]) == ("guide", "error")
    assert "topic" in str(second["message"])
    for record in (first, second):
        assert faults(SCHEMAS, "call", record) == []


async def test_a_rejected_request_is_in_the_call_log(stub: Stub, workspace: Path) -> None:
    """The record of an error has the text that the caller saw."""
    async with Client(server.build_server(settings(stub(REJECT), workspace))) as client:
        result = await client.call_tool("guide", {"topic": "style"})
    (record,) = call_log(workspace)
    assert record["outcome"] == "error"
    assert record["message"] == text_of(result)


async def test_a_call_of_an_unknown_tool_is_in_the_call_log(stub: Stub, workspace: Path) -> None:
    """A call of a tool that does not exist is an error, and the log names the tool."""
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        result = await client.call_tool("no_such_tool", {})
    assert result.is_error
    (record,) = call_log(workspace)
    assert (record["tool"], record["outcome"]) == ("no_such_tool", "error")


# ---------------------------------------------------------------- doc_open

# A stand-in for `baroco doc_open`: one paragraph with the text of the request.
OPEN = """
import json, sys
request = json.load(sys.stdin)
blocks = {"schema": "baroco/0.1", "sha": "0" * 64, "blocks": [], "seen": request["text"]}
print(json.dumps({
    "schema": "baroco/0.1",
    "doc": "essay-3f9a@v001",
    "title": request.get("title", "none"),
    "paras": [{"id": "p01", "words": 2}],
    "text": "Opened essay-3f9a@v001: 1 paragraph, 2 words.",
    "lexicon": request.get("lexicon"),
    "records": {"blocks": blocks},
    "append": [{"id": "F-0001", "key": "0123456789abcdef"}],
}))
"""


async def test_doc_open_stores_the_records_and_returns_the_rest(
    stub: Stub, workspace: Path
) -> None:
    """The layer records go to the workspace; the result has the handle and the paragraphs."""
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        result = await client.call_tool("doc_open", {"text": "A b.", "title": "Essay"})
    assert not result.is_error
    assert text_of(result) == "Opened essay-3f9a@v001: 1 paragraph, 2 words."
    assert result.structured_content == {
        "schema": "baroco/0.1",
        "doc": "essay-3f9a@v001",
        "title": "Essay",
        "paras": [{"id": "p01", "words": 2}],
        "text": "Opened essay-3f9a@v001: 1 paragraph, 2 words.",
        "lexicon": store.load_lexicon(LEXICON, workspace),
    }
    assert store.load_source(workspace, "essay-3f9a@v001") == "A b."
    assert store.load_record(workspace, "essay-3f9a@v001", "blocks")["seen"] == "A b."


async def test_doc_open_reads_the_text_from_a_file(
    stub: Stub, workspace: Path, tmp_path: Path
) -> None:
    """With a path, the text is the content of the file, byte for byte."""
    draft = tmp_path / "draft.md"
    draft.write_bytes("Naïve — one.\r\n".encode())
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        result = await client.call_tool("doc_open", {"path": str(draft)})
    assert not result.is_error
    assert store.load_source(workspace, "essay-3f9a@v001") == "Naïve — one.\r\n"


@pytest.mark.parametrize(
    ("arguments", "expected"),
    [
        pytest.param({}, "Give the text of the draft or the path of its file.", id="neither"),
        pytest.param(
            {"text": "A b.", "path": "draft.md"},
            "Give the text of the draft or the path of its file, not both.",
            id="both",
        ),
        pytest.param(
            {"path": "no-such-file.md"},
            'The file "no-such-file.md" cannot be read (No such file or directory).',
            id="missing-file",
        ),
    ],
)
async def test_doc_open_refuses_an_input_that_it_cannot_use(
    stub: Stub, workspace: Path, arguments: dict[str, str], expected: str
) -> None:
    """The error text says what to give."""
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        result = await client.call_tool("doc_open", arguments)
    assert result.is_error
    assert expected in text_of(result)
    assert not (workspace / "docs").exists()


async def test_doc_open_refuses_a_file_that_is_not_utf8(
    stub: Stub, workspace: Path, tmp_path: Path
) -> None:
    """A file with bytes that are not UTF-8 is not a draft."""
    draft = tmp_path / "draft.md"
    draft.write_bytes(b"caf\xe9")
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        result = await client.call_tool("doc_open", {"path": str(draft)})
    assert result.is_error
    assert f'The file "{draft}" is not UTF-8 text.' in text_of(result)


async def test_a_fault_of_the_workspace_is_a_tool_error(stub: Stub, workspace: Path) -> None:
    """An error of the store reaches the caller with its text."""
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
        result = await client.call_tool("doc_open", {"text": "Another text."})
    assert result.is_error
    assert 'A document with the id "essay-3f9a" exists with another text.' in text_of(result)


# ---------------------------------------------------------------- words


async def test_words_sends_the_version_and_the_paragraphs(stub: Stub, workspace: Path) -> None:
    """The request has the source and the blocks record of the version, and the paragraph ids."""
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        result = await client.call_tool("words", {"doc": "essay-3f9a@v001", "paras": ["p01"]})
    assert not result.is_error
    request = result.structured_content["request"]
    assert request["source"] == "A b."
    assert request["blocks"] == store.load_record(workspace, "essay-3f9a@v001", "blocks")
    assert request["paras"] == ["p01"]


async def test_words_refuses_a_handle_that_the_workspace_does_not_have(
    stub: Stub, workspace: Path
) -> None:
    """The error says that the document does not exist, or that the text is not a handle."""
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        unknown = await client.call_tool("words", {"doc": "essay-3f9a@v001", "paras": ["p01"]})
        malformed = await client.call_tool("words", {"doc": "../etc", "paras": ["p01"]})
    assert unknown.is_error
    assert 'There is no document "essay-3f9a". Call doc_open first.' in text_of(unknown)
    assert malformed.is_error
    assert '"../etc" is not a handle.' in text_of(malformed)


# ---------------------------------------------------------------- obligations


async def test_obligations_sends_the_version_the_lexicon_and_the_annotations(
    stub: Stub, workspace: Path, tmp_path: Path
) -> None:
    """The request has the layers that raise obligations, and the choices of the caller."""
    handle = "essay-3f9a@v001"
    shared = tmp_path / "lexicon"
    shared.mkdir()
    (shared / "base.json").write_text('{"base": true}', encoding="utf-8")
    (shared / "triggers.json").write_text('{"trigger": {"REF": {"it": {}}}}', encoding="utf-8")
    async with Client(server.build_server(settings(stub(OPEN), workspace, shared))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    store.save_annotation(workspace, handle, {"reader": "s1", "para": "p01", "conllu": "first"})
    async with Client(server.build_server(settings(stub(ECHO), workspace, shared))) as client:
        whole = await client.call_tool("obligations", {"doc": handle})
        part = await client.call_tool(
            "obligations", {"doc": handle, "paras": ["p01"], "kinds": ["REF", "CONN"]}
        )
    request = whole.structured_content["request"]
    assert request["source"] == "A b."
    assert request["blocks"] == store.load_record(workspace, handle, "blocks")
    assert request["lexicon"] == {
        "base": {"base": True},
        "triggers": {"trigger": {"REF": {"it": {}}}},
        "house": None,
        "local": None,
    }
    assert request["syntax"] == {"s1": {"p01": "first"}}
    assert "paras" not in request
    assert "kinds" not in request
    chosen_fields = part.structured_content["request"]
    assert (chosen_fields["paras"], chosen_fields["kinds"]) == (["p01"], ["REF", "CONN"])
    # The tool reads the workspace and writes nothing to the findings log.
    assert len(store.load_log(workspace, handle)) == 1


# ---------------------------------------------------------------- lexicon and style_check


async def test_doc_open_and_style_check_send_the_lexicon(
    stub: Stub, workspace: Path, tmp_path: Path
) -> None:
    """The request has the four lexicon documents; the server does not read their content."""
    shared = tmp_path / "lexicon"
    shared.mkdir()
    (shared / "base.json").write_text('{"anything": 1}', encoding="utf-8")
    (workspace / "lexicon").mkdir(parents=True)
    (workspace / "lexicon" / "local.json").write_text('{"local": true}', encoding="utf-8")
    expected = {
        "base": {"anything": 1},
        "triggers": None,
        "house": None,
        "local": {"local": True},
    }
    async with Client(server.build_server(settings(stub(OPEN), workspace, shared))) as client:
        opened = await client.call_tool("doc_open", {"text": "A b."})
    async with Client(server.build_server(settings(stub(ECHO), workspace, shared))) as client:
        checked = await client.call_tool("style_check", {"doc": "essay-3f9a@v001"})
    assert opened.structured_content["lexicon"] == expected
    assert checked.structured_content["request"]["lexicon"] == expected
    assert checked.structured_content["request"]["source"] == "A b."


async def test_a_missing_base_lexicon_is_a_tool_error(
    stub: Stub, workspace: Path, tmp_path: Path
) -> None:
    """Without the base lexicon, no request goes to the executable."""
    async with Client(server.build_server(settings(stub(ECHO), workspace, tmp_path))) as client:
        result = await client.call_tool("doc_open", {"text": "A b."})
    assert result.is_error
    assert "The base lexicon" in text_of(result)


# ---------------------------------------------------------------- findings log


async def test_tools_send_the_log_and_append_the_new_records(stub: Stub, workspace: Path) -> None:
    """`style_check` and `finding_set` get the log, and their new records go to the log."""
    handle = "essay-3f9a@v001"
    first = {"id": "F-0001", "key": "0123456789abcdef"}
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    assert store.load_log(workspace, handle) == [first]
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        checked = await client.call_tool("style_check", {"doc": handle})
        decided = await client.call_tool(
            "finding_set", {"doc": handle, "finding": "F-0001", "status": "waived", "reason": "r"}
        )
    assert checked.structured_content["request"]["log"] == [first]
    assert "append" not in checked.structured_content
    assert decided.structured_content["request"] == {
        "schema": "baroco/0.1",
        "log": [
            first,
            {"finding": "F-0001", "status": "fixed", "blame": "text", "reason": "style_check"},
        ],
        "finding": "F-0001",
        "status": "waived",
        "reason": "r",
    }
    assert [record.get("reason") for record in store.load_log(workspace, handle)] == [  # type: ignore[union-attr]
        None,
        "style_check",
        "finding_set",
    ]


async def test_report_sends_the_version_the_log_and_the_format(stub: Stub, workspace: Path) -> None:
    """The request of `report` names the version and has its layers, its log and the format."""
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        plain = await client.call_tool("report", {"doc": handle})
        chosen = await client.call_tool(
            "report", {"doc": handle, "format": "json", "min_severity": "warn"}
        )
    request = plain.structured_content["request"]
    assert (request["doc"], request["format"], request["source"]) == (handle, "markdown", "A b.")
    assert "min_severity" not in request
    assert request["log"] == [{"id": "F-0001", "key": "0123456789abcdef"}]
    assert chosen.structured_content["request"]["format"] == "json"
    assert chosen.structured_content["request"]["min_severity"] == "warn"
    assert len(store.load_log(workspace, handle)) == 3  # noqa: PLR2004


# A stand-in for `baroco` that accepts each annotation, with one new finding.
ACCEPT = """
import json, sys
request = json.load(sys.stdin)
kept = {name: request[name] for name in ("reader", "para", "conllu")}
print(json.dumps({
    "schema": "baroco/0.1",
    "accepted": True,
    "text": "Accepted.",
    "request": request,
    "annotation": kept,
    "append": [{"id": "F-0002", "key": "fedcba9876543210"}],
}))
"""

# A stand-in for `baroco` that rejects each annotation for an error of a check.
REFUSE = """
import json
response = {"schema": "baroco/0.1", "accepted": False, "text": "Rejected.", "append": []}
print(json.dumps(response))
"""


async def test_syntax_put_stores_the_annotation_and_the_new_findings(
    stub: Stub, workspace: Path
) -> None:
    """An accepted annotation goes to its file, and its new findings go to the log."""
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    store.save_annotation(workspace, handle, {"reader": "parser", "para": "p01", "conllu": "x"})
    arguments = {"doc": handle, "para": "p01", "reader": "s1", "conllu": "1\tA\n"}
    async with Client(server.build_server(settings(stub(ACCEPT), workspace))) as client:
        result = await client.call_tool("syntax_put", arguments)
    assert not result.is_error
    assert text_of(result) == "Accepted."
    request = result.structured_content["request"]
    assert (request["para"], request["reader"], request["conllu"]) == ("p01", "s1", "1\tA\n")
    assert (request["source"], request["log"]) == (
        "A b.",
        [{"id": "F-0001", "key": "0123456789abcdef"}],
    )
    # The triggers of the lexicon and the annotations of the other readers decide which
    # obligations the annotation adds.
    assert request["lexicon"] == store.load_lexicon(LEXICON, workspace)
    assert request["syntax"] == {"parser": {"p01": "x"}}
    assert "doc" not in request
    # The fields for the workspace are not in the result.
    assert "annotation" not in result.structured_content
    assert "append" not in result.structured_content
    path = store.version_dir(workspace, handle) / "syntax" / "s1" / "p01.conllu"
    assert path.read_text(encoding="utf-8") == "1\tA\n"
    assert [record["id"] for record in store.load_log(workspace, handle)] == ["F-0001", "F-0002"]  # type: ignore[index, call-overload]


async def test_syntax_put_stores_nothing_for_a_rejected_annotation(
    stub: Stub, workspace: Path
) -> None:
    """An annotation with an error is a result, and the workspace does not change."""
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    arguments = {"doc": handle, "para": "p01", "reader": "s1", "conllu": "1\tA\n"}
    async with Client(server.build_server(settings(stub(REFUSE), workspace))) as client:
        result = await client.call_tool("syntax_put", arguments)
    assert not result.is_error
    assert result.structured_content["accepted"] is False
    assert not (store.version_dir(workspace, handle) / "syntax").exists()
    assert len(store.load_log(workspace, handle)) == 1


# A stand-in for `baroco` that accepts each reading: the record for the workspace has the
# record of the reader and the units of the request, after the units of the stored reading.
KEEP = """
import json, sys
request = json.load(sys.stdin)
stored = request.get("reading") or {"units": []}
record = {"reader": request["reader"], "units": stored["units"] + request.get("units", [])}
print(json.dumps({
    "schema": "baroco/0.1",
    "accepted": True,
    "text": "Accepted.",
    "request": request,
    "reading": record,
    "append": [{"id": "F-0002", "key": "fedcba9876543210"}],
}))
"""

B1 = {"id": "b1", "role": "blind", "independence": "fresh", "saw": ["text"]}


async def test_reading_put_sends_the_stored_reading_and_stores_the_record(
    stub: Stub, workspace: Path
) -> None:
    """The request has the layers of the version and the stored reading of the reader.

    The record of an accepted reading goes to the file of the reader, and the
    new findings go to the log. The record is not in the result.
    """
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    store.save_annotation(workspace, handle, {"reader": "s1", "para": "p01", "conllu": "x"})
    async with Client(server.build_server(settings(stub(KEEP), workspace))) as client:
        first = await client.call_tool(
            "reading_put", {"doc": handle, "reader": B1, "units": [{"id": "u1"}]}
        )
        second = await client.call_tool(
            "reading_put",
            {
                "doc": handle,
                "reader": B1,
                "units": [{"id": "u2"}],
                "chains": [{"id": "e1"}],
                "answers": {"O:p01:REF:0": {"type": "generic"}},
                "gist": {"thesis": None},
                "reviews": {"b2": {"P1": {"say": "it rains", "answer": "same"}}},
                "remove": ["u9"],
            },
        )
        other = await client.call_tool("reading_put", {"doc": handle, "reader": B1 | {"id": "b2"}})
    assert not first.is_error
    assert text_of(first) == "Accepted."
    request = first.structured_content["request"]
    assert (request["source"], request["reader"], request["units"]) == ("A b.", B1, [{"id": "u1"}])
    assert request["lexicon"] == store.load_lexicon(LEXICON, workspace)
    assert request["syntax"] == {"s1": {"p01": "x"}}
    assert request["log"] == [{"id": "F-0001", "key": "0123456789abcdef"}]
    # The first call has no stored reading, and no section that the caller did not give.
    absent = ("reading", "chains", "answers", "gist", "reviews", "remove")
    assert all(name not in request for name in absent)
    assert "doc" not in request
    # The record is for the workspace, and the result does not have it.
    assert "reading" not in first.structured_content
    assert "append" not in first.structured_content
    # The second call has the stored reading of the reader, and each section of the caller.
    again = second.structured_content["request"]
    assert again["reading"] == {"reader": B1, "units": [{"id": "u1"}]}
    assert (again["chains"], again["gist"], again["remove"]) == (
        [{"id": "e1"}],
        {"thesis": None},
        ["u9"],
    )
    assert again["answers"] == {"O:p01:REF:0": {"type": "generic"}}
    assert again["reviews"] == {"b2": {"P1": {"say": "it rains", "answer": "same"}}}
    assert store.load_reading(workspace, handle, "b1") == {
        "reader": B1,
        "units": [{"id": "u1"}, {"id": "u2"}],
    }
    # Another reader has another file.
    assert "reading" not in other.structured_content["request"]
    assert store.load_reading(workspace, handle, "b2") == {"reader": B1 | {"id": "b2"}, "units": []}
    assert [record["id"] for record in store.load_log(workspace, handle)] == [  # type: ignore[index, call-overload]
        "F-0001",
        "F-0002",
        "F-0002",
        "F-0002",
    ]


async def test_reading_put_stores_nothing_for_a_rejected_reading(
    stub: Stub, workspace: Path
) -> None:
    """A reading with an error is a result, and the workspace does not change."""
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    async with Client(server.build_server(settings(stub(REFUSE), workspace))) as client:
        result = await client.call_tool("reading_put", {"doc": handle, "reader": B1})
    assert not result.is_error
    assert result.structured_content["accepted"] is False
    assert not (store.version_dir(workspace, handle) / "readings").exists()
    assert len(store.load_log(workspace, handle)) == 1


async def test_reading_put_sends_a_reader_record_with_no_safe_name_as_it_is(
    stub: Stub, workspace: Path
) -> None:
    """The server reads no file for a name that is not safe: the executable rejects the record."""
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        unsafe = await client.call_tool(
            "reading_put", {"doc": handle, "reader": B1 | {"id": "../b1"}}
        )
        nameless = await client.call_tool("reading_put", {"doc": handle, "reader": {}})
    assert unsafe.structured_content["request"]["reader"]["id"] == "../b1"
    assert "reading" not in unsafe.structured_content["request"]
    assert nameless.structured_content["request"]["reader"] == {}
    assert not (store.version_dir(workspace, handle) / "readings").exists()


async def test_reading_put_takes_the_last_version_only(stub: Stub, workspace: Path) -> None:
    """A reading is for the last version of a document."""
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    async with Client(server.build_server(settings(stub(REVISE), workspace))) as client:
        await client.call_tool("doc_revise", {"doc": "essay-3f9a@v001", "text": "A c."})
    async with Client(server.build_server(settings(stub(KEEP), workspace))) as client:
        result = await client.call_tool("reading_put", {"doc": "essay-3f9a@v001", "reader": B1})
    assert result.is_error
    assert not (store.version_dir(workspace, "essay-3f9a@v001") / "readings").exists()


# A stand-in for `baroco` that gives a packet. A request with no reader gets a new reader,
# with a name after the names of the request, and the record of an empty reading for the
# workspace.
PACKET = """
import json, sys
request = json.load(sys.stdin)
name = request.get("reader") or "b" + str(len(request["readers"]) + 1)
record = {"id": name, "role": "blind", "independence": "fresh", "saw": ["text", "words"]}
response = {"schema": "baroco/0.1", "text": "Packet.", "request": request, "reader": record}
if "reader" not in request:
    response["reading"] = {"reader": record, "units": []}
print(json.dumps(response))
"""


async def test_blind_packet_sends_what_a_blind_reader_may_see_and_nothing_else(
    stub: Stub, workspace: Path
) -> None:
    """The request has the version, the lexicon, the annotations and the records of the readers.

    It has no reading, no findings log, no handle and no path: the executable
    cannot put into a packet what it does not get.
    """
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    store.save_annotation(workspace, handle, {"reader": "s1", "para": "p01", "conllu": "rows"})
    author = {"id": "a1", "role": "author", "independence": "shared", "saw": ["intent"]}
    secret: dict[str, JSON] = {"id": "u1", "gloss": "what the author means"}
    store.save_reading(workspace, handle, {"reader": author, "units": [secret]})
    async with Client(server.build_server(settings(stub(PACKET), workspace))) as client:
        result = await client.call_tool("blind_packet", {"doc": handle})
        chosen = await client.call_tool(
            "blind_packet", {"doc": handle, "paras": ["p01"], "level": "syntax"}
        )
    assert not result.is_error
    assert text_of(result) == "Packet."
    request = result.structured_content["request"]
    assert sorted(request) == [
        "blocks",
        "level",
        "lexicon",
        "readers",
        "schema",
        "source",
        "syntax",
    ]
    assert (request["source"], request["level"]) == ("A b.", "words")
    assert request["lexicon"] == store.load_lexicon(LEXICON, workspace)
    assert request["syntax"] == {"s1": {"p01": "rows"}}
    # The record of a reader is in the request, and its reading is not.
    assert request["readers"] == {"a1": author}
    sent = json.dumps(request)
    assert "what the author means" not in sent
    assert "F-0001" not in sent
    assert str(workspace) not in sent
    assert handle not in sent
    again = chosen.structured_content["request"]
    assert (again["paras"], again["level"]) == (["p01"], "syntax")
    assert "reader" not in again


async def test_blind_packet_stores_the_empty_reading_of_a_new_reader(
    stub: Stub, workspace: Path
) -> None:
    """The name of a new reader is in the workspace, so the next new reader gets another name."""
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    async with Client(server.build_server(settings(stub(PACKET), workspace))) as client:
        first = await client.call_tool("blind_packet", {"doc": handle})
        second = await client.call_tool("blind_packet", {"doc": handle})
    record = first.structured_content["reader"]
    assert record["id"] == "b1"
    # The record of the reading is for the workspace, and the result does not have it.
    assert "reading" not in first.structured_content
    assert store.load_reading(workspace, handle, "b1") == {"reader": record, "units": []}
    assert second.structured_content["request"]["readers"] == {"b1": record}
    assert second.structured_content["reader"]["id"] == "b2"
    assert sorted(store.load_readings(workspace, handle)) == ["b1", "b2"]
    # A packet writes nothing to the findings log.
    assert len(store.load_log(workspace, handle)) == 1


async def test_blind_packet_for_a_reader_of_the_version_writes_nothing(
    stub: Stub, workspace: Path
) -> None:
    """One more packet for a reader has the name of the reader, and the workspace is the same."""
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    stored: dict[str, JSON] = {"reader": B1, "units": [{"id": "u1"}]}
    store.save_reading(workspace, handle, stored)
    async with Client(server.build_server(settings(stub(PACKET), workspace))) as client:
        result = await client.call_tool(
            "blind_packet", {"doc": handle, "reader": "b1", "paras": ["p01"]}
        )
    assert result.structured_content["request"]["reader"] == "b1"
    assert result.structured_content["reader"]["id"] == "b1"
    assert store.load_readings(workspace, handle) == {"b1": stored}


async def test_blind_packet_takes_the_last_version_only(stub: Stub, workspace: Path) -> None:
    """A blind reader reads the last version: a packet of an earlier version is refused."""
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    async with Client(server.build_server(settings(stub(REVISE), workspace))) as client:
        await client.call_tool("doc_revise", {"doc": "essay-3f9a@v001", "text": "A c."})
    async with Client(server.build_server(settings(stub(PACKET), workspace))) as client:
        result = await client.call_tool("blind_packet", {"doc": "essay-3f9a@v001"})
    assert result.is_error
    assert 'The last version is "essay-3f9a@v002"' in text_of(result)
    assert not (store.version_dir(workspace, "essay-3f9a@v001") / "readings").exists()


# A stand-in for `baroco` that accepts each intent sheet: the record for the workspace has
# the thesis of the request.
SHEET = """
import json, sys
request = json.load(sys.stdin)
print(json.dumps({
    "schema": "baroco/0.1",
    "accepted": True,
    "text": "Accepted.",
    "request": request,
    "intent": {"thesis": request.get("thesis")},
}))
"""


async def test_intent_put_sends_the_stored_sheet_and_stores_the_record(
    stub: Stub, workspace: Path
) -> None:
    """The request has the version, the stored sheet and the parts of the caller.

    The record of an accepted sheet goes to the file of the version. The
    record is not in the result.
    """
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    store.save_annotation(workspace, handle, {"reader": "s1", "para": "p01", "conllu": "x"})
    thesis = {"gloss": "A thesis."}
    async with Client(server.build_server(settings(stub(SHEET), workspace))) as client:
        first = await client.call_tool("intent_put", {"doc": handle, "thesis": thesis})
        second = await client.call_tool(
            "intent_put",
            {
                "doc": handle,
                "claims": [{"gloss": "A claim."}],
                "referents": {"O:p01:REF:0": {"para": "p01", "span": [0, 1]}},
                "opponents": [{"id": "humean", "paras": ["p01"]}],
                "terms": {"mind": "a note"},
            },
        )
    assert not first.is_error
    assert text_of(first) == "Accepted."
    request = first.structured_content["request"]
    assert (request["source"], request["thesis"]) == ("A b.", thesis)
    assert request["lexicon"] == store.load_lexicon(LEXICON, workspace)
    assert request["syntax"] == {"s1": {"p01": "x"}}
    # The first call has no stored sheet, and no part that the caller did not give.
    assert sorted(request) == ["blocks", "lexicon", "schema", "source", "syntax", "thesis"]
    # The record is for the workspace, and the result does not have it.
    assert "intent" not in first.structured_content
    # The second call has the stored sheet, and each part of the caller.
    again = second.structured_content["request"]
    assert again["intent"] == {"thesis": thesis}
    assert "thesis" not in again
    assert (again["claims"], again["terms"]) == ([{"gloss": "A claim."}], {"mind": "a note"})
    assert again["referents"] == {"O:p01:REF:0": {"para": "p01", "span": [0, 1]}}
    assert again["opponents"] == [{"id": "humean", "paras": ["p01"]}]
    assert store.load_intent(workspace, handle) == {"thesis": None}
    # A sheet writes nothing to the findings log.
    assert len(store.load_log(workspace, handle)) == 1


async def test_intent_put_stores_nothing_for_a_rejected_sheet(stub: Stub, workspace: Path) -> None:
    """A sheet with an error is a result, and the workspace does not change."""
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    async with Client(server.build_server(settings(stub(REFUSE), workspace))) as client:
        result = await client.call_tool("intent_put", {"doc": handle})
    assert not result.is_error
    assert result.structured_content["accepted"] is False
    assert store.load_intent(workspace, handle) is None


async def test_intent_put_takes_the_last_version_only(stub: Stub, workspace: Path) -> None:
    """An intent sheet is for the last version of a document."""
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    async with Client(server.build_server(settings(stub(REVISE), workspace))) as client:
        await client.call_tool("doc_revise", {"doc": "essay-3f9a@v001", "text": "A c."})
    async with Client(server.build_server(settings(stub(SHEET), workspace))) as client:
        result = await client.call_tool("intent_put", {"doc": "essay-3f9a@v001"})
    assert result.is_error
    assert store.load_intent(workspace, "essay-3f9a@v001") is None


@pytest.mark.parametrize("name", ["style_check", "report"])
async def test_tools_with_findings_send_the_annotations_of_the_version(
    stub: Stub, workspace: Path, name: str
) -> None:
    """The request of a tool that gives findings has the annotations of each reader."""
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    store.save_annotation(workspace, handle, {"reader": "s1", "para": "p01", "conllu": "first"})
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        result = await client.call_tool(name, {"doc": handle})
    assert result.structured_content["request"]["syntax"] == {"s1": {"p01": "first"}}


async def test_doc_status_sends_the_annotations_of_the_version(stub: Stub, workspace: Path) -> None:
    """The request of `doc_status` has the annotations of each reader, and writes nothing."""
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    store.save_annotation(workspace, handle, {"reader": "s1", "para": "p01", "conllu": "first"})
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        result = await client.call_tool("doc_status", {"doc": handle})
    request = result.structured_content["request"]
    assert request["syntax"] == {"s1": {"p01": "first"}}
    assert (request["doc"], request["records"]) == (handle, {})
    assert request["readings"] == {}
    assert len(store.load_log(workspace, handle)) == 1


@pytest.mark.parametrize("name", ["doc_status", "report"])
async def test_tools_that_count_tier_3_send_a_profile(
    stub: Stub, workspace: Path, tmp_path: Path, name: str
) -> None:
    """The request of a tool with the findings of tier T3 has the document of a profile.

    A caller who names no profile gets the profile `specialist`.
    """
    handle = "essay-3f9a@v001"
    profiles = tmp_path / "profiles"
    profiles.mkdir()
    for profile in ("specialist", "sceptic"):
        document: dict[str, JSON] = {"schema": "baroco/0.1", "name": profile, "accepts": []}
        (profiles / f"{profile}.json").write_text(json.dumps(document), encoding="utf-8")
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    chosen = settings(stub(ECHO), workspace, profiles=profiles)
    async with Client(server.build_server(chosen)) as client:
        plain = await client.call_tool(name, {"doc": handle})
        named = await client.call_tool(name, {"doc": handle, "profile": "sceptic"})
        unknown = await client.call_tool(name, {"doc": handle, "profile": "expert"})
    assert plain.structured_content["request"]["profile"]["name"] == "specialist"
    assert named.structured_content["request"]["profile"]["name"] == "sceptic"
    assert unknown.is_error
    assert text_of(unknown).endswith(
        ': There is no profile "expert". The profiles are: sceptic, specialist.'
    )


@pytest.mark.parametrize("name", ["doc_status", "report"])
async def test_tools_that_count_tier_3_send_the_runs_of_the_proof_files(
    stub: Stub, workspace: Path, name: str
) -> None:
    """The request of a tool with the findings of tier T3 has the runs of the document.

    The labelling of the steps reads the verdicts of the logic, and a verdict
    can rest on the run of a proof file. These tools run no proof file: they
    give the runs that a check of tier T4 made.
    """
    handle = "essay-3f9a@v001"
    proof = "ab" * 32
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        before = await client.call_tool(name, {"doc": handle})
        run = prover.Run(
            elaborated=True, axioms=("propext",), stopped=False, seconds=0.5, output=""
        )
        record = store.proof_record(proof, run, budget=20.0, version=server.VERSION)
        store.save_proof(workspace, handle, record, "theorem step : True := by trivial\n")
        after = await client.call_tool(name, {"doc": handle})
    assert before.structured_content["request"]["proofs"] == {}
    assert after.structured_content["request"]["proofs"] == {
        proof: {"elaborated": True, "axioms": ["propext"], "stopped": False}
    }


@pytest.mark.parametrize("name", ["doc_status", "report", "style_check"])
async def test_tools_that_read_a_version_send_its_readings(
    stub: Stub, workspace: Path, name: str
) -> None:
    """The request of a tool that runs the style rules of a version has its readings.

    A rule that a reading refines reads the document as each reader reads it.
    """
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    record: dict[str, JSON] = {"reader": {"id": "b1"}, "units": []}
    store.save_reading(workspace, handle, record)
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        result = await client.call_tool(name, {"doc": handle})
    assert result.structured_content["request"]["readings"] == {"b1": record}


# A stand-in for `baroco` that makes the second version of the document of `OPEN`.
REVISE = """
import json, sys
request = json.load(sys.stdin)
blocks = {"schema": "baroco/0.1", "sha": "1" * 64, "blocks": []}
print(json.dumps({
    "schema": "baroco/0.1",
    "doc": "essay-3f9a@v002",
    "text": "Revised.",
    "request": request,
    "records": {"blocks": blocks},
    "append": [],
    "annotations": [{"reader": "s1", "para": "p01", "conllu": "carried"}],
    "stale": [{"reader": "s1", "para": "p01"}],
    "readings": [{"reader": {"id": "b1"}, "units": []}],
    "stale_readings": [{"reader": "b1", "para": "p01"}],
    "intent": {"thesis": {"gloss": "carried"}},
    "stale_intent": ["p01"],
}))
"""


async def test_doc_revise_sends_the_annotations_and_stores_those_of_the_next_version(
    stub: Stub, workspace: Path
) -> None:
    """The request has the annotations of the version, and the next version gets new ones.

    The annotations of the next version are those in the response.
    """
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    store.save_annotation(workspace, handle, {"reader": "s1", "para": "p01", "conllu": "first"})
    before: dict[str, JSON] = {"reader": {"id": "b1"}, "units": [{"id": "u1"}]}
    store.save_reading(workspace, handle, before)
    async with Client(server.build_server(settings(stub(REVISE), workspace))) as client:
        result = await client.call_tool("doc_revise", {"doc": handle, "text": "A c."})
    assert not result.is_error
    assert result.structured_content["request"]["syntax"] == {"s1": {"p01": "first"}}
    assert result.structured_content["stale"] == [{"reader": "s1", "para": "p01"}]
    assert "annotations" not in result.structured_content
    assert store.load_annotations(workspace, "essay-3f9a@v002") == {"s1": {"p01": "carried"}}
    assert store.load_annotations(workspace, handle) == {"s1": {"p01": "first"}}
    # The request has the readings of the version, and the next version gets the records of
    # the response. The result names the stale paragraphs and does not have the records.
    assert result.structured_content["request"]["readings"] == {"b1": before}
    assert result.structured_content["stale_readings"] == [{"reader": "b1", "para": "p01"}]
    assert "readings" not in result.structured_content
    assert store.load_readings(workspace, "essay-3f9a@v002") == {
        "b1": {"reader": {"id": "b1"}, "units": []}
    }
    assert store.load_readings(workspace, handle) == {"b1": before}


async def test_doc_revise_sends_the_intent_sheet_and_stores_that_of_the_next_version(
    stub: Stub, workspace: Path
) -> None:
    """The request has the sheet of the version, and the next version gets the new record."""
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        bare = await client.call_tool("doc_status", {"doc": handle})
    sheet: dict[str, JSON] = {"thesis": {"gloss": "first"}}
    store.save_intent(workspace, handle, sheet)
    async with Client(server.build_server(settings(stub(REVISE), workspace))) as client:
        result = await client.call_tool("doc_revise", {"doc": handle, "text": "A c."})
    assert not result.is_error
    assert result.structured_content["request"]["intent"] == sheet
    assert result.structured_content["stale_intent"] == ["p01"]
    assert "intent" not in result.structured_content
    assert store.load_intent(workspace, "essay-3f9a@v002") == {"thesis": {"gloss": "carried"}}
    assert store.load_intent(workspace, handle) == sheet
    # A version with no sheet sends none.
    assert "intent" not in bare.structured_content["request"]


@pytest.mark.parametrize("name", ["doc_status", "report"])
async def test_tools_that_read_a_version_send_its_intent_sheet(
    stub: Stub, workspace: Path, name: str
) -> None:
    """The request of a tool for the drafting session has the intent sheet of the version."""
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    sheet: dict[str, JSON] = {"thesis": {"gloss": "first"}}
    store.save_intent(workspace, handle, sheet)
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        result = await client.call_tool(name, {"doc": handle})
        packet = await client.call_tool("words", {"doc": handle, "paras": ["p01"]})
    assert result.structured_content["request"]["intent"] == sheet
    # A tool of a blind reader does not get the sheet.
    assert "intent" not in packet.structured_content["request"]


async def test_diff_sends_the_readings_and_the_intent_sheet_and_appends_the_findings(
    stub: Stub, workspace: Path
) -> None:
    """The request has the layers of the version and the two sides. The findings go to the log."""
    handle = "essay-3f9a@v001"
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    store.save_annotation(workspace, handle, {"reader": "s1", "para": "p01", "conllu": "x"})
    stored: dict[str, JSON] = {"reader": B1, "units": []}
    sheet: dict[str, JSON] = {"thesis": {"gloss": "first"}}
    store.save_reading(workspace, handle, stored)
    store.save_intent(workspace, handle, sheet)
    async with Client(server.build_server(settings(stub(ECHO), workspace))) as client:
        result = await client.call_tool("diff", {"doc": handle, "a": "intent", "b": "b1"})
        chosen = await client.call_tool(
            "diff", {"doc": handle, "a": "b1", "b": "b1", "kinds": ["REF"]}
        )
    request = result.structured_content["request"]
    assert sorted(request) == [
        "a",
        "b",
        "blocks",
        "intent",
        "lexicon",
        "log",
        "readings",
        "schema",
        "source",
        "syntax",
    ]
    assert (request["a"], request["b"]) == ("intent", "b1")
    assert request["readings"] == {"b1": stored}
    assert request["intent"] == sheet
    assert request["syntax"] == {"s1": {"p01": "x"}}
    assert request["log"] == [{"id": "F-0001", "key": "0123456789abcdef"}]
    assert chosen.structured_content["request"]["kinds"] == ["REF"]
    # The new records of the response are in the log, and the result does not have them.
    assert "append" not in result.structured_content
    assert len(store.load_log(workspace, handle)) == 3  # noqa: PLR2004


WORKSPACE_FIELDS: dict[str, set[str]] = {
    "doc_open": {"records", "append"},
    "doc_revise": {"records", "append", "annotations", "readings", "intent"},
    "style_check": {"append"},
    "finding_set": {"append"},
    "report": {"append"},
    "lexicon": {"local"},
    "syntax_put": {"annotation", "append"},
    "syntax_parse": {"annotation", "append", "parse"},
    "blind_packet": {"reading"},
    "reading_put": {"reading", "append"},
    "intent_put": {"intent"},
    "diff": {"append"},
    "check": {"append", "prove"},
    "certify": {"cert", "job_record"},
}
"""For a subcommand: the fields of its response that are for the workspace or for the
server. The server reads the proof files of `check` and runs Lean on them."""


@pytest.mark.parametrize(("subcommand", "case"), CASES, ids=[f"{s}/{c}" for s, c in CASES])
def test_the_server_keeps_only_the_fields_for_the_workspace(subcommand: str, case: str) -> None:
    """A tool result leaves out a field of a response only if the field is not for the client.

    The server leaves out each field with a name of `STORED`. A field with
    such a name that is data for the client would not reach the client.
    """
    response = expected(subcommand, case)
    kept = set(response) & server.STORED
    assert kept <= WORKSPACE_FIELDS.get(subcommand, set()), (
        f"the response of {subcommand} has a field for the client with the name of a field "
        "for the workspace"
    )


# A stand-in for `baroco` that asks for one more proof file in each response of `check`.
ASKING = """
import hashlib, json, sys
request = json.load(sys.stdin)
count = len(request["proofs"])
source = f"proof file {count}\\n"
prove = [{"id": hashlib.sha256(source.encode()).hexdigest(), "source": source}]
response = {"schema": "baroco/0.1", "text": f"runs: {count}", "prove": prove, "append": []}
print(json.dumps(response))
"""

# A stand-in for Lean that accepts each file.
ACCEPTING = "print(\"'step' does not depend on any axioms\")\n"


async def test_check_runs_the_proof_files_of_four_rounds_at_most(
    stub: Stub, workspace: Path, tmp_path: Path
) -> None:
    """A check ends after four rounds of proof files, also if the executable asks for more.

    The executable asks for a file only if the request has no run of it, and
    a step waits for two files at most. The limit is for an executable with a
    fault.
    """
    handle = "essay-3f9a@v001"
    profiles = tmp_path / "profiles"
    profiles.mkdir()
    document: dict[str, JSON] = {"schema": "baroco/0.1", "name": "specialist", "accepts": []}
    (profiles / "specialist.json").write_text(json.dumps(document), encoding="utf-8")
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    lean = tmp_path / "lean-stub.py"
    lean.write_text(ACCEPTING, encoding="utf-8")
    chosen = settings(stub(ASKING), workspace, profiles=profiles, lean=(sys.executable, str(lean)))
    async with Client(server.build_server(chosen)) as client:
        result = await client.call_tool("check", {"doc": handle, "reader": "b1", "tiers": ["T4"]})
    assert text_of(result) == f"runs: {server.PROOF_ROUNDS}"
    assert "prove" not in result.structured_content
    records = sorted((workspace / "docs" / "essay-3f9a" / "proofs").glob("*.json"))
    assert len(records) == server.PROOF_ROUNDS
    sources = sorted((workspace / "docs" / "essay-3f9a" / "proofs").glob("*.lean"))
    assert sorted(path.read_text(encoding="utf-8") for path in sources) == [
        f"proof file {number}\n" for number in range(server.PROOF_ROUNDS)
    ]


async def test_check_sends_the_reading_and_the_profile_and_appends_the_findings(
    stub: Stub, workspace: Path, tmp_path: Path
) -> None:
    """The request has the layers of the version and a profile. The findings go to the log.

    A caller who names no profile gets the profile `specialist`.
    """
    handle = "essay-3f9a@v001"
    profiles = tmp_path / "profiles"
    profiles.mkdir()
    for name in ("specialist", "sceptic"):
        document: dict[str, JSON] = {"schema": "baroco/0.1", "name": name, "accepts": []}
        (profiles / f"{name}.json").write_text(json.dumps(document), encoding="utf-8")
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    store.save_annotation(workspace, handle, {"reader": "s1", "para": "p01", "conllu": "x"})
    stored: dict[str, JSON] = {"reader": B1, "units": []}
    store.save_reading(workspace, handle, stored)
    chosen = settings(stub(ECHO), workspace, profiles=profiles)
    async with Client(server.build_server(chosen)) as client:
        arguments = {"doc": handle, "reader": "b1", "tiers": ["T3"]}
        result = await client.call_tool("check", arguments)
        named = await client.call_tool("check", arguments | {"profile": "sceptic"})
        unknown = await client.call_tool("check", arguments | {"profile": "expert"})
        limited = await client.call_tool("check", arguments | {"steps": ["s2"]})
    assert limited.structured_content["request"]["steps"] == ["s2"]
    request = result.structured_content["request"]
    assert sorted(request) == [
        "blocks",
        "lexicon",
        "log",
        "profile",
        "proofs",
        "reader",
        "readings",
        "schema",
        "source",
        "syntax",
        "tiers",
    ]
    assert (request["reader"], request["tiers"], request["proofs"]) == ("b1", ["T3"], {})
    assert request["profile"]["name"] == server.DEFAULT_PROFILE == "specialist"
    assert named.structured_content["request"]["profile"]["name"] == "sceptic"
    assert request["readings"] == {"b1": stored}
    assert request["syntax"] == {"s1": {"p01": "x"}}
    # The log of the second request has the record that the first call appended.
    assert len(request["log"]) == 1
    assert len(named.structured_content["request"]["log"]) == 2  # noqa: PLR2004
    appended = cast("list[dict[str, JSON]]", store.load_log(workspace, handle))[1:]
    assert [record["reason"] for record in appended] == ["check", "check", "check"]
    # A name of no profile is an error of the tool, and the tool calls no subcommand.
    assert unknown.is_error
    assert text_of(unknown).endswith(
        ': There is no profile "expert". The profiles are: sceptic, specialist.'
    )


async def test_reader_state_sends_the_reading_and_the_document_of_the_profile(
    stub: Stub, workspace: Path, tmp_path: Path
) -> None:
    """The request has the layers of the version, and the profile that the caller names."""
    handle = "essay-3f9a@v001"
    profiles = tmp_path / "profiles"
    profiles.mkdir()
    sceptic: dict[str, JSON] = {"schema": "baroco/0.1", "name": "sceptic", "accepts": []}
    (profiles / "sceptic.json").write_text(json.dumps(sceptic), encoding="utf-8")
    async with Client(server.build_server(settings(stub(OPEN), workspace))) as client:
        await client.call_tool("doc_open", {"text": "A b."})
    store.save_annotation(workspace, handle, {"reader": "s1", "para": "p01", "conllu": "x"})
    stored: dict[str, JSON] = {"reader": B1, "units": []}
    store.save_reading(workspace, handle, stored)
    chosen = settings(stub(ECHO), workspace, profiles=profiles)
    async with Client(server.build_server(chosen)) as client:
        arguments = {"doc": handle, "reader": "b1", "profile": "sceptic", "at": "u1"}
        result = await client.call_tool("reader_state", arguments)
        unknown = await client.call_tool("reader_state", arguments | {"profile": "expert"})
    request = result.structured_content["request"]
    assert sorted(request) == [
        "at",
        "blocks",
        "lexicon",
        "profile",
        "reader",
        "readings",
        "schema",
        "source",
        "syntax",
    ]
    assert (request["reader"], request["at"]) == ("b1", "u1")
    assert request["profile"] == sceptic
    assert request["readings"] == {"b1": stored}
    assert request["syntax"] == {"s1": {"p01": "x"}}
    # A name of no profile is an error of the tool, which names the profiles.
    assert unknown.is_error
    assert text_of(unknown).endswith(': There is no profile "expert". The profiles are: sceptic.')
    # The tool reads the workspace and writes nothing to the findings log.
    assert len(store.load_log(workspace, handle)) == 1


# ---------------------------------------------------------------- settings


def test_settings_come_from_the_environment_and_the_start_directory(tmp_path: Path) -> None:
    """The executable and the lexicon are in the repository; the workspace is where it is set."""
    chosen = server.settings({"BAROCO_HOME": "work"}, tmp_path)
    assert chosen.binary == REPO / ".lake" / "build" / "bin" / "baroco"
    assert chosen.lexicon == REPO / "lexicon"
    assert chosen.profiles == REPO / "profiles"
    assert chosen.workspace == store.workspace_root({"BAROCO_HOME": "work"}, tmp_path)
