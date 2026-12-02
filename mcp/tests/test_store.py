"""The workspace on disk: its location and the call log."""

import json
from datetime import UTC, datetime, timedelta, timezone
from pathlib import Path

import pytest

from baroco_mcp import JSON, store
from tests.schemas import faults, load_schemas

SCHEMAS = load_schemas(Path(__file__).resolve().parents[2] / "schema")
NOON = datetime(2026, 12, 2, 12, 0, 0, 123456, tzinfo=UTC)


def log_lines(root: Path) -> list[str]:
    """Return the lines of the call log of the workspace `root`."""
    return (root / "log" / "calls.jsonl").read_text(encoding="utf-8").splitlines()


# ---------------------------------------------------------------- workspace root


def test_workspace_is_dot_baroco_under_the_start_directory(tmp_path: Path) -> None:
    """Without `BAROCO_HOME`, the workspace is `.baroco` where the server starts."""
    assert store.workspace_root({}, tmp_path) == tmp_path / ".baroco"
    assert store.workspace_root({"BAROCO_HOME": ""}, tmp_path) == tmp_path / ".baroco"


def test_workspace_is_baroco_home_when_it_is_set(tmp_path: Path) -> None:
    """`BAROCO_HOME` names the workspace directory."""
    home = tmp_path / "elsewhere"
    assert store.workspace_root({"BAROCO_HOME": str(home)}, tmp_path / "start") == home


def test_relative_baroco_home_is_under_the_start_directory(tmp_path: Path) -> None:
    """A relative `BAROCO_HOME` is relative to the directory where the server starts."""
    assert store.workspace_root({"BAROCO_HOME": "work/space"}, tmp_path) == tmp_path / "work/space"


# ---------------------------------------------------------------- call log


def test_call_record_for_a_result() -> None:
    """A record has the schema id, the time in UTC, the tool, the duration and the outcome."""
    record = store.call_record(tool="guide", at=NOON, seconds=0.0123456, outcome="result")
    assert record == {
        "schema": "baroco/0.1",
        "at": "2026-12-02T12:00:00.123Z",
        "tool": "guide",
        "seconds": 0.012,
        "outcome": "result",
    }


def test_call_record_gives_the_time_in_utc() -> None:
    """A time in another zone is written in UTC."""
    sydney = NOON.astimezone(timezone(timedelta(hours=11)))
    record = store.call_record(tool="guide", at=sydney, seconds=1, outcome="result")
    assert record["at"] == "2026-12-02T12:00:00.123Z"


def test_call_record_keeps_the_code_and_the_message() -> None:
    """A rejected call has a code and a message; a failed call has a message."""
    rejected = store.call_record(
        tool="guide", at=NOON, seconds=1, outcome="rejected", code="unknown-topic", message="No."
    )
    failed = store.call_record(tool="guide", at=NOON, seconds=1, outcome="failed", message="Boom.")
    assert (rejected["code"], rejected["message"]) == ("unknown-topic", "No.")
    assert failed["message"] == "Boom."
    assert "code" not in failed


@pytest.mark.parametrize(
    "record",
    [
        store.call_record(tool="guide", at=NOON, seconds=0.5, outcome="result"),
        store.call_record(
            tool="guide", at=NOON, seconds=2, outcome="rejected", code="bad-request", message="No."
        ),
        store.call_record(tool="guide", at=NOON, seconds=60, outcome="failed", message="Boom."),
    ],
)
def test_call_record_has_the_format_of_the_schema(record: dict[str, JSON]) -> None:
    """Each record is valid for the schema `call`."""
    assert faults(SCHEMAS, "call", record) == []


def test_log_call_creates_the_log_and_appends(tmp_path: Path) -> None:
    """The first call creates the directories; each call adds one line of JSON."""
    root = tmp_path / "new" / ".baroco"
    first = store.call_record(tool="guide", at=NOON, seconds=0.5, outcome="result")
    second = store.call_record(tool="guide", at=NOON, seconds=2, outcome="failed", message="é")
    store.log_call(root, first)
    store.log_call(root, second)
    lines = log_lines(root)
    assert [json.loads(line) for line in lines] == [first, second]
    assert "é" in lines[1]
