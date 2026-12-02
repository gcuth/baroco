"""The workspace on disk.

The workspace holds the documents, their layers, the local lexicon and the
call log. Each file is plain text.
"""

import json
from collections.abc import Mapping
from datetime import UTC, datetime
from pathlib import Path
from typing import Literal, TypeAlias

from baroco_mcp import JSON, SCHEMA

HOME_VARIABLE = "BAROCO_HOME"
"""The environment variable that names the workspace directory."""

DIRECTORY = ".baroco"
"""The name of the workspace directory when `BAROCO_HOME` is not set."""

Outcome: TypeAlias = Literal["result", "rejected", "failed"]
"""How a tool call ended: with a result, with a rejected input, or with a fault of the tool."""


def workspace_root(environ: Mapping[str, str], start: Path) -> Path:
    """Return the workspace directory.

    The directory is `BAROCO_HOME`, or `.baroco` under `start`, the directory
    where the server starts. A relative `BAROCO_HOME` is relative to `start`.
    """
    home = environ.get(HOME_VARIABLE)
    return start / home if home else start / DIRECTORY


def call_record(  # noqa: PLR0913 - one argument for each field of the record
    *,
    tool: str,
    at: datetime,
    seconds: float,
    outcome: Outcome,
    code: str | None = None,
    message: str | None = None,
) -> dict[str, JSON]:
    """Return the record of one tool call for the call log.

    `at` is the time at which the call ended; it must have a time zone.
    `seconds` is the duration. A rejected call has a `code` and a `message`;
    a failed call has a `message`.
    """
    stamp = at.astimezone(UTC).isoformat(timespec="milliseconds").replace("+00:00", "Z")
    record: dict[str, JSON] = {
        "schema": SCHEMA,
        "at": stamp,
        "tool": tool,
        "seconds": round(seconds, 3),
        "outcome": outcome,
    }
    if code is not None:
        record["code"] = code
    if message is not None:
        record["message"] = message
    return record


def log_call(root: Path, record: Mapping[str, JSON]) -> None:
    """Append one record to `log/calls.jsonl` in the workspace `root`."""
    path = root / "log" / "calls.jsonl"
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as log:
        log.write(json.dumps(record, ensure_ascii=False) + "\n")
