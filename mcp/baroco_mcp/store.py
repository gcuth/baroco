"""The workspace on disk.

The workspace holds the documents, their layers, the local lexicon and the
call log. Each file is plain text.

    docs/<doc-id>/meta.json
    docs/<doc-id>/v001/source.md
    docs/<doc-id>/v001/blocks.json
    docs/<doc-id>/v001/p01.words.json
    docs/<doc-id>/v001/findings.jsonl
    log/calls.jsonl

The executable makes each record, with its SHA-256 stamp. This module only
writes records, reads them and compares them.
"""

import json
import re
from collections.abc import Mapping, Sequence
from datetime import UTC, datetime
from pathlib import Path
from typing import Literal, TypeAlias, cast

from baroco_mcp import JSON, SCHEMA

HOME_VARIABLE = "BAROCO_HOME"
"""The environment variable that names the workspace directory."""

DIRECTORY = ".baroco"
"""The name of the workspace directory when `BAROCO_HOME` is not set."""

Outcome: TypeAlias = Literal["result", "error"]
"""How a tool call ended."""


def workspace_root(environ: Mapping[str, str], start: Path) -> Path:
    """Return the workspace directory.

    The directory is `BAROCO_HOME`, or `.baroco` under `start`, the directory
    where the server starts. A relative `BAROCO_HOME` is relative to `start`.
    """
    home = environ.get(HOME_VARIABLE)
    return start / home if home else start / DIRECTORY


def call_record(
    *, tool: str, at: datetime, seconds: float, outcome: Outcome, message: str | None = None
) -> dict[str, JSON]:
    """Return the record of one tool call for the call log.

    `at` is the time at which the call ended; it must have a time zone.
    `seconds` is the duration. An error has a `message`: the text of the error.
    """
    stamp = at.astimezone(UTC).isoformat(timespec="milliseconds").replace("+00:00", "Z")
    record: dict[str, JSON] = {
        "schema": SCHEMA,
        "at": stamp,
        "tool": tool,
        "seconds": round(seconds, 3),
        "outcome": outcome,
    }
    if message is not None:
        record["message"] = message
    return record


def log_call(root: Path, record: Mapping[str, JSON]) -> None:
    """Append one record to `log/calls.jsonl` in the workspace `root`."""
    path = root / "log" / "calls.jsonl"
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as log:
        log.write(json.dumps(record, ensure_ascii=False) + "\n")


HANDLE = re.compile(r"(?P<doc>[a-z0-9]+(?:-[a-z0-9]+)*-[0-9a-f]{4})@(?P<version>v[0-9]{3,})")
"""The form of a handle: a document id, `@` and a version."""

RECORD_NAME = re.compile(r"[a-z0-9]+(?:\.[a-z0-9]+)*")
"""The form of the name of a record: the name of its file without `.json`."""


class StoreError(Exception):
    """The workspace cannot give what a call needs. The message says how to correct the call."""


def _handle_parts(handle: str) -> tuple[str, str]:
    """Return the document id and the version of a handle."""
    match = HANDLE.fullmatch(handle)
    if match is None:
        message = f'"{handle}" is not a handle. Use a handle that doc_open returned.'
        raise StoreError(message)
    return match["doc"], match["version"]


def version_dir(root: Path, handle: str) -> Path:
    """Return the directory of the version that `handle` names.

    Raises:
        StoreError: The text is not a handle, or the workspace has no such version.

    """
    doc, version = _handle_parts(handle)
    document = root / "docs" / doc
    if not document.is_dir():
        message = f'There is no document "{doc}". Call doc_open first.'
        raise StoreError(message)
    directory = document / version
    if not directory.is_dir():
        versions = ", ".join(sorted(path.name for path in document.iterdir() if path.is_dir()))
        message = f'The document "{doc}" has no version "{version}". Its versions are: {versions}.'
        raise StoreError(message)
    return directory


def _write(path: Path, data: bytes) -> None:
    """Write a file in one step, so that a reader never sees a part of it."""
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_bytes(data)
    temporary.replace(path)


def _write_record(path: Path, record: JSON) -> None:
    """Write a record as indented JSON, with each character as it is."""
    _write(path, (json.dumps(record, indent=2, ensure_ascii=False) + "\n").encode())


def save_document(root: Path, response: Mapping[str, JSON], text: str) -> None:
    """Write the first version of a document.

    `response` is a response of `doc_open` and `text` is the text of its
    request. The field `records` of the response holds the layer records; each
    becomes one file. The field `append` holds the first records of the
    findings log. To save the same document again changes nothing.

    Raises:
        StoreError: Another text has the document id of the response, or a
            record has a name that is not the name of a record.

    """
    doc, version = _handle_parts(str(response["doc"]))
    document = root / "docs" / doc
    # The schema `doc_open.response` gives the form of the response.
    records = cast("Mapping[str, JSON]", response["records"])
    unsafe = [name for name in records if RECORD_NAME.fullmatch(name) is None]
    if unsafe:
        message = f'The executable gave "{unsafe[0]}", which is not the name of a record.'
        raise StoreError(message)
    existing = document / version / "blocks.json"
    is_new = not existing.is_file()
    if not is_new and json.loads(existing.read_bytes()) != records["blocks"]:
        message = f'A document with the id "{doc}" exists with another text. Give another title.'
        raise StoreError(message)
    meta: dict[str, JSON] = {"schema": SCHEMA, "doc": doc}
    if "title" in response:
        meta["title"] = response["title"]
    _write_record(document / "meta.json", meta)
    _write(document / version / "source.md", text.encode())
    for name, record in records.items():
        _write_record(document / version / f"{name}.json", record)
    if is_new:
        append_log(root, str(response["doc"]), cast("Sequence[JSON]", response["append"]))


def load_source(root: Path, handle: str) -> str:
    """Return the source text of a version.

    Raises:
        StoreError: The text is not a handle, or the workspace has no such version.

    """
    return (version_dir(root, handle) / "source.md").read_bytes().decode()


def load_record(root: Path, handle: str, name: str) -> dict[str, JSON]:
    """Return a record of a version. `name` is the name of its file without `.json`.

    Raises:
        StoreError: The text is not a handle, or the workspace has no such version or record.

    """
    path = version_dir(root, handle) / f"{name}.json"
    if RECORD_NAME.fullmatch(name) is None or not path.is_file():
        message = f'The version "{handle}" has no record "{name}".'
        raise StoreError(message)
    return cast("dict[str, JSON]", json.loads(path.read_bytes()))


def load_version(root: Path, handle: str) -> dict[str, JSON]:
    """Return the fields of a request that hold a version of a document.

    The fields are `source`, the source text, and `blocks`, the record of
    layer L0. A subcommand that works on a version reads these two fields.

    Raises:
        StoreError: The text is not a handle, or the workspace has no such version.

    """
    return {"source": load_source(root, handle), "blocks": load_record(root, handle, "blocks")}


def load_lexicon(lexicon_dir: Path, root: Path) -> dict[str, JSON]:
    """Return the field `lexicon` of a request: the three lexicon documents.

    `base` is `base.json` in `lexicon_dir`, `house` is `house.json` in the same
    directory, and `local` is `lexicon/local.json` in the workspace `root`. A
    house document or a local document that does not exist is `None`. This
    function does not read the content of a document.

    Raises:
        StoreError: The base lexicon does not exist.

    """
    paths = {
        "base": lexicon_dir / "base.json",
        "house": lexicon_dir / "house.json",
        "local": root / "lexicon" / "local.json",
    }
    if not paths["base"].is_file():
        message = f'The base lexicon "{paths["base"]}" does not exist.'
        raise StoreError(message)
    return {
        name: json.loads(path.read_bytes()) if path.is_file() else None
        for name, path in paths.items()
    }


def load_log(root: Path, handle: str) -> list[JSON]:
    """Return the records of the findings log of a version, in the order of the file.

    A version with no findings log has no record.

    Raises:
        StoreError: The text is not a handle, or the workspace has no such version.

    """
    path = version_dir(root, handle) / "findings.jsonl"
    if not path.is_file():
        return []
    return [json.loads(line) for line in path.read_bytes().decode().splitlines()]


def append_log(root: Path, handle: str, records: Sequence[JSON]) -> None:
    """Append records to the findings log of a version. The log only grows.

    Raises:
        StoreError: The text is not a handle, or the workspace has no such version.

    """
    if records:
        lines = "".join(json.dumps(record, ensure_ascii=False) + "\n" for record in records)
        with (version_dir(root, handle) / "findings.jsonl").open("a", encoding="utf-8") as log:
            log.write(lines)
