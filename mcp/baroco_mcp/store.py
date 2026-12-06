"""The workspace on disk.

The workspace holds the documents, their layers, the local lexicon, the registered source
texts and the call log, all as plain-text files.

    docs/<doc-id>/meta.json
    docs/<doc-id>/v001/source.md
    docs/<doc-id>/v001/blocks.json
    docs/<doc-id>/v001/p01.words.json
    docs/<doc-id>/v001/syntax/<reader>/p01.conllu
    docs/<doc-id>/v001/readings/<reader>/reading.json
    docs/<doc-id>/v001/intent.json
    docs/<doc-id>/v001/findings.jsonl
    docs/<doc-id>/v002/...
    docs/<doc-id>/proofs/<proof-id>.json
    docs/<doc-id>/proofs/<proof-id>.lean
    lexicon/local.json
    sources/<key>.txt
    log/calls.jsonl

The executable produces every record, with its SHA-256 stamp, and the text of every
annotation. This module only writes, reads and compares them.

A document has a single line of versions: `v001`, `v002`, and so on. A version is written
once, in one step, and no later call changes its source, its blocks or its word records. A
reader adds a syntax annotation of a paragraph, or replaces the one the same reader gave
earlier. A reader has one reading per version, and a later record of it replaces the
earlier one. A version has one intent sheet, and a later sheet replaces the earlier one.
The findings log only grows.

A registered source text is the text of a source that a document cites. Its file is named
after the source's citation key. All documents in the workspace share the source texts,
and a later text for a source replaces the earlier one.

A document keeps the runs of Lean on the proof files of its steps. A proof file's id is the
SHA-256 of its text, so a run stays valid for every version of the document in which a step
has the same forms.
"""

import json
import re
import shutil
from collections.abc import Mapping, Sequence
from datetime import UTC, datetime
from pathlib import Path
from typing import Literal, TypeAlias, cast

from baroco_mcp import JSON, SCHEMA, prover

HOME_VARIABLE = "BAROCO_HOME"
"""Environment variable that names the workspace directory."""

DIRECTORY = ".baroco"
"""Name of the workspace directory when `BAROCO_HOME` is not set."""

Outcome: TypeAlias = Literal["result", "error"]
"""How a tool call ended."""


def workspace_root(environ: Mapping[str, str], start: Path) -> Path:
    """Return the workspace directory.

    This is `BAROCO_HOME` if it is set and not empty, and otherwise `.baroco` under `start`,
    the directory where the server starts. A relative `BAROCO_HOME` is resolved against
    `start`.
    """
    home = environ.get(HOME_VARIABLE)
    return start / home if home else start / DIRECTORY


def call_record(
    *, tool: str, at: datetime, seconds: float, outcome: Outcome, message: str | None = None
) -> dict[str, JSON]:
    """Return the call-log record of one tool call.

    `at` is the time the call ended and must carry a time zone. `seconds` is the duration
    of the call. An error also carries a `message`: the text of the error.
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
"""Pattern of a handle: a document id, `@` and a version."""

RECORD_NAME = re.compile(r"[a-z0-9]+(?:\.[a-z0-9]+)*")
"""Pattern of a record name: the name of the record's file without `.json`."""

VERSION_NAME = re.compile(r"v[0-9]{3,}")
"""Pattern of the name of a version directory."""

READER_NAME = re.compile(r"[a-z][a-z0-9-]*")
"""Pattern of a reader name."""

SOURCE_KEY = re.compile(r"[A-Za-z0-9][A-Za-z0-9_:.-]*")
"""Pattern of a source's citation key, which also names the file of its registered text."""

PARA_ID = re.compile(r"p[0-9]{2,}")
"""Pattern of a paragraph id."""

PROFILE_NAME = re.compile(r"[a-z][a-z0-9-]*")
"""Pattern of a profile name, which is safe to use as a file name."""


class StoreError(Exception):
    """The workspace cannot supply what a call needs. The message says how to correct the call."""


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
        StoreError: `handle` is not a valid handle, or the workspace has no such version.

    """
    doc, version = _handle_parts(handle)
    document = root / "docs" / doc
    if not document.is_dir():
        message = f'There is no document "{doc}". Call doc_open first.'
        raise StoreError(message)
    directory = document / version
    if not directory.is_dir():
        versions = ", ".join(_versions(document))
        message = f'The document "{doc}" has no version "{version}". Its versions are: {versions}.'
        raise StoreError(message)
    return directory


def _versions(document: Path) -> list[str]:
    """Return the version names of a document, in numeric order."""
    names = [path.name for path in document.iterdir() if VERSION_NAME.fullmatch(path.name)]
    return sorted(names, key=lambda name: int(name[1:]))


def require_last_version(root: Path, handle: str) -> None:
    """Check that `handle` names the latest version of its document.

    Raises:
        StoreError: `handle` is not a valid handle, the workspace has no such version, or the
            document has a later version.

    """
    directory = version_dir(root, handle)
    last = _versions(directory.parent)[-1]
    if last != directory.name:
        doc, _ = _handle_parts(handle)
        message = (
            f'"{handle}" is not the last version of the document. '
            f'The last version is "{doc}@{last}".'
        )
        raise StoreError(message)


def _write(path: Path, data: bytes) -> None:
    """Write a file in one step, through a temporary file, so a reader never sees part of it."""
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_bytes(data)
    temporary.replace(path)


def _write_record(path: Path, record: JSON) -> None:
    """Write a record as indented JSON, keeping non-ASCII characters as they are."""
    _write(path, (json.dumps(record, indent=2, ensure_ascii=False) + "\n").encode())


def _log_lines(records: Sequence[JSON]) -> str:
    """Return the findings-log lines for some records: one line of JSON per record."""
    return "".join(json.dumps(record, ensure_ascii=False) + "\n" for record in records)


def _records(response: Mapping[str, JSON]) -> Mapping[str, JSON]:
    """Return the layer records of a response that creates a version.

    Raises:
        StoreError: A record's name is not a valid record name.

    """
    # The response schema fixes the shape of `records`.
    records = cast("Mapping[str, JSON]", response["records"])
    unsafe = [name for name in records if RECORD_NAME.fullmatch(name) is None]
    if unsafe:
        message = f'The executable gave "{unsafe[0]}", which is not the name of a record.'
        raise StoreError(message)
    return records


def _annotation_path(directory: Path, annotation: Mapping[str, JSON]) -> Path:
    """Return the file path of an annotation inside a version directory.

    Raises:
        StoreError: The reader name or the paragraph id is not safe as a file name.

    """
    reader, para = str(annotation["reader"]), str(annotation["para"])
    if READER_NAME.fullmatch(reader) is None or PARA_ID.fullmatch(para) is None:
        message = (
            f'The executable gave the reader "{reader}" and the paragraph "{para}", which are '
            "not the names of an annotation."
        )
        raise StoreError(message)
    return directory / "syntax" / reader / f"{para}.conllu"


def _reader_of(record: Mapping[str, JSON]) -> object:
    """Return the reader name in a reading record, or `None` if the record has none."""
    reader = record.get("reader")
    return reader.get("id") if isinstance(reader, Mapping) else None


def _save_version(  # noqa: PLR0913 - one argument for each kind of file in a version
    directory: Path,
    text: str,
    records: Mapping[str, JSON],
    log: Sequence[JSON],
    *,
    annotations: Sequence[Mapping[str, JSON]] = (),
    readings: Sequence[Mapping[str, JSON]] = (),
    intent: JSON = None,
) -> None:
    """Write the directory of a new version in one step.

    The files go to a temporary directory, which is then renamed to the version's name. So a
    reader never sees part of a version, and a call that did not finish leaves no version
    behind.

    Raises:
        StoreError: An annotation or a reading has a name that is not safe as a file name.

    """
    temporary = directory.with_name(directory.name + ".tmp")
    paths = [_annotation_path(temporary, annotation) for annotation in annotations]
    reading_paths = [_reading_path(temporary, _reader_of(record)) for record in readings]
    if temporary.exists():
        shutil.rmtree(temporary)
    temporary.mkdir(parents=True)
    (temporary / "source.md").write_bytes(text.encode())
    for name, record in records.items():
        _write_record(temporary / f"{name}.json", record)
    if log:
        (temporary / "findings.jsonl").write_text(_log_lines(log), encoding="utf-8")
    for path, annotation in zip(paths, annotations, strict=True):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(str(annotation["conllu"]).encode())
    for path, record in zip(reading_paths, readings, strict=True):
        _write_record(path, record)
    if intent is not None:
        _write_record(temporary / "intent.json", intent)
    temporary.rename(directory)


def save_document(root: Path, response: Mapping[str, JSON], text: str) -> None:
    """Write the first version of a document.

    `response` is a `doc_open` response and `text` is the text of its request. The response
    field `records` holds the layer records, each of which becomes one file; the field
    `append` holds the first records of the findings log. Saving the same document again
    changes nothing.

    Raises:
        StoreError: Another text already has the document id of the response, or a record's
            name is not a valid record name.

    """
    doc, version = _handle_parts(str(response["doc"]))
    document = root / "docs" / doc
    records = _records(response)
    existing = document / version / "blocks.json"
    if existing.is_file():
        if json.loads(existing.read_bytes()) != records["blocks"]:
            message = (
                f'A document with the id "{doc}" exists with another text. Give another title.'
            )
            raise StoreError(message)
        return
    meta: dict[str, JSON] = {"schema": SCHEMA, "doc": doc}
    if "title" in response:
        meta["title"] = response["title"]
    _write_record(document / "meta.json", meta)
    _save_version(document / version, text, records, cast("Sequence[JSON]", response["append"]))


def save_revision(root: Path, before: str, response: Mapping[str, JSON], text: str) -> None:
    """Write the next version of a document.

    `before` is the handle of the revised version, `response` is the `doc_revise` response,
    and `text` is the text of the new version. The new version's findings log is the log of
    `before` followed by the records in the response field `append`. The response fields
    `annotations`, `readings` and `intent` hold the new version's syntax annotations, its
    reading records and its intent sheet record, if it has one.

    Raises:
        StoreError: The response handle is not a version of the document of `before`, the
            version already exists, or a record, an annotation or a reading has a name that
            is not safe as a file name.

    """
    handle = str(response["doc"])
    doc, version = _handle_parts(handle)
    if doc != _handle_parts(before)[0]:
        message = (
            f'The executable gave "{handle}", which is not a version of the document "{before}".'
        )
        raise StoreError(message)
    directory = version_dir(root, before).with_name(version)
    if directory.exists():
        message = f'The version "{handle}" exists already.'
        raise StoreError(message)
    log = [*load_log(root, before), *cast("Sequence[JSON]", response["append"])]
    annotations = cast("Sequence[Mapping[str, JSON]]", response["annotations"])
    readings = cast("Sequence[Mapping[str, JSON]]", response["readings"])
    _save_version(
        directory,
        text,
        _records(response),
        log,
        annotations=annotations,
        readings=readings,
        intent=response.get("intent"),
    )


def save_annotation(root: Path, handle: str, annotation: Mapping[str, JSON]) -> None:
    """Write a reader's syntax annotation of a paragraph.

    `annotation` is the `annotation` field of a `syntax_put` response: the reader name, the
    paragraph id and the text. The text becomes the version's file
    `syntax/<reader>/<para>.conllu`, replacing any earlier annotation of the same paragraph
    by the same reader. Writing the same annotation again changes nothing.

    Raises:
        StoreError: `handle` is not a valid handle, the workspace has no such version, or the
            reader name or the paragraph id is not safe as a file name.

    """
    path = _annotation_path(version_dir(root, handle), annotation)
    _write(path, str(annotation["conllu"]).encode())


def load_annotations(root: Path, handle: str) -> dict[str, JSON]:
    """Return the syntax annotations of a version, for the `syntax` field of a request.

    The result maps every reader to the annotation text of each paragraph. A file under
    `syntax` whose name is not a valid annotation name is ignored. Bytes that are not UTF-8
    become replacement characters: such a text cannot be a correct annotation, so it is
    stale.

    Raises:
        StoreError: `handle` is not a valid handle, or the workspace has no such version.

    """
    found: dict[str, dict[str, JSON]] = {}
    for path in sorted((version_dir(root, handle) / "syntax").glob("*/*.conllu")):
        reader, para = path.parent.name, path.stem
        if READER_NAME.fullmatch(reader) and PARA_ID.fullmatch(para):
            found.setdefault(reader, {})[para] = path.read_bytes().decode(errors="replace")
    return dict(found)


def is_reader_name(value: object) -> bool:
    """Return whether a value is a valid reader name, which is safe as a directory name."""
    return isinstance(value, str) and READER_NAME.fullmatch(value) is not None


def _reading_path(directory: Path, reader: object) -> Path:
    """Return the file path of a reader's reading inside a version directory.

    Raises:
        StoreError: The reader name is not safe as a directory name.

    """
    if not is_reader_name(reader):
        message = f'"{reader}" is not the name of a reader, so it names no reading.'
        raise StoreError(message)
    return directory / "readings" / str(reader) / "reading.json"


def save_reading(root: Path, handle: str, record: Mapping[str, JSON]) -> None:
    """Write a reader's reading record of a version.

    `record` is the `reading` field of a `reading_put` response. It becomes the version's
    file `readings/<reader>/reading.json`, replacing the same reader's earlier reading.
    Writing the same record again changes nothing.

    Raises:
        StoreError: `handle` is not a valid handle, the workspace has no such version, or the
            record does not name a reader whose name is safe as a directory name.

    """
    _write_record(_reading_path(version_dir(root, handle), _reader_of(record)), record)


def load_reading(root: Path, handle: str, reader: str) -> dict[str, JSON] | None:
    """Return a reader's reading record of a version, or `None` if there is none.

    Raises:
        StoreError: `handle` is not a valid handle, the workspace has no such version, the
            reader name is not safe as a directory name, or the file is not a JSON object.

    """
    path = _reading_path(version_dir(root, handle), reader)
    return _load_object(path) if path.is_file() else None


def load_readings(root: Path, handle: str) -> dict[str, JSON]:
    """Return the reading records of a version, keyed by reader name.

    The result is for the `readings` field of a request, sorted by name. A directory under
    `readings` whose name is not a valid reader name, or that holds no record, is ignored.

    Raises:
        StoreError: `handle` is not a valid handle, the workspace has no such version, or a
            reading file is not a JSON object.

    """
    found: dict[str, JSON] = {}
    for path in sorted((version_dir(root, handle) / "readings").glob("*/reading.json")):
        if is_reader_name(path.parent.name):
            found[path.parent.name] = load_reading(root, handle, path.parent.name)
    return found


def _load_object(path: Path) -> dict[str, JSON]:
    """Return the JSON object in a layer file.

    Raises:
        StoreError: The file is not a JSON object.

    """
    try:
        record = json.loads(path.read_bytes())
    except ValueError:
        record = None
    if not isinstance(record, dict):
        message = f"The file {path} is not a JSON object. Remove it, and send the layer again."
        raise StoreError(message)
    return cast("dict[str, JSON]", record)


def save_intent(root: Path, handle: str, record: Mapping[str, JSON]) -> None:
    """Write the intent sheet record of a version.

    `record` is the `intent` field of an `intent_put` response. It becomes the version's
    file `intent.json`, replacing the earlier sheet. Writing the same record again changes
    nothing.

    Raises:
        StoreError: `handle` is not a valid handle, or the workspace has no such version.

    """
    _write_record(version_dir(root, handle) / "intent.json", record)


def load_intent(root: Path, handle: str) -> dict[str, JSON] | None:
    """Return the intent sheet record of a version, or `None` if there is none.

    Raises:
        StoreError: `handle` is not a valid handle, the workspace has no such version, or the
            file is not a JSON object.

    """
    path = version_dir(root, handle) / "intent.json"
    return _load_object(path) if path.is_file() else None


def load_readers(root: Path, handle: str) -> dict[str, JSON]:
    """Return the reader record of every reader with a reading of a version, keyed by name.

    The result is for the `readers` field of a request that must not contain readings: it
    holds the `reader` field of each reading record and nothing else from the reading. A
    record without that field maps to `None`.

    Raises:
        StoreError: `handle` is not a valid handle, the workspace has no such version, or a
            reading file is not a JSON object.

    """
    readings = cast("dict[str, dict[str, JSON]]", load_readings(root, handle))
    return {name: record.get("reader") for name, record in readings.items()}


def load_source(root: Path, handle: str) -> str:
    """Return the source text of a version.

    Raises:
        StoreError: `handle` is not a valid handle, or the workspace has no such version.

    """
    return (version_dir(root, handle) / "source.md").read_bytes().decode()


def load_record(root: Path, handle: str, name: str) -> dict[str, JSON]:
    """Return the record of a version whose file is `name` plus `.json`.

    Raises:
        StoreError: `handle` is not a valid handle, or the workspace has no such version or
            record.

    """
    path = version_dir(root, handle) / f"{name}.json"
    if RECORD_NAME.fullmatch(name) is None or not path.is_file():
        message = f'The version "{handle}" has no record "{name}".'
        raise StoreError(message)
    return cast("dict[str, JSON]", json.loads(path.read_bytes()))


def load_version(root: Path, handle: str) -> dict[str, JSON]:
    """Return the request fields that hold a version of a document.

    These are `source`, the source text, and `blocks`, the L0 record. Every subcommand that
    works on a version reads both fields.

    Raises:
        StoreError: `handle` is not a valid handle, or the workspace has no such version.

    """
    return {"source": load_source(root, handle), "blocks": load_record(root, handle, "blocks")}


def load_layers(root: Path, handle: str) -> dict[str, JSON]:
    """Return the paragraph layer records of a version, keyed by record name.

    These are the word records; the blocks record is not among them.

    Raises:
        StoreError: `handle` is not a valid handle, or the workspace has no such version.

    """
    paths = sorted(version_dir(root, handle).glob("p*.words.json"))
    return {path.name.removesuffix(".json"): json.loads(path.read_bytes()) for path in paths}


def load_lexicon(lexicon_dir: Path, root: Path) -> dict[str, JSON]:
    """Return the `lexicon` field of a request: the four lexicon documents.

    `base`, `triggers` and `house` are `base.json`, `triggers.json` and `house.json` in
    `lexicon_dir`; `local` is `lexicon/local.json` in the workspace `root`. A missing
    document other than `base` is `None`. The content of the documents is not checked.

    Raises:
        StoreError: The base lexicon does not exist.

    """
    paths = {
        "base": lexicon_dir / "base.json",
        "triggers": lexicon_dir / "triggers.json",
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


def load_profile(profiles_dir: Path, name: str) -> dict[str, JSON]:
    """Return a profile document: the file `<name>.json` in `profiles_dir`.

    The result is for the `profile` field of a request. The content of the document is not
    checked beyond being a JSON object.

    Raises:
        StoreError: No profile in the directory has this name, or the file is not a JSON
            object.

    """
    path = profiles_dir / f"{name}.json"
    if PROFILE_NAME.fullmatch(name) is None or not path.is_file():
        names = sorted(
            found.stem
            for found in profiles_dir.glob("*.json")
            if PROFILE_NAME.fullmatch(found.stem)
        )
        listed = f"The profiles are: {', '.join(names)}." if names else "There is no profile."
        message = f'There is no profile "{name}". {listed}'
        raise StoreError(message)
    try:
        document = json.loads(path.read_bytes())
    except ValueError:
        document = None
    if not isinstance(document, dict):
        message = f"The file {path} of the profile is not a JSON object. Correct the file."
        raise StoreError(message)
    return cast("dict[str, JSON]", document)


def load_profiles(profiles_dir: Path) -> list[JSON]:
    """Return every profile document in `profiles_dir`, sorted by name.

    The result is for the `profiles` field of a request. A file whose name is not a valid
    profile name is ignored.

    Raises:
        StoreError: A profile file is not a JSON object.

    """
    names = sorted(
        found.stem for found in profiles_dir.glob("*.json") if PROFILE_NAME.fullmatch(found.stem)
    )
    return [load_profile(profiles_dir, name) for name in names]


def save_local_lexicon(root: Path, document: JSON) -> None:
    """Write the local lexicon of the workspace `root` to `lexicon/local.json`."""
    _write_record(root / "lexicon" / "local.json", document)


def save_source(root: Path, key: str, text: str) -> None:
    """Write the registered text of a source to the workspace file `sources/<key>.txt`.

    Raises:
        StoreError: The key is not safe as a file name.

    """
    if SOURCE_KEY.fullmatch(key) is None:
        message = f'"{key}" is not the citation key of a source, so it names no source text.'
        raise StoreError(message)
    _write(root / "sources" / f"{key}.txt", text.encode())


def load_sources(root: Path) -> dict[str, JSON]:
    """Return the registered source texts of the workspace, keyed by citation key.

    A `.txt` file whose name is not a valid citation key is ignored. The texts are sorted by
    key.
    """
    texts: dict[str, JSON] = {}
    for path in sorted((root / "sources").glob("*.txt")):
        key = path.name.removesuffix(".txt")
        if SOURCE_KEY.fullmatch(key) is not None:
            texts[key] = path.read_bytes().decode()
    return texts


def load_common_words(lexicon_dir: Path) -> list[JSON]:
    """Return the list of common words: the lines of `common-words.txt` in `lexicon_dir`.

    Raises:
        StoreError: The file does not exist.

    """
    path = lexicon_dir / "common-words.txt"
    if not path.is_file():
        message = f'The list of common words "{path}" does not exist.'
        raise StoreError(message)
    return list(path.read_bytes().decode().splitlines())


def load_log(root: Path, handle: str) -> list[JSON]:
    """Return the findings-log records of a version, in file order.

    A version without a findings log has no records.

    Raises:
        StoreError: `handle` is not a valid handle, or the workspace has no such version.

    """
    path = version_dir(root, handle) / "findings.jsonl"
    if not path.is_file():
        return []
    return [json.loads(line) for line in path.read_bytes().decode().splitlines()]


def append_log(root: Path, handle: str, records: Sequence[JSON]) -> None:
    """Append records to the findings log of a version. The log only grows.

    Raises:
        StoreError: `handle` is not a valid handle, or the workspace has no such version.

    """
    if records:
        with (version_dir(root, handle) / "findings.jsonl").open("a", encoding="utf-8") as log:
            log.write(_log_lines(records))


PROOF_ID = re.compile(r"[0-9a-f]{64}")
"""Pattern of a proof file id: a SHA-256 in lower-case hexadecimal."""


def proof_record(proof: str, run: prover.Run, *, budget: float, version: str) -> dict[str, JSON]:
    """Return the workspace record of a run of Lean on a proof file.

    `proof` is the id of the file, `budget` is the number of seconds the run had, and
    `version` is the version of the server that made the run.
    """
    return {
        "schema": SCHEMA,
        "id": proof,
        "version": version,
        "budget": budget,
        "seconds": round(run.seconds, 3),
        **run.record(),
        "output": run.output,
    }


def save_proof(root: Path, handle: str, record: Mapping[str, JSON], source: str) -> None:
    """Write a proof file of a document and the record of a run of Lean on it.

    The record becomes the file `proofs/<id>.json` of the document of `handle`, and the text
    of the proof file, `source`, becomes `proofs/<id>.lean`. A later run of the same file
    replaces the record.

    Raises:
        StoreError: `handle` is not a valid handle, the workspace has no such version, or the
            record id is not a SHA-256.

    """
    directory = version_dir(root, handle).parent / "proofs"
    proof = record.get("id")
    if not isinstance(proof, str) or PROOF_ID.fullmatch(proof) is None:
        message = f'"{proof}" is not the id of a proof file: a SHA-256 of 64 hexadecimal digits.'
        raise StoreError(message)
    _write(directory / f"{proof}.lean", source.encode())
    _write_record(directory / f"{proof}.json", record)


def load_proofs(root: Path, handle: str, *, version: str, budget: float) -> dict[str, JSON]:
    """Return the runs of a document's proof files, keyed by file id.

    The result is for the `proofs` field of a request: each run has the fields
    `elaborated`, `axioms` and `stopped`. Two kinds of run are left out, so that the server
    runs their proof files again: a run made by a server version other than `version`, and
    a run that hit its time limit with a budget smaller than `budget`. A file that is not a
    run record is ignored.

    Raises:
        StoreError: `handle` is not a valid handle, or the workspace has no such version.

    """
    found: dict[str, JSON] = {}
    for path in sorted((version_dir(root, handle).parent / "proofs").glob("*.json")):
        try:
            content = json.loads(path.read_bytes())
        except ValueError:
            continue
        if PROOF_ID.fullmatch(path.stem) is None or not isinstance(content, dict):
            continue
        record = cast("dict[str, JSON]", content)
        run: dict[str, JSON] = {
            name: record.get(name) for name in ("elaborated", "axioms", "stopped")
        }
        had = record.get("budget")
        late = bool(run["stopped"]) and isinstance(had, (int, float)) and had < budget
        if record.get("version") == version and None not in run.values() and not late:
            found[path.stem] = run
    return found


CERTIFICATE = "Cert.lean"
"""Name of a version's certificate file, in the version's `cert/` directory."""

JOB_RECORD = "job.json"
"""Name of the file that holds the record of the job that runs Lean on the certificate file."""

JOB_RUN = "run.json"
"""Name of the file that holds the outcome of Lean's run on the certificate file."""

JOB_CERTIFICATE = "certificate.json"
"""Name of the file that holds the document's certificate."""

JOB = re.compile(rf"(?P<handle>{HANDLE.pattern})#[0-9a-f]{{8}}")
"""Pattern of a job handle: a version handle, `#` and the first 8 hex digits of the SHA-256
of the certificate file."""


def save_certificate(  # noqa: PLR0913 - the files of a certificate
    root: Path,
    handle: str,
    source: str,
    lexicon: Mapping[str, JSON],
    profiles: Sequence[JSON] = (),
    *,
    record: JSON = None,
) -> Path:
    """Write a version's certificate file and return its path.

    The text `source` becomes the file `cert/Cert.lean` of the version of `handle`. The
    certificate file reads the version's files, the lexicon documents and the profile
    documents, so the directory also keeps a copy of the lexicon and the profiles that the
    certificate is for: every document of `lexicon` that is not `None` becomes
    `cert/lexicon/<name>.json`, and every document of `profiles` becomes
    `cert/profiles/<name>.json`, named after the profile. `record` is the record of the job
    that runs Lean on the file, and becomes `cert/job.json`. Any earlier certificate of the
    version is removed with all its files, including the outcome of its job's run and the
    document's certificate.

    Raises:
        StoreError: `handle` is not a valid handle, the workspace has no such version, or a
            profile name is not safe as a file name.

    """
    directory = version_dir(root, handle) / "cert"
    names = [profile.get("name") if isinstance(profile, Mapping) else None for profile in profiles]
    unsafe = [
        name for name in names if not isinstance(name, str) or not PROFILE_NAME.fullmatch(name)
    ]
    if unsafe:
        message = f'The executable gave a profile with the name "{unsafe[0]}", which is no name.'
        raise StoreError(message)
    if directory.exists():
        shutil.rmtree(directory)
    for name, document in lexicon.items():
        if document is not None:
            _write_record(directory / "lexicon" / f"{name}.json", document)
    for stem, profile in zip(names, profiles, strict=True):
        _write_record(directory / "profiles" / f"{stem}.json", profile)
    if record is not None:
        _write_record(directory / JOB_RECORD, record)
    path = directory / CERTIFICATE
    _write(path, source.encode())
    return path


def _optional_object(path: Path) -> dict[str, JSON] | None:
    """Return the JSON object in a file, or `None` if the file does not exist."""
    return _load_object(path) if path.is_file() else None


def load_job(
    root: Path, job: str
) -> tuple[str | None, dict[str, JSON] | None, dict[str, JSON] | None]:
    """Return what the workspace holds for a job handle.

    The result is the handle of the job's version, the record of the version's latest job
    (`cert/job.json`), and the outcome of Lean's run for that record (`cert/run.json`). A
    text that is not a job handle yields none of them, and a version without a certificate
    file has no record. The executable reports what is wrong with such a call.

    Raises:
        StoreError: The workspace has no such version.

    """
    found = JOB.fullmatch(job)
    if found is None:
        return None, None, None
    directory = version_dir(root, found["handle"]) / "cert"
    return (
        found["handle"],
        _optional_object(directory / JOB_RECORD),
        _optional_object(directory / JOB_RUN),
    )


def save_run(root: Path, handle: str, run: JSON) -> None:
    """Write the outcome of Lean's run on a version's certificate file.

    Raises:
        StoreError: `handle` is not a valid handle, or the workspace has no such version.

    """
    _write_record(version_dir(root, handle) / "cert" / JOB_RUN, run)


def save_certificate_record(root: Path, handle: str, certificate: JSON) -> None:
    """Write a version's certificate to `cert/certificate.json`.

    Raises:
        StoreError: `handle` is not a valid handle, or the workspace has no such version.

    """
    _write_record(version_dir(root, handle) / "cert" / JOB_CERTIFICATE, certificate)
