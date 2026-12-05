"""The workspace on disk.

The workspace holds the documents, their layers, the local lexicon, the
registered source texts and the call log. Each file is plain text.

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

The executable makes each record, with its SHA-256 stamp, and the text of
each annotation. This module only writes them, reads them and compares them.

A document has one line of versions: `v001`, `v002`, and so on. A version is
written once, in one step, and no later call changes its source, its blocks
or the records of its words. A reader adds the syntax annotation of a
paragraph, or replaces the one that the same reader gave before. A reader has
one reading of a version, and a later record of the reading replaces the
earlier one. A version has one intent sheet of the author, and a later sheet
replaces the earlier one. The findings log only grows.

A registered source text is the text of a source that a document cites. Its
file has the citation key of the source as its name. The documents of the
workspace share the source texts, and a later text of a source replaces the
earlier one.

A document has the runs of Lean on the proof files of its steps. The id of a
proof file is the SHA-256 of its text, so a run is good for each version of
the document in which a step has the same forms.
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

VERSION_NAME = re.compile(r"v[0-9]{3,}")
"""The form of the name of the directory of a version."""

READER_NAME = re.compile(r"[a-z][a-z0-9-]*")
"""The form of the name of a reader."""

SOURCE_KEY = re.compile(r"[A-Za-z0-9][A-Za-z0-9_:.-]*")
"""The form of the citation key of a source: the name of the file of its registered text."""

PARA_ID = re.compile(r"p[0-9]{2,}")

PROFILE_NAME = re.compile(r"[a-z][a-z0-9-]*")
"""The name of a profile: safe as the name of a file."""
"""The form of the id of a paragraph."""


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
        versions = ", ".join(_versions(document))
        message = f'The document "{doc}" has no version "{version}". Its versions are: {versions}.'
        raise StoreError(message)
    return directory


def _versions(document: Path) -> list[str]:
    """Return the names of the versions of a document, in the order of their numbers."""
    names = [path.name for path in document.iterdir() if VERSION_NAME.fullmatch(path.name)]
    return sorted(names, key=lambda name: int(name[1:]))


def require_last_version(root: Path, handle: str) -> None:
    """Check that `handle` names the last version of its document.

    Raises:
        StoreError: The text is not a handle, the workspace has no such version, or the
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
    """Write a file in one step, so that a reader never sees a part of it."""
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_bytes(data)
    temporary.replace(path)


def _write_record(path: Path, record: JSON) -> None:
    """Write a record as indented JSON, with each character as it is."""
    _write(path, (json.dumps(record, indent=2, ensure_ascii=False) + "\n").encode())


def _log_lines(records: Sequence[JSON]) -> str:
    """Return the lines of a findings log for some records: one line of JSON for each."""
    return "".join(json.dumps(record, ensure_ascii=False) + "\n" for record in records)


def _records(response: Mapping[str, JSON]) -> Mapping[str, JSON]:
    """Return the layer records of a response that makes a version.

    Raises:
        StoreError: A record has a name that is not the name of a record.

    """
    # The schema of the response gives its form.
    records = cast("Mapping[str, JSON]", response["records"])
    unsafe = [name for name in records if RECORD_NAME.fullmatch(name) is None]
    if unsafe:
        message = f'The executable gave "{unsafe[0]}", which is not the name of a record.'
        raise StoreError(message)
    return records


def _annotation_path(directory: Path, annotation: Mapping[str, JSON]) -> Path:
    """Return the path of the file of an annotation in the directory of a version.

    Raises:
        StoreError: The name of the reader or the id of the paragraph is not
            safe as the name of a file.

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
    """Return the name of the reader in the record of a reading, if the record has one."""
    reader = record.get("reader")
    return reader.get("id") if isinstance(reader, Mapping) else None


def _save_version(  # noqa: PLR0913 - the files of a version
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

    The files go to a directory with another name, which then gets the name of
    the version. So a reader never sees a part of a version, and a call that
    did not end leaves no version.

    Raises:
        StoreError: An annotation or a reading has a name that is not safe as
            the name of a file.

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

    `before` is the handle of the version that was revised, `response` is the
    response of `doc_revise`, and `text` is the text of the new version. The
    findings log of the new version is the log of the version before, and
    then the records in the field `append` of the response. The field
    `annotations` of the response holds the syntax annotations of the new
    version, the field `readings` holds the records of its readings, and the
    field `intent` holds the record of its intent sheet, if it has one.

    Raises:
        StoreError: The handle of the response is not a version of the document
            of `before`, the version exists already, or a record, an
            annotation or a reading has a name that is not safe as the name of
            a file.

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
    """Write the syntax annotation of a paragraph by a reader.

    `annotation` is the field `annotation` of a response of `syntax_put`: the
    name of the reader, the id of the paragraph and the text. The text
    becomes the file `syntax/<reader>/<para>.conllu` of the version. It
    replaces an annotation of the same paragraph by the same reader. To write
    the same annotation again changes nothing.

    Raises:
        StoreError: The text is not a handle, the workspace has no such
            version, or the name of the reader or the id of the paragraph is
            not safe as the name of a file.

    """
    path = _annotation_path(version_dir(root, handle), annotation)
    _write(path, str(annotation["conllu"]).encode())


def load_annotations(root: Path, handle: str) -> dict[str, JSON]:
    """Return the syntax annotations of a version, for the field `syntax` of a request.

    The result has, for each reader, the text of the annotation of each
    paragraph. A file under `syntax` whose name is not the name of an
    annotation is not read. Bytes that are not UTF-8 become replacement
    characters: such a text is not a correct annotation, so it is stale.

    Raises:
        StoreError: The text is not a handle, or the workspace has no such version.

    """
    found: dict[str, dict[str, JSON]] = {}
    for path in sorted((version_dir(root, handle) / "syntax").glob("*/*.conllu")):
        reader, para = path.parent.name, path.stem
        if READER_NAME.fullmatch(reader) and PARA_ID.fullmatch(para):
            found.setdefault(reader, {})[para] = path.read_bytes().decode(errors="replace")
    return dict(found)


def is_reader_name(value: object) -> bool:
    """Say whether a value is the name of a reader: safe as the name of a directory."""
    return isinstance(value, str) and READER_NAME.fullmatch(value) is not None


def _reading_path(directory: Path, reader: object) -> Path:
    """Return the path of the file of the reading of a reader in the directory of a version.

    Raises:
        StoreError: The name of the reader is not safe as the name of a directory.

    """
    if not is_reader_name(reader):
        message = f'"{reader}" is not the name of a reader, so it names no reading.'
        raise StoreError(message)
    return directory / "readings" / str(reader) / "reading.json"


def save_reading(root: Path, handle: str, record: Mapping[str, JSON]) -> None:
    """Write the record of the reading of a version by a reader.

    `record` is the field `reading` of a response of `reading_put`. It becomes
    the file `readings/<reader>/reading.json` of the version, and it replaces
    the earlier reading of the same reader. To write the same record again
    changes nothing.

    Raises:
        StoreError: The text is not a handle, the workspace has no such
            version, or the record does not name a reader whose name is safe
            as the name of a directory.

    """
    _write_record(_reading_path(version_dir(root, handle), _reader_of(record)), record)


def load_reading(root: Path, handle: str, reader: str) -> dict[str, JSON] | None:
    """Return the record of the reading of a version by a reader, or `None` if there is none.

    Raises:
        StoreError: The text is not a handle, the workspace has no such
            version, the name of the reader is not safe as the name of a
            directory, or the file is not a JSON object.

    """
    path = _reading_path(version_dir(root, handle), reader)
    return _load_object(path) if path.is_file() else None


def load_readings(root: Path, handle: str) -> dict[str, JSON]:
    """Return the records of the readings of a version, by the names of their readers.

    The result is for the field `readings` of a request, in the order of the
    names. A directory under `readings` whose name is not the name of a
    reader, or that has no record, is not read.

    Raises:
        StoreError: The text is not a handle, the workspace has no such
            version, or a file of a reading is not a JSON object.

    """
    found: dict[str, JSON] = {}
    for path in sorted((version_dir(root, handle) / "readings").glob("*/reading.json")):
        if is_reader_name(path.parent.name):
            found[path.parent.name] = load_reading(root, handle, path.parent.name)
    return found


def _load_object(path: Path) -> dict[str, JSON]:
    """Return the JSON object in a file of a layer.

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
    """Write the record of the intent sheet of a version.

    `record` is the field `intent` of a response of `intent_put`. It becomes
    the file `intent.json` of the version, and it replaces the earlier sheet.
    To write the same record again changes nothing.

    Raises:
        StoreError: The text is not a handle, or the workspace has no such version.

    """
    _write_record(version_dir(root, handle) / "intent.json", record)


def load_intent(root: Path, handle: str) -> dict[str, JSON] | None:
    """Return the record of the intent sheet of a version, or `None` if there is none.

    Raises:
        StoreError: The text is not a handle, the workspace has no such
            version, or the file is not a JSON object.

    """
    path = version_dir(root, handle) / "intent.json"
    return _load_object(path) if path.is_file() else None


def load_readers(root: Path, handle: str) -> dict[str, JSON]:
    """Return the record of each reader with a reading of a version, by the name of the reader.

    The result is for the field `readers` of a request that must not hold a
    reading: it has the field `reader` of each record, and nothing else of the
    reading. A record with no such field gives `None`.

    Raises:
        StoreError: The text is not a handle, the workspace has no such
            version, or a file of a reading is not a JSON object.

    """
    readings = cast("dict[str, dict[str, JSON]]", load_readings(root, handle))
    return {name: record.get("reader") for name, record in readings.items()}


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


def load_layers(root: Path, handle: str) -> dict[str, JSON]:
    """Return the layer records of the paragraphs of a version, by the name of each record.

    These are the records of the words. The record of the blocks is not one of them.

    Raises:
        StoreError: The text is not a handle, or the workspace has no such version.

    """
    paths = sorted(version_dir(root, handle).glob("p*.words.json"))
    return {path.name.removesuffix(".json"): json.loads(path.read_bytes()) for path in paths}


def load_lexicon(lexicon_dir: Path, root: Path) -> dict[str, JSON]:
    """Return the field `lexicon` of a request: the four lexicon documents.

    `base` is `base.json` in `lexicon_dir`, `triggers` is `triggers.json` and
    `house` is `house.json` in the same directory, and `local` is
    `lexicon/local.json` in the workspace `root`. A document other than the
    base document that does not exist is `None`. This function does not read
    the content of a document.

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
    """Return the document of a profile: the file `<name>.json` in `profiles_dir`.

    The result is for the field `profile` of a request. This function does
    not read the content of the document.

    Raises:
        StoreError: The directory has no profile with this name, or the file
            is not a JSON object.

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
    """Return the document of each profile of `profiles_dir`, in the order of the names.

    The result is for the field `profiles` of a request. A file whose name is
    not the name of a profile is no profile.

    Raises:
        StoreError: A file of a profile is not a JSON object.

    """
    names = sorted(
        found.stem for found in profiles_dir.glob("*.json") if PROFILE_NAME.fullmatch(found.stem)
    )
    return [load_profile(profiles_dir, name) for name in names]


def save_local_lexicon(root: Path, document: JSON) -> None:
    """Write the local lexicon of the workspace `root`: the file `lexicon/local.json`."""
    _write_record(root / "lexicon" / "local.json", document)


def save_source(root: Path, key: str, text: str) -> None:
    """Write the registered text of a source: the file `sources/<key>.txt` of the workspace.

    Raises:
        StoreError: The key is not safe as the name of a file.

    """
    if SOURCE_KEY.fullmatch(key) is None:
        message = f'"{key}" is not the citation key of a source, so it names no source text.'
        raise StoreError(message)
    _write(root / "sources" / f"{key}.txt", text.encode())


def load_sources(root: Path) -> dict[str, JSON]:
    """Return the registered source texts of the workspace: for the key of each source, its text.

    A file whose name is no citation key and `.txt` is no source text. The
    texts are in the order of their keys.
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
        with (version_dir(root, handle) / "findings.jsonl").open("a", encoding="utf-8") as log:
            log.write(_log_lines(records))


PROOF_ID = re.compile(r"[0-9a-f]{64}")
"""The form of the id of a proof file: a SHA-256 in lower-case hexadecimal."""


def proof_record(proof: str, run: prover.Run, *, budget: float, version: str) -> dict[str, JSON]:
    """Return the record of a run of Lean on a proof file, for the workspace.

    `proof` is the id of the file, `budget` is the number of seconds that the
    run had, and `version` is the version of the server that made the run.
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
    """Write the record of a run of Lean on a proof file of a document, and the file.

    The record becomes the file `proofs/<id>.json` of the document of
    `handle`, and the text `source` of the proof file becomes
    `proofs/<id>.lean`. A later run of the same file replaces the record.

    Raises:
        StoreError: The text is not a handle, the workspace has no such
            version, or the id of the record is not a SHA-256.

    """
    directory = version_dir(root, handle).parent / "proofs"
    proof = record.get("id")
    if not isinstance(proof, str) or PROOF_ID.fullmatch(proof) is None:
        message = f'"{proof}" is not the id of a proof file: a SHA-256 of 64 hexadecimal digits.'
        raise StoreError(message)
    _write(directory / f"{proof}.lean", source.encode())
    _write_record(directory / f"{proof}.json", record)


def load_proofs(root: Path, handle: str, *, version: str, budget: float) -> dict[str, JSON]:
    """Return the runs of the proof files of a document, by the ids of the files.

    The result is for the field `proofs` of a request: each run has the
    fields `elaborated`, `axioms` and `stopped`. Two sorts of runs are not in
    it, so that the server runs their proof files again: a run of another
    version of the server than `version`, and a run that used its time with a
    budget smaller than `budget`. A file that is no record of a run is not
    read.

    Raises:
        StoreError: The text is not a handle, or the workspace has no such version.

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
"""The name of the certificate file of a version, in the directory `cert/` of the version."""

JOB_RECORD = "job.json"
"""The name of the file with the record of the job that runs Lean on the certificate file."""

JOB_RUN = "run.json"
"""The name of the file with the end of the run of Lean on the certificate file."""

JOB_CERTIFICATE = "certificate.json"
"""The name of the file with the certificate of the document."""

JOB = re.compile(rf"(?P<handle>{HANDLE.pattern})#[0-9a-f]{{8}}")
"""A job handle: the handle of a version, `#` and the first 8 digits of the SHA-256 of the
certificate file."""


def save_certificate(  # noqa: PLR0913 - the files of a certificate
    root: Path,
    handle: str,
    source: str,
    lexicon: Mapping[str, JSON],
    profiles: Sequence[JSON] = (),
    *,
    record: JSON = None,
) -> Path:
    """Write the certificate file of a version, and return its path.

    The text `source` becomes the file `cert/Cert.lean` of the version of
    `handle`. The file reads the files of the version, the documents of the
    lexicon and the documents of the profiles: each document of `lexicon`
    that is not `None` becomes the file `cert/lexicon/<name>.json`, and each
    document of `profiles` becomes the file `cert/profiles/<name>.json`, with
    the name of the profile. So the directory holds the lexicon and the
    profiles that the certificate is for. `record` is the record of the job
    that runs Lean on the file: it becomes the file `cert/job.json`. A
    certificate that the version had before is removed with each of its
    files: the end of the run of its job, and the certificate of the document.

    Raises:
        StoreError: The text is not a handle, the workspace has no such
            version, or a profile has a name that is not safe as the name of
            a file.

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
    """Return the JSON object of a file, or `None` if the file does not exist."""
    return _load_object(path) if path.is_file() else None


def load_job(
    root: Path, job: str
) -> tuple[str | None, dict[str, JSON] | None, dict[str, JSON] | None]:
    """Return what the workspace has for a job handle.

    The result is the handle of the version of the job, the record of the
    last job of this version (`cert/job.json`), and the end of the run of
    Lean for this record (`cert/run.json`). A text that is no job handle has
    none of them, and a version with no certificate file has no record. The
    executable says what is wrong with such a call.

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
    """Write the end of the run of Lean on the certificate file of a version.

    Raises:
        StoreError: The text is not a handle, or the workspace has no such version.

    """
    _write_record(version_dir(root, handle) / "cert" / JOB_RUN, run)


def save_certificate_record(root: Path, handle: str, certificate: JSON) -> None:
    """Write the certificate of a version: the file `cert/certificate.json`.

    Raises:
        StoreError: The text is not a handle, or the workspace has no such version.

    """
    _write_record(version_dir(root, handle) / "cert" / JOB_CERTIFICATE, certificate)
