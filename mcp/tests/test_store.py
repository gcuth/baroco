"""The workspace on disk: its location and the call log."""

import json
import re
from datetime import UTC, datetime, timedelta, timezone
from pathlib import Path
from typing import cast

import pytest

from baroco_mcp import JSON, prover, store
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


def test_call_record_keeps_the_message_of_an_error() -> None:
    """An error has the text of the error."""
    record = store.call_record(tool="guide", at=NOON, seconds=1, outcome="error", message="No.")
    assert (record["outcome"], record["message"]) == ("error", "No.")


@pytest.mark.parametrize(
    "record",
    [
        store.call_record(tool="guide", at=NOON, seconds=0.5, outcome="result"),
        store.call_record(tool="guide", at=NOON, seconds=60, outcome="error", message="Boom."),
    ],
)
def test_call_record_has_the_format_of_the_schema(record: dict[str, JSON]) -> None:
    """Each record is valid for the schema `call`."""
    assert faults(SCHEMAS, "call", record) == []


def test_log_call_creates_the_log_and_appends(tmp_path: Path) -> None:
    """The first call creates the directories; each call adds one line of JSON."""
    root = tmp_path / "new" / ".baroco"
    first = store.call_record(tool="guide", at=NOON, seconds=0.5, outcome="result")
    second = store.call_record(tool="guide", at=NOON, seconds=2, outcome="error", message="é")
    store.log_call(root, first)
    store.log_call(root, second)
    lines = log_lines(root)
    assert [json.loads(line) for line in lines] == [first, second]
    assert "é" in lines[1]


# ---------------------------------------------------------------- documents

GOLDEN = Path(__file__).resolve().parents[2] / "fixtures" / "golden" / "doc_open"


def opened(case: str) -> tuple[str, dict[str, JSON]]:
    """Return the text and the response of a golden case of `doc_open`."""
    request = json.loads((GOLDEN / f"{case}.in.json").read_text(encoding="utf-8"))
    response = json.loads((GOLDEN / f"{case}.out.json").read_text(encoding="utf-8"))
    return request["text"], response


def records_of(response: dict[str, JSON]) -> dict[str, JSON]:
    """Return the layer records of a response."""
    records = response["records"]
    assert isinstance(records, dict)
    return records


def test_save_document_writes_the_files_of_the_first_version(tmp_path: Path) -> None:
    """A document has `meta.json`, and its version has the source and the layer records."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    document = tmp_path / "docs" / "doc-56f3"
    version = document / "v001"
    assert sorted(path.name for path in version.iterdir()) == [
        "blocks.json",
        "findings.jsonl",
        "p01.words.json",
        "p02.words.json",
        "source.md",
    ]
    assert store.load_log(tmp_path, "doc-56f3@v001") == response["append"]
    assert json.loads((document / "meta.json").read_text(encoding="utf-8")) == {
        "schema": "baroco/0.1",
        "doc": "doc-56f3",
    }
    records = records_of(response)
    assert json.loads((version / "blocks.json").read_text(encoding="utf-8")) == records["blocks"]
    assert (
        json.loads((version / "p02.words.json").read_text(encoding="utf-8")) == records["p02.words"]
    )


def test_save_document_keeps_the_title(tmp_path: Path) -> None:
    """`meta.json` has the title of the response."""
    text, response = opened("worked-example")
    store.save_document(tmp_path, response, text)
    meta = json.loads(
        (tmp_path / "docs" / "worked-example-bd0d" / "meta.json").read_text(encoding="utf-8")
    )
    assert meta == {"schema": "baroco/0.1", "doc": "worked-example-bd0d", "title": "Worked example"}
    assert faults(SCHEMAS, "meta", meta) == []


def test_source_is_kept_byte_for_byte(tmp_path: Path) -> None:
    """The source file has the bytes of the text: no change of line ends or of characters."""
    _, response = opened("two-paragraphs")
    text = "Naïve — line one\r\nline two\n\nlast\tline"
    store.save_document(tmp_path, response, text)
    source = tmp_path / "docs" / "doc-56f3" / "v001" / "source.md"
    assert source.read_bytes() == text.encode()
    assert store.load_source(tmp_path, "doc-56f3@v001") == text


def test_records_are_plain_text_for_version_control(tmp_path: Path) -> None:
    """A record file is indented JSON with the characters as they are and a final line end."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    written = (tmp_path / "docs" / "doc-56f3" / "v001" / "p02.words.json").read_text(
        encoding="utf-8"
    )
    record = records_of(response)["p02.words"]
    assert written == json.dumps(record, indent=2, ensure_ascii=False) + "\n"
    assert "Naïve" in written


def test_save_document_twice_changes_nothing(tmp_path: Path) -> None:
    """To open the same text with the same title again is not an error."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    before = {path: path.read_bytes() for path in (tmp_path / "docs").rglob("*") if path.is_file()}
    store.save_document(tmp_path, response, text)
    after = {path: path.read_bytes() for path in (tmp_path / "docs").rglob("*") if path.is_file()}
    assert before == after
    assert not list((tmp_path / "docs").rglob("*.tmp"))


def test_save_document_refuses_an_id_that_another_text_has(tmp_path: Path) -> None:
    """Two texts with one document id are a clash, and the error says what to do."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    other_text, other = opened("worked-example")
    clash = {**other, "doc": response["doc"]}
    with pytest.raises(store.StoreError, match="Give another title"):
        store.save_document(tmp_path, clash, other_text)
    assert store.load_source(tmp_path, "doc-56f3@v001") == text


def test_save_document_refuses_a_record_name_that_is_not_a_file_name(tmp_path: Path) -> None:
    """A record with a name that could leave the directory of the version is not written."""
    text, response = opened("two-paragraphs")
    records = records_of(response)
    unsafe = {**response, "records": {**records, "../outside": records["blocks"]}}
    with pytest.raises(store.StoreError, match="is not the name of a record"):
        store.save_document(tmp_path, unsafe, text)
    assert not (tmp_path / "docs" / "doc-56f3" / "outside.json").exists()


def test_load_record_reads_a_layer_record(tmp_path: Path) -> None:
    """A record is read by the name of its file without `.json`."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    records = records_of(response)
    assert store.load_record(tmp_path, "doc-56f3@v001", "blocks") == records["blocks"]
    assert store.load_record(tmp_path, "doc-56f3@v001", "p01.words") == records["p01.words"]


def test_load_version_gives_the_source_and_the_blocks(tmp_path: Path) -> None:
    """The fields of a version are the source text and the record of layer L0."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    assert store.load_version(tmp_path, "doc-56f3@v001") == {
        "source": text,
        "blocks": records_of(response)["blocks"],
    }


@pytest.mark.parametrize(
    "handle",
    [
        "doc-56f3",
        "doc-56f3@v1",
        "doc-56f3@v001/../../x",
        "../doc-56f3@v001",
        "Doc-56f3@v001",
        "doc-56f3@v001 ",
        "",
    ],
)
def test_text_that_is_not_a_handle_is_refused(tmp_path: Path, handle: str) -> None:
    """A handle has one form, and no other text reaches the file system."""
    with pytest.raises(store.StoreError, match="is not a handle"):
        store.load_source(tmp_path, handle)


def test_unknown_document_and_unknown_version_are_refused(tmp_path: Path) -> None:
    """The error names what is missing and says what exists."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    with pytest.raises(store.StoreError, match='There is no document "essay-0000"'):
        store.load_source(tmp_path, "essay-0000@v001")
    expected = re.escape('has no version "v002". Its versions are: v001.')
    with pytest.raises(store.StoreError, match=expected):
        store.load_source(tmp_path, "doc-56f3@v002")


def test_missing_record_is_refused(tmp_path: Path) -> None:
    """A record that the version does not have is an error that names the record."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    with pytest.raises(store.StoreError, match=re.escape('has no record "p09.words"')):
        store.load_record(tmp_path, "doc-56f3@v001", "p09.words")


# ---------------------------------------------------------------- lexicon


def test_load_lexicon_reads_the_four_documents(tmp_path: Path) -> None:
    """Three documents are in one directory, and the local document is in the workspace."""
    shared, root = tmp_path / "lexicon", tmp_path / ".baroco"
    (root / "lexicon").mkdir(parents=True)
    shared.mkdir()
    for path, word in (
        (shared / "base.json", "delve"),
        (shared / "triggers.json", "trigger"),
        (shared / "house.json", "robust"),
        (root / "lexicon" / "local.json", "naïve"),
    ):
        path.write_text(json.dumps({"schema": "baroco/0.1", "cls": {"stock": [word]}}), "utf-8")
    lexicon = store.load_lexicon(shared, root)
    assert {name: document["cls"]["stock"] for name, document in lexicon.items()} == {  # type: ignore[index, call-overload]
        "base": ["delve"],
        "triggers": ["trigger"],
        "house": ["robust"],
        "local": ["naïve"],
    }


def test_load_lexicon_gives_none_for_a_document_that_does_not_exist(tmp_path: Path) -> None:
    """Only the base lexicon is required."""
    (tmp_path / "base.json").write_text('{"schema": "baroco/0.1", "cls": {}}', "utf-8")
    assert store.load_lexicon(tmp_path, tmp_path / ".baroco") == {
        "base": {"schema": "baroco/0.1", "cls": {}},
        "triggers": None,
        "house": None,
        "local": None,
    }


def test_load_lexicon_needs_the_base_lexicon(tmp_path: Path) -> None:
    """A missing base lexicon is a fault of the installation."""
    with pytest.raises(store.StoreError, match="The base lexicon"):
        store.load_lexicon(tmp_path, tmp_path / ".baroco")


# ---------------------------------------------------------------- profiles


def test_load_profile_reads_the_document_of_a_profile(tmp_path: Path) -> None:
    """A profile is the file with its name in the directory of the profiles."""
    document: dict[str, JSON] = {"schema": "baroco/0.1", "name": "sceptic", "accepts": []}
    (tmp_path / "sceptic.json").write_text(json.dumps(document), encoding="utf-8")
    assert store.load_profile(tmp_path, "sceptic") == document


def test_load_profile_names_the_profiles_when_there_is_no_such_profile(tmp_path: Path) -> None:
    """The error for an unknown name lists the names that the directory has."""
    for name in ("sceptic", "layperson", "Not A Name"):
        (tmp_path / f"{name}.json").write_text("{}", encoding="utf-8")
    with pytest.raises(store.StoreError) as caught:
        store.load_profile(tmp_path, "expert")
    assert str(caught.value) == (
        'There is no profile "expert". The profiles are: layperson, sceptic.'
    )
    with pytest.raises(store.StoreError, match=r'no profile "x"\. There is no profile\.$'):
        store.load_profile(tmp_path / "missing", "x")


@pytest.mark.parametrize("name", ["../secret", "sceptic/../../secret", "Sceptic", "", "a.b"])
def test_load_profile_reads_no_file_for_a_name_that_is_no_name(tmp_path: Path, name: str) -> None:
    """A name is safe as the name of a file: it cannot name a file of another directory."""
    profiles = tmp_path / "profiles"
    profiles.mkdir()
    for path in (tmp_path / "secret.json", profiles / "Sceptic.json", profiles / "a.b.json"):
        path.write_text('{"secret": true}', encoding="utf-8")
    with pytest.raises(store.StoreError, match="There is no profile"):
        store.load_profile(profiles, name)


@pytest.mark.parametrize("text", ["[]", "{", '"sceptic"'])
def test_load_profile_rejects_a_file_that_is_no_object(tmp_path: Path, text: str) -> None:
    """The error for a file that is no JSON object names the file."""
    (tmp_path / "sceptic.json").write_text(text, encoding="utf-8")
    with pytest.raises(
        store.StoreError, match=r"sceptic\.json of the profile is not a JSON object"
    ):
        store.load_profile(tmp_path, "sceptic")


# ---------------------------------------------------------------- findings log


def test_log_of_a_version_with_no_findings_is_empty(tmp_path: Path) -> None:
    """A document with no finding has no log file, and its log has no record."""
    text, response = opened("worked-example")
    store.save_document(tmp_path, response, text)
    assert response["append"] == []
    assert not (tmp_path / "docs" / "worked-example-bd0d" / "v001" / "findings.jsonl").exists()
    assert store.load_log(tmp_path, "worked-example-bd0d@v001") == []


def test_append_log_adds_lines_and_keeps_the_earlier_lines(tmp_path: Path) -> None:
    """The log only grows: each record is one line of JSON after the earlier lines."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    path = tmp_path / "docs" / "doc-56f3" / "v001" / "findings.jsonl"
    before = path.read_bytes()
    decision: dict[str, JSON] = {
        "finding": "F-0002",
        "status": "waived",
        "blame": "text",
        "reason": "Un mot français.",
    }
    store.append_log(tmp_path, "doc-56f3@v001", [decision])
    store.append_log(tmp_path, "doc-56f3@v001", [])
    after = path.read_bytes()
    assert after.startswith(before)
    assert after[len(before) :].decode() == json.dumps(decision, ensure_ascii=False) + "\n"
    assert store.load_log(tmp_path, "doc-56f3@v001")[-1] == decision


def test_save_document_again_does_not_repeat_the_findings(tmp_path: Path) -> None:
    """To open the same document again adds no record to the findings log."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    store.save_document(tmp_path, response, text)
    assert store.load_log(tmp_path, "doc-56f3@v001") == response["append"]


def test_log_needs_a_version_that_exists(tmp_path: Path) -> None:
    """The log of a version that the workspace does not have is an error."""
    with pytest.raises(store.StoreError, match="There is no document"):
        store.load_log(tmp_path, "doc-56f3@v001")
    with pytest.raises(store.StoreError, match="There is no document"):
        store.append_log(tmp_path, "doc-56f3@v001", [{"finding": "F-0001"}])


# ---------------------------------------------------------------- later versions

REVISIONS = GOLDEN.parent / "doc_revise"


def revised(tmp_path: Path, case: str) -> tuple[str, str, dict[str, JSON]]:
    """Write the first version of a golden case of `doc_revise` to the workspace.

    Return the handle of this version, the text of the next version, and the
    response of `doc_revise`.
    """
    request = json.loads((REVISIONS / f"{case}.in.json").read_text(encoding="utf-8"))
    response = json.loads((REVISIONS / f"{case}.out.json").read_text(encoding="utf-8"))
    first = {
        "doc": request["doc"],
        "records": {"blocks": request["blocks"]},
        "append": request.get("log", []),
    }
    store.save_document(tmp_path, first, request["source"])
    return request["doc"], request["text"], response


def test_save_revision_writes_the_next_version(tmp_path: Path) -> None:
    """The next version has its source, its layer records and its findings log."""
    before, text, response = revised(tmp_path, "second-version")
    store.save_revision(tmp_path, before, response, text)
    handle = str(response["doc"])
    assert handle == before.replace("@v001", "@v002")
    version = store.version_dir(tmp_path, handle)
    assert sorted(path.name for path in version.iterdir()) == [
        "blocks.json",
        "findings.jsonl",
        "p01.words.json",
        "p03.words.json",
        "p04.words.json",
        "p05.words.json",
        "source.md",
    ]
    assert store.load_source(tmp_path, handle) == text
    assert store.load_record(tmp_path, handle, "blocks") == records_of(response)["blocks"]
    assert not list((tmp_path / "docs").rglob("*.tmp"))


def test_save_revision_keeps_the_version_before(tmp_path: Path) -> None:
    """A revision changes no file of an earlier version."""
    before, text, response = revised(tmp_path, "second-version")
    files = {path: path.read_bytes() for path in (tmp_path / "docs").rglob("*") if path.is_file()}
    store.save_revision(tmp_path, before, response, text)
    assert all(path.read_bytes() == content for path, content in files.items())


def test_next_version_takes_the_findings_log_of_the_version_before(tmp_path: Path) -> None:
    """The log of the next version is the log of the version before, and then the new records."""
    before, text, response = revised(tmp_path, "decisions-of-the-version-before")
    earlier = store.load_log(tmp_path, before)
    store.save_revision(tmp_path, before, response, text)
    appended = response["append"]
    assert isinstance(appended, list)
    assert len(appended) == 1
    assert store.load_log(tmp_path, str(response["doc"])) == [*earlier, *appended]
    assert store.load_log(tmp_path, before) == earlier


def test_next_version_of_a_document_with_no_finding_has_no_log(tmp_path: Path) -> None:
    """A version with no record for the log has no log file."""
    before, text, response = revised(tmp_path, "second-version")
    nothing: list[JSON] = []
    quiet: dict[str, JSON] = {**response, "append": nothing}
    (store.version_dir(tmp_path, before) / "findings.jsonl").unlink()
    store.save_revision(tmp_path, before, quiet, text)
    assert not (store.version_dir(tmp_path, str(response["doc"])) / "findings.jsonl").exists()


def test_only_the_last_version_can_be_revised(tmp_path: Path) -> None:
    """A document has one line of versions: the error names the version to revise."""
    before, text, response = revised(tmp_path, "second-version")
    store.require_last_version(tmp_path, before)
    store.save_revision(tmp_path, before, response, text)
    store.require_last_version(tmp_path, str(response["doc"]))
    expected = re.escape(
        f'is not the last version of the document. The last version is "{response["doc"]}".'
    )
    with pytest.raises(store.StoreError, match=expected):
        store.require_last_version(tmp_path, before)
    with pytest.raises(store.StoreError, match="There is no document"):
        store.require_last_version(tmp_path, "essay-0000@v001")


def test_versions_are_in_the_order_of_their_numbers(tmp_path: Path) -> None:
    """Version 1000 is after version 999, and a directory that is no version does not count."""
    before, _, _ = revised(tmp_path, "second-version")
    document = store.version_dir(tmp_path, before).parent
    for name in ("v999", "v1000", "notes", "v1001.tmp"):
        (document / name).mkdir()
    last = before.replace("@v001", "@v1000")
    store.require_last_version(tmp_path, last)
    with pytest.raises(store.StoreError, match=re.escape(f'The last version is "{last}".')):
        store.require_last_version(tmp_path, before.replace("@v001", "@v999"))
    expected = re.escape('has no version "v002". Its versions are: v001, v999, v1000.')
    with pytest.raises(store.StoreError, match=expected):
        store.load_source(tmp_path, before.replace("@v001", "@v002"))


def test_save_revision_refuses_a_version_that_exists(tmp_path: Path) -> None:
    """A version is written once."""
    before, text, response = revised(tmp_path, "second-version")
    store.save_revision(tmp_path, before, response, text)
    with pytest.raises(store.StoreError, match="exists already"):
        store.save_revision(tmp_path, before, response, "Another text.")
    assert store.load_source(tmp_path, str(response["doc"])) == text


def test_save_revision_refuses_the_handle_of_another_document(tmp_path: Path) -> None:
    """The next version is a version of the document that was revised."""
    before, text, response = revised(tmp_path, "second-version")
    other = {**response, "doc": "essay-0000@v002"}
    with pytest.raises(store.StoreError, match="is not a version of the document"):
        store.save_revision(tmp_path, before, other, text)
    assert not (tmp_path / "docs" / "essay-0000").exists()


def test_save_revision_refuses_a_record_name_that_is_not_a_file_name(tmp_path: Path) -> None:
    """A record with a name that could leave the directory of the version is not written."""
    before, text, response = revised(tmp_path, "second-version")
    records = records_of(response)
    unsafe = {**response, "records": {**records, "../outside": records["blocks"]}}
    with pytest.raises(store.StoreError, match="is not the name of a record"):
        store.save_revision(tmp_path, before, unsafe, text)
    assert not store.version_dir(tmp_path, before).with_name("v002").exists()


def test_a_version_that_was_not_completed_is_written_again(tmp_path: Path) -> None:
    """Files of a call that did not end are removed, and the version is written in one step."""
    before, text, response = revised(tmp_path, "second-version")
    leftover = store.version_dir(tmp_path, before).with_name("v002.tmp")
    leftover.mkdir()
    (leftover / "p09.words.json").write_text("{}", encoding="utf-8")
    store.save_revision(tmp_path, before, response, text)
    version = store.version_dir(tmp_path, str(response["doc"]))
    assert not (version / "p09.words.json").exists()
    assert not leftover.exists()


def test_load_layers_reads_the_records_of_the_paragraphs(tmp_path: Path) -> None:
    """The layer records of a version are the records of the words, by their names."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    records = records_of(response)
    assert store.load_layers(tmp_path, "doc-56f3@v001") == {
        "p01.words": records["p01.words"],
        "p02.words": records["p02.words"],
    }
    (store.version_dir(tmp_path, "doc-56f3@v001") / "p01.words.json").unlink()
    assert list(store.load_layers(tmp_path, "doc-56f3@v001")) == ["p02.words"]
    with pytest.raises(store.StoreError, match="There is no document"):
        store.load_layers(tmp_path, "essay-0000@v001")


def test_load_common_words_reads_the_list(tmp_path: Path) -> None:
    """The list of common words is one key on each line of `common-words.txt`."""
    (tmp_path / "common-words.txt").write_text("a\ncaf\u00e9\no'clock\n", encoding="utf-8")
    assert store.load_common_words(tmp_path) == ["a", "caf\u00e9", "o'clock"]
    with pytest.raises(store.StoreError, match="The list of common words"):
        store.load_common_words(tmp_path / "missing")


def test_save_local_lexicon_writes_the_document_of_the_workspace(tmp_path: Path) -> None:
    """The local lexicon is `lexicon/local.json` in the workspace, as indented JSON."""
    document: dict[str, JSON] = {
        "schema": "baroco/0.1",
        "cls": {},
        "register": {"caf\u00e9": "rare"},
        "decided": {"caf\u00e9": "b1"},
    }
    store.save_local_lexicon(tmp_path, document)
    path = tmp_path / "lexicon" / "local.json"
    assert (
        path.read_text(encoding="utf-8")
        == json.dumps(document, indent=2, ensure_ascii=False) + "\n"
    )
    later: dict[str, JSON] = {**document, "register": {"caf\u00e9": "plain"}}
    store.save_local_lexicon(tmp_path, later)
    assert json.loads(path.read_text(encoding="utf-8")) == later
    assert not list(tmp_path.rglob("*.tmp"))


# ---------------------------------------------------------------- annotations

ANNOTATION = "1\tIt\tit\tPRON\t_\t_\t0\troot\t_\t_\n"


def test_save_annotation_writes_the_file_of_the_reader_and_the_paragraph(tmp_path: Path) -> None:
    """An annotation is the file `syntax/<reader>/<para>.conllu` of the version, byte for byte."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    store.save_annotation(tmp_path, handle, {"reader": "s1", "para": "p02", "conllu": ANNOTATION})
    path = store.version_dir(tmp_path, handle) / "syntax" / "s1" / "p02.conllu"
    assert path.read_bytes() == ANNOTATION.encode()
    assert sorted(item.name for item in path.parent.iterdir()) == ["p02.conllu"]


def test_save_annotation_replaces_the_annotation_of_the_same_reader(tmp_path: Path) -> None:
    """A later annotation of a paragraph by a reader replaces the earlier one.

    Another reader has another file. To write the same annotation again changes nothing.
    """
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    directory = store.version_dir(tmp_path, handle) / "syntax"
    later = ANNOTATION.replace("PRON", "NOUN")
    for reader, content in (("s1", ANNOTATION), ("s1", later), ("s1", later), ("parser", "")):
        store.save_annotation(
            tmp_path, handle, {"reader": reader, "para": "p01", "conllu": content}
        )
    assert sorted(str(path.relative_to(directory)) for path in directory.rglob("*.conllu")) == [
        "parser/p01.conllu",
        "s1/p01.conllu",
    ]
    assert (directory / "s1" / "p01.conllu").read_text(encoding="utf-8") == later
    assert (directory / "parser" / "p01.conllu").read_bytes() == b""


@pytest.mark.parametrize(
    ("reader", "para"),
    [("../s1", "p01"), ("s1", "../p01"), ("S1", "p01"), ("", "p01"), ("s1", "1"), ("s1/x", "p01")],
)
def test_save_annotation_refuses_a_name_that_is_not_safe(
    tmp_path: Path, reader: str, para: str
) -> None:
    """The name of a reader and the id of a paragraph become the names of a directory and a file."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    with pytest.raises(store.StoreError, match="not the names of an annotation"):
        store.save_annotation(
            tmp_path, str(response["doc"]), {"reader": reader, "para": para, "conllu": ANNOTATION}
        )
    assert not (store.version_dir(tmp_path, str(response["doc"])) / "syntax").exists()


def test_save_annotation_needs_a_version_that_exists(tmp_path: Path) -> None:
    """An annotation is for a version of a document of the workspace."""
    with pytest.raises(store.StoreError, match="There is no document"):
        store.save_annotation(
            tmp_path, "essay-0000@v001", {"reader": "s1", "para": "p01", "conllu": ANNOTATION}
        )


def test_load_annotations_reads_the_files_by_reader_and_paragraph(tmp_path: Path) -> None:
    """The annotations of a version are the texts of its files, for each reader and paragraph."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    assert store.load_annotations(tmp_path, handle) == {}
    for reader, para in (("s1", "p01"), ("s1", "p02"), ("parser", "p02")):
        content = f"{reader} {para}\n"
        store.save_annotation(tmp_path, handle, {"reader": reader, "para": para, "conllu": content})
    assert store.load_annotations(tmp_path, handle) == {
        "parser": {"p02": "parser p02\n"},
        "s1": {"p01": "s1 p01\n", "p02": "s1 p02\n"},
    }


def test_load_annotations_reads_only_the_files_of_annotations(tmp_path: Path) -> None:
    """A file with another name is not an annotation.

    Bytes that are not UTF-8 do not stop a call.
    """
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    directory = store.version_dir(tmp_path, handle) / "syntax"
    for name in ("s1/p01.conllu", "s1/notes.conllu", "s1/p02.txt", "Reader 1/p01.conllu"):
        (directory / name).parent.mkdir(parents=True, exist_ok=True)
        (directory / name).write_bytes(b"a\xffb\n")
    (directory / "p01.conllu").write_bytes(b"x")
    assert store.load_annotations(tmp_path, handle) == {
        "s1": {"p01": "a\N{REPLACEMENT CHARACTER}b\n"}
    }
    with pytest.raises(store.StoreError, match="There is no document"):
        store.load_annotations(tmp_path, "essay-0000@v001")


def test_save_revision_writes_the_annotations_of_the_next_version(tmp_path: Path) -> None:
    """The next version gets the annotations of the response, with the other files in one step."""
    before, text, response = revised(tmp_path, "annotations-of-the-version-before")
    store.save_revision(tmp_path, before, response, text)
    handle = str(response["doc"])
    annotations = json.loads(
        (REVISIONS / "annotations-of-the-version-before.out.json").read_text(encoding="utf-8")
    )["annotations"]
    assert [(item["reader"], item["para"]) for item in annotations] == [
        ("parser", "p02"),
        ("s1", "p01"),
        ("s1", "p02"),
    ]
    assert store.load_annotations(tmp_path, handle) == {
        "parser": {"p02": annotations[0]["conllu"]},
        "s1": {"p01": annotations[1]["conllu"], "p02": annotations[2]["conllu"]},
    }
    assert store.load_annotations(tmp_path, before) == {}
    assert not list((tmp_path / "docs").rglob("*.tmp"))


def test_save_revision_refuses_an_annotation_name_that_is_not_safe(tmp_path: Path) -> None:
    """The name of a reader in a response becomes the name of a directory."""
    before, text, response = revised(tmp_path, "annotations-of-the-version-before")
    unsafe = {"reader": "../s1", "para": "p01", "conllu": ""}
    with pytest.raises(store.StoreError, match="not the names of an annotation"):
        store.save_revision(tmp_path, before, response | {"annotations": [unsafe]}, text)
    assert not store.version_dir(tmp_path, before).with_name("v002").exists()


# ---------------------------------------------------------------- readings

READING: dict[str, JSON] = {
    "schema": "baroco/0.1",
    "paras": {},
    "reader": {"id": "b1", "role": "blind", "independence": "fresh", "saw": ["text"]},
    "chains": [],
    "units": [],
    "answers": {},
}


def test_save_reading_writes_the_file_of_the_reader(tmp_path: Path) -> None:
    """A reading is the file `readings/<reader>/reading.json` of the version."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    assert store.load_reading(tmp_path, handle, "b1") is None
    store.save_reading(tmp_path, handle, READING)
    path = store.version_dir(tmp_path, handle) / "readings" / "b1" / "reading.json"
    assert json.loads(path.read_text(encoding="utf-8")) == READING
    assert store.load_reading(tmp_path, handle, "b1") == READING
    assert store.load_reading(tmp_path, handle, "b2") is None


def test_save_reading_replaces_the_reading_of_the_same_reader(tmp_path: Path) -> None:
    """A later record replaces the file, and the same record again gives the same bytes."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    gist: dict[str, JSON] = {"thesis": None, "supports": ["u1"], "unargued": ["u1"]}
    later = READING | {"gist": gist}
    path = store.version_dir(tmp_path, handle) / "readings" / "b1" / "reading.json"
    store.save_reading(tmp_path, handle, READING)
    store.save_reading(tmp_path, handle, later)
    first = path.read_bytes()
    store.save_reading(tmp_path, handle, later)
    assert path.read_bytes() == first
    assert store.load_reading(tmp_path, handle, "b1") == later
    assert sorted(item.name for item in path.parent.parent.iterdir()) == ["b1"]


@pytest.mark.parametrize("reader", ["../b1", "B1", "", "b1/x", "b 1"])
def test_a_reading_refuses_a_name_that_is_not_safe(tmp_path: Path, reader: str) -> None:
    """The name of a reader becomes the name of a directory."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    record = READING | {"reader": {"id": reader}}
    with pytest.raises(store.StoreError, match="is not the name of a reader"):
        store.save_reading(tmp_path, handle, record)
    with pytest.raises(store.StoreError, match="is not the name of a reader"):
        store.load_reading(tmp_path, handle, reader)
    assert not (store.version_dir(tmp_path, handle) / "readings").exists()


def test_a_reading_with_no_reader_record_is_refused(tmp_path: Path) -> None:
    """The record of a reading names its reader."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    with pytest.raises(store.StoreError, match="is not the name of a reader"):
        store.save_reading(tmp_path, str(response["doc"]), {"reader": "b1"})


def test_a_reading_needs_a_version_that_exists(tmp_path: Path) -> None:
    """A reading is for a version of a document of the workspace."""
    with pytest.raises(store.StoreError, match="There is no document"):
        store.save_reading(tmp_path, "essay-0000@v001", READING)
    with pytest.raises(store.StoreError, match="There is no document"):
        store.load_reading(tmp_path, "essay-0000@v001", "b1")


def test_a_reading_file_that_is_no_json_object_is_a_fault(tmp_path: Path) -> None:
    """A person can damage a file: the error names the file."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    store.save_reading(tmp_path, handle, READING)
    path = store.version_dir(tmp_path, handle) / "readings" / "b1" / "reading.json"
    path.write_text("[1, 2", encoding="utf-8")
    with pytest.raises(store.StoreError, match=r"reading\.json.* is not a JSON object"):
        store.load_reading(tmp_path, handle, "b1")


def test_is_reader_name_reads_the_form_of_a_name() -> None:
    """The name of a reader is lower-case letters, digits and hyphens, with a letter first."""
    assert store.is_reader_name("b1")
    assert store.is_reader_name("blind-reader-2")
    assert not store.is_reader_name("B1")
    assert not store.is_reader_name("../b1")
    assert not store.is_reader_name(None)
    assert not store.is_reader_name(7)


def test_load_readings_reads_the_record_of_each_reader(tmp_path: Path) -> None:
    """The readings of a version are the files `readings/<reader>/reading.json`, by reader."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    assert store.load_readings(tmp_path, handle) == {}
    other = READING | {"reader": {"id": "a1", "role": "author"}}
    store.save_reading(tmp_path, handle, READING)
    store.save_reading(tmp_path, handle, other)
    directory = store.version_dir(tmp_path, handle) / "readings"
    # A directory whose name is not the name of a reader, and a directory with no record,
    # are not readings.
    (directory / "Notes").mkdir()
    (directory / "Notes" / "reading.json").write_text("{}", encoding="utf-8")
    (directory / "b9").mkdir()
    assert store.load_readings(tmp_path, handle) == {"a1": other, "b1": READING}
    assert list(store.load_readings(tmp_path, handle)) == ["a1", "b1"]


INTENT: dict[str, JSON] = {
    "schema": "baroco/0.1",
    "paras": {},
    "thesis": {"gloss": "A thesis."},
    "claims": [],
    "referents": {},
    "opponents": [],
    "terms": {},
}


def test_save_intent_writes_the_file_of_the_version(tmp_path: Path) -> None:
    """The intent sheet of a version is its file `intent.json`. A later record replaces it."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    assert store.load_intent(tmp_path, handle) is None
    store.save_intent(tmp_path, handle, INTENT)
    path = store.version_dir(tmp_path, handle) / "intent.json"
    assert json.loads(path.read_text(encoding="utf-8")) == INTENT
    assert store.load_intent(tmp_path, handle) == INTENT
    first = path.read_bytes()
    store.save_intent(tmp_path, handle, INTENT)
    assert path.read_bytes() == first
    later = INTENT | {"terms": {"mind": "a note"}}
    store.save_intent(tmp_path, handle, later)
    assert store.load_intent(tmp_path, handle) == later


def test_an_intent_sheet_needs_a_version_that_exists(tmp_path: Path) -> None:
    """An intent sheet is for a version of a document of the workspace."""
    with pytest.raises(store.StoreError, match="There is no document"):
        store.save_intent(tmp_path, "essay-0000@v001", INTENT)
    with pytest.raises(store.StoreError, match="There is no document"):
        store.load_intent(tmp_path, "essay-0000@v001")


def test_an_intent_file_that_is_no_json_object_is_a_fault(tmp_path: Path) -> None:
    """A person can damage a file: the error names the file."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    path = store.version_dir(tmp_path, handle) / "intent.json"
    path.write_text("[1, 2", encoding="utf-8")
    with pytest.raises(store.StoreError, match=r"intent\.json is not a JSON object"):
        store.load_intent(tmp_path, handle)


def test_save_revision_writes_the_intent_sheet_of_the_next_version(tmp_path: Path) -> None:
    """The next version gets the record of the sheet that the response holds."""
    before, text, response = revised(tmp_path, "intent-sheet-of-the-version-before")
    store.save_intent(tmp_path, before, INTENT)
    store.save_revision(tmp_path, before, response, text)
    record = cast("dict[str, JSON]", response["intent"])
    assert record["thesis"] == {"gloss": "The critics of the view of Smith are right."}
    assert store.load_intent(tmp_path, str(response["doc"])) == record
    # The version before keeps its own record.
    assert store.load_intent(tmp_path, before) == INTENT
    assert not list((tmp_path / "docs").rglob("*.tmp"))


def test_save_revision_writes_no_intent_sheet_if_the_response_has_none(tmp_path: Path) -> None:
    """A version with no sheet has none in its next version."""
    before, text, response = revised(tmp_path, "readings-of-the-version-before")
    store.save_revision(tmp_path, before, response, text)
    assert "intent" not in response
    assert store.load_intent(tmp_path, str(response["doc"])) is None


def test_load_readers_gives_the_record_of_each_reader_and_no_reading(tmp_path: Path) -> None:
    """The records of the readers of a version are the field `reader` of each reading."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    assert store.load_readers(tmp_path, handle) == {}
    units: list[JSON] = [{"id": "u1", "para": "p01", "span": [0, 2]}]
    other = READING | {"reader": {"id": "a1", "role": "author"}, "units": units}
    store.save_reading(tmp_path, handle, READING)
    store.save_reading(tmp_path, handle, other)
    assert store.load_readers(tmp_path, handle) == {
        "a1": {"id": "a1", "role": "author"},
        "b1": READING["reader"],
    }
    assert list(store.load_readers(tmp_path, handle)) == ["a1", "b1"]
    # A file that a person damaged has no record of a reader: the executable rejects it.
    path = store.version_dir(tmp_path, handle) / "readings" / "b1" / "reading.json"
    path.write_text('{"units": []}', encoding="utf-8")
    assert store.load_readers(tmp_path, handle)["b1"] is None


def test_save_revision_writes_the_readings_of_the_next_version(tmp_path: Path) -> None:
    """The next version gets the record of each reader that the response holds."""
    before, text, response = revised(tmp_path, "readings-of-the-version-before")
    store.save_reading(tmp_path, before, READING)
    store.save_revision(tmp_path, before, response, text)
    records = cast("list[dict[str, dict[str, JSON]]]", response["readings"])
    assert [record["reader"]["id"] for record in records] == ["a1", "b1"]
    assert store.load_readings(tmp_path, str(response["doc"])) == {
        "a1": records[0],
        "b1": records[1],
    }
    # The version before keeps its own record.
    assert store.load_readings(tmp_path, before) == {"b1": READING}
    assert not list((tmp_path / "docs").rglob("*.tmp"))


def test_save_revision_refuses_a_reading_with_no_safe_name(tmp_path: Path) -> None:
    """The name of the reader of a carried reading becomes the name of a directory."""
    before, text, response = revised(tmp_path, "readings-of-the-version-before")
    unsafe = READING | {"reader": {"id": "../b1"}}
    with pytest.raises(store.StoreError, match="is not the name of a reader"):
        store.save_revision(tmp_path, before, response | {"readings": [unsafe]}, text)
    assert not store.version_dir(tmp_path, before).with_name("v002").exists()


# ---------------------------------------------------------------- proof runs

PROOF = "9c10c173" + "0" * 56
"""The id of a proof file of the tests."""

PROVED = prover.Run(
    elaborated=True,
    axioms=("propext", "Classical.choice", "Quot.sound"),
    stopped=False,
    seconds=4.21849,
    output="'step' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
)
STOPPED = prover.Run(elaborated=False, axioms=(), stopped=True, seconds=20.0041, output="")


def test_proof_record_has_the_run_and_what_made_it() -> None:
    """A record has the id of the file, the version of the server, the budget and the run."""
    record = store.proof_record(PROOF, PROVED, budget=20.0, version="0.122.0")
    assert record == {
        "schema": "baroco/0.1",
        "id": PROOF,
        "version": "0.122.0",
        "budget": 20.0,
        "seconds": 4.218,
        "elaborated": True,
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "stopped": False,
        "output": "'step' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
    }


@pytest.mark.parametrize("run", [PROVED, STOPPED])
def test_proof_record_has_the_format_of_the_schema(run: prover.Run) -> None:
    """Each record is valid for the schema `proof`."""
    record = store.proof_record(PROOF, run, budget=20.0, version="0.122.0")
    assert faults(SCHEMAS, "proof", record) == []


def test_save_proof_writes_the_record_and_the_file_of_the_document(tmp_path: Path) -> None:
    """A run is the file `proofs/<id>.json` of the document, with the proof file next to it."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    assert store.load_proofs(tmp_path, handle, version="0.122.0", budget=20.0) == {}
    record = store.proof_record(PROOF, PROVED, budget=20.0, version="0.122.0")
    store.save_proof(tmp_path, handle, record, "theorem step : True := by trivial\n")
    directory = store.version_dir(tmp_path, handle).parent / "proofs"
    assert json.loads((directory / f"{PROOF}.json").read_text(encoding="utf-8")) == record
    assert (directory / f"{PROOF}.lean").read_text(encoding="utf-8") == (
        "theorem step : True := by trivial\n"
    )
    assert sorted(path.name for path in directory.iterdir()) == [f"{PROOF}.json", f"{PROOF}.lean"]
    # A request has the three fields of the run that the executable reads.
    assert store.load_proofs(tmp_path, handle, version="0.122.0", budget=20.0) == {
        PROOF: {
            "elaborated": True,
            "axioms": ["propext", "Classical.choice", "Quot.sound"],
            "stopped": False,
        }
    }


def test_load_proofs_reads_the_runs_of_each_version_of_the_document(tmp_path: Path) -> None:
    """The runs are those of the document: a later version has them too."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    record = store.proof_record(PROOF, PROVED, budget=20.0, version="0.122.0")
    store.save_proof(tmp_path, handle, record, "the source\n")
    (store.version_dir(tmp_path, handle).parent / "v002").mkdir()
    later = handle.replace("@v001", "@v002")
    assert list(store.load_proofs(tmp_path, later, version="0.122.0", budget=20.0)) == [PROOF]


def test_load_proofs_reads_only_the_runs_of_this_version_of_the_server(tmp_path: Path) -> None:
    """A run of another version of the server is no run: its tactic set can be another one."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    record = store.proof_record(PROOF, PROVED, budget=20.0, version="0.121.0")
    store.save_proof(tmp_path, handle, record, "the source\n")
    assert store.load_proofs(tmp_path, handle, version="0.122.0", budget=20.0) == {}
    assert list(store.load_proofs(tmp_path, handle, version="0.121.0", budget=20.0)) == [PROOF]


def test_load_proofs_leaves_a_run_that_can_have_more_time(tmp_path: Path) -> None:
    """A run that used its time is no run for a check with a larger budget."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    record = store.proof_record(PROOF, STOPPED, budget=20.0, version="0.122.0")
    store.save_proof(tmp_path, handle, record, "the source\n")
    stopped: dict[str, JSON] = {PROOF: {"elaborated": False, "axioms": [], "stopped": True}}
    assert store.load_proofs(tmp_path, handle, version="0.122.0", budget=20.0) == stopped
    assert store.load_proofs(tmp_path, handle, version="0.122.0", budget=5.0) == stopped
    assert store.load_proofs(tmp_path, handle, version="0.122.0", budget=60.0) == {}
    # A run that ended in its time stays for each budget.
    done = store.proof_record(PROOF, PROVED, budget=20.0, version="0.122.0")
    store.save_proof(tmp_path, handle, done, "the source\n")
    assert list(store.load_proofs(tmp_path, handle, version="0.122.0", budget=60.0)) == [PROOF]


def test_load_proofs_reads_only_the_records_of_runs(tmp_path: Path) -> None:
    """A file that is no record of a run is not read: the server runs its proof file again."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    record = store.proof_record(PROOF, PROVED, budget=20.0, version="0.122.0")
    store.save_proof(tmp_path, handle, record, "the source\n")
    directory = store.version_dir(tmp_path, handle).parent / "proofs"
    (directory / "notes.json").write_text("{}", encoding="utf-8")
    (directory / ("a" * 64 + ".json")).write_text("not JSON", encoding="utf-8")
    (directory / ("b" * 64 + ".json")).write_text("[1, 2]", encoding="utf-8")
    (directory / ("c" * 64 + ".json")).write_text(
        json.dumps({"version": "0.122.0", "stopped": False}), encoding="utf-8"
    )
    assert list(store.load_proofs(tmp_path, handle, version="0.122.0", budget=20.0)) == [PROOF]


@pytest.mark.parametrize("proof", ["9c10c173", "../" + "a" * 61, "A" * 64, ""])
def test_save_proof_refuses_an_id_that_is_no_sha_256(tmp_path: Path, proof: str) -> None:
    """The id of a proof file is the name of its files, so it must be a SHA-256."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    record = store.proof_record(proof, PROVED, budget=20.0, version="0.122.0")
    with pytest.raises(store.StoreError, match="is not the id of a proof file"):
        store.save_proof(tmp_path, str(response["doc"]), record, "the source\n")


def test_a_proof_needs_a_version_that_exists(tmp_path: Path) -> None:
    """The runs are those of a document of the workspace."""
    record = store.proof_record(PROOF, PROVED, budget=20.0, version="0.122.0")
    with pytest.raises(store.StoreError, match="There is no document"):
        store.save_proof(tmp_path, "essay-3f9a@v001", record, "the source\n")
    with pytest.raises(store.StoreError, match="There is no document"):
        store.load_proofs(tmp_path, "essay-3f9a@v001", version="0.122.0", budget=20.0)


def test_save_certificate_writes_the_file_and_the_documents_of_the_lexicon(tmp_path: Path) -> None:
    """The certificate file is `cert/Cert.lean` of the version, next to the lexicon it reads."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    base: JSON = {"schema": "baroco/0.1", "cls": {"hedge": ["perhaps"]}}
    house: JSON = {"schema": "baroco/0.1", "cls": {}}

    path = store.save_certificate(
        tmp_path, handle, "import Baroco\n", {"base": base, "house": house, "local": None}
    )

    directory = store.version_dir(tmp_path, handle) / "cert"
    assert path == directory / "Cert.lean"
    assert path.read_text(encoding="utf-8") == "import Baroco\n"
    assert sorted(file.name for file in (directory / "lexicon").iterdir()) == [
        "base.json",
        "house.json",
    ]
    assert json.loads((directory / "lexicon" / "base.json").read_text(encoding="utf-8")) == base


def test_save_certificate_writes_the_documents_of_the_profiles(tmp_path: Path) -> None:
    """A profile is the file `cert/profiles/<name>.json`, with the name of the profile."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    profile: JSON = {"schema": "baroco/0.1", "name": "sceptic", "background": [], "accepts": []}

    path = store.save_certificate(tmp_path, str(response["doc"]), "the file\n", {}, [profile])

    stored = path.parent / "profiles" / "sceptic.json"
    assert json.loads(stored.read_text(encoding="utf-8")) == profile


@pytest.mark.parametrize("profile", [{"name": "../x"}, {"name": 7}, {}, "sceptic"])
def test_save_certificate_refuses_a_profile_with_no_safe_name(
    tmp_path: Path, profile: JSON
) -> None:
    """The name of a profile is the name of its file, so it must be the name of a profile."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    with pytest.raises(store.StoreError, match="which is no name"):
        store.save_certificate(tmp_path, str(response["doc"]), "the file\n", {}, [profile])
    assert not (store.version_dir(tmp_path, str(response["doc"])) / "cert").exists()


def test_load_profiles_gives_each_profile_in_the_order_of_the_names(tmp_path: Path) -> None:
    """The profiles of a directory are its files with the name of a profile."""
    for name in ("sceptic", "layperson"):
        (tmp_path / f"{name}.json").write_text(json.dumps({"name": name}), encoding="utf-8")
    (tmp_path / "Not A Profile.json").write_text("{}", encoding="utf-8")
    (tmp_path / "notes.txt").write_text("no profile", encoding="utf-8")

    assert store.load_profiles(tmp_path) == [{"name": "layperson"}, {"name": "sceptic"}]
    assert store.load_profiles(tmp_path / "none") == []


def test_load_profiles_refuses_a_file_that_is_no_object(tmp_path: Path) -> None:
    """A profile is a JSON object."""
    (tmp_path / "sceptic.json").write_text("[]", encoding="utf-8")
    with pytest.raises(store.StoreError, match="is not a JSON object"):
        store.load_profiles(tmp_path)


def test_save_certificate_removes_the_certificate_before(tmp_path: Path) -> None:
    """A new certificate has no file of the certificate that the version had before."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    base: JSON = {"schema": "baroco/0.1", "cls": {}}
    store.save_certificate(tmp_path, handle, "the first file\n", {"base": base, "house": base})

    path = store.save_certificate(tmp_path, handle, "the second file\n", {"base": base})

    assert path.read_text(encoding="utf-8") == "the second file\n"
    assert [file.name for file in (path.parent / "lexicon").iterdir()] == ["base.json"]


def test_a_certificate_needs_a_version_that_exists(tmp_path: Path) -> None:
    """The certificate is that of a version of the workspace."""
    with pytest.raises(store.StoreError, match="There is no document"):
        store.save_certificate(tmp_path, "essay-3f9a@v001", "the file\n", {})


def test_the_files_of_a_job_are_those_of_its_version(tmp_path: Path) -> None:
    """A job handle names a version: its record, the end of its run and its certificate."""
    text, response = opened("two-paragraphs")
    store.save_document(tmp_path, response, text)
    handle = str(response["doc"])
    job = f"{handle}#1a2b3c4d"
    record: JSON = {"id": job, "doc": handle}
    run: JSON = {"elaborated": True, "stopped": False}
    assert store.load_job(tmp_path, job) == (handle, None, None)

    store.save_certificate(tmp_path, handle, "the file\n", {}, record=record)
    assert store.load_job(tmp_path, job) == (handle, record, None)
    store.save_run(tmp_path, handle, run)
    store.save_certificate_record(tmp_path, handle, {"status": "certified"})

    directory = store.version_dir(tmp_path, handle) / "cert"
    assert store.load_job(tmp_path, job) == (handle, record, run)
    assert json.loads((directory / "certificate.json").read_text(encoding="utf-8")) == {
        "status": "certified"
    }
    # A new certificate file removes the end of the run and the certificate before.
    store.save_certificate(tmp_path, handle, "another file\n", {}, record=record)
    assert sorted(path.name for path in directory.iterdir()) == ["Cert.lean", "job.json"]


@pytest.mark.parametrize(
    "text",
    ["essay-3f9a@v001", "essay-3f9a@v001#1A2B3C4D", "essay-3f9a@v001#1a2b3c4", "../x#1a2b3c4d", ""],
)
def test_a_text_that_is_no_job_handle_has_no_file(tmp_path: Path, text: str) -> None:
    """Only the text of a job handle reaches the file system."""
    assert store.load_job(tmp_path, text) == (None, None, None)


def test_a_job_needs_a_version_that_exists(tmp_path: Path) -> None:
    """The files of a job are those of a version of the workspace."""
    with pytest.raises(store.StoreError, match="There is no document"):
        store.load_job(tmp_path, "essay-3f9a@v001#1a2b3c4d")
    with pytest.raises(store.StoreError, match="There is no document"):
        store.save_run(tmp_path, "essay-3f9a@v001", {})
    with pytest.raises(store.StoreError, match="There is no document"):
        store.save_certificate_record(tmp_path, "essay-3f9a@v001", {})


def test_a_source_text_is_a_file_with_the_key_of_its_source(tmp_path: Path) -> None:
    """A registered source text is in `sources/<key>.txt`, and a later text replaces it."""
    assert store.load_sources(tmp_path) == {}
    store.save_source(tmp_path, "smith2020", "The result is robust.\n")
    store.save_source(tmp_path, "lee:2019.a", "Caf\u00e9.\n")
    store.save_source(tmp_path, "smith2020", "The result is weak.\n")
    assert (tmp_path / "sources" / "smith2020.txt").read_bytes() == b"The result is weak.\n"
    assert store.load_sources(tmp_path) == {
        "lee:2019.a": "Caf\u00e9.\n",
        "smith2020": "The result is weak.\n",
    }


def test_a_file_with_another_name_is_no_source_text(tmp_path: Path) -> None:
    """Only a file whose name is a citation key and `.txt` is a registered source text."""
    store.save_source(tmp_path, "smith2020", "One.\n")
    (tmp_path / "sources" / "notes of the owner.txt").write_text("Two.\n", encoding="utf-8")
    (tmp_path / "sources" / "smith2020.bib").write_text("Three.\n", encoding="utf-8")
    assert store.load_sources(tmp_path) == {"smith2020": "One.\n"}


@pytest.mark.parametrize("key", ["", "../x", "a/b", ".hidden", "Smith (2020)"])
def test_a_text_that_is_no_citation_key_names_no_source_text(tmp_path: Path, key: str) -> None:
    """The key of a source is the name of a file, so only a citation key is a key."""
    with pytest.raises(store.StoreError, match="is not the citation key of a source"):
        store.save_source(tmp_path, key, "One.\n")
    assert not (tmp_path / "sources").exists()
