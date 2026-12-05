"""The tools `certify` and `job`: the server runs Lean on a certificate file as a job.

These tests give the server a stand-in for Lean, so a job ends at once, waits
for a file, or ends with an error. `test_acceptance_certificate.py` runs Lean
itself on the certificate files.
"""

import json
import sys
from pathlib import Path
from typing import Any, cast

import anyio
import pytest
from mcp import Client
from mcp.server.mcpserver.exceptions import ToolError
from mcp.types import CallToolResult, TextContent

from baroco_mcp import prover, server, store
from tests import oracle
from tests.helpers import BINARY, NO_CHECKER, settings
from tests.schemas import faults, load_schemas

pytestmark = pytest.mark.anyio

Json = dict[str, Any]

SCHEMAS = load_schemas(Path(__file__).resolve().parents[2] / "schema")

STUB = '''"""A stand-in for Lean: it prints the axioms of each theorem of a certificate file.

In the mode `gate`, it first waits for the file `go` next to the script. In
the mode `error`, the proof of the first theorem has a fault. For a proof
file of a step, it prints the axioms of the theorem `step`. The file is the
last argument. With the option `-o`, it writes an object file.
"""
import re
import sys
import time
from pathlib import Path

mode, path = sys.argv[1], Path(sys.argv[-1])
if "-o" in sys.argv:
    Path(sys.argv[sys.argv.index("-o") + 1]).write_text(sys.argv[sys.argv.index("-R") + 1])
with (Path(__file__).parent / "runs.txt").open("a", encoding="utf-8") as runs:
    runs.write(f"start {path.name}\\n")
while mode == "gate" and not (Path(__file__).parent / "go").exists():
    time.sleep(0.02)
names = re.findall(r"^#print axioms (\\S+)$", path.read_text(encoding="utf-8"), flags=re.M)
for number, name in enumerate(names):
    faulty = mode == "error" and number == 0
    shown = "step" if path.name == "step.lean" else f"Certificate.{name}"
    axioms = "sorryAx" if faulty else "propext, Classical.choice, Quot.sound"
    print(f"'{shown}' depends on axioms: [{axioms}]")
with (Path(__file__).parent / "runs.txt").open("a", encoding="utf-8") as runs:
    runs.write(f"end {path.name}\\n")
if mode == "error":
    print(f"{path.name}:70:2: error: Tactic `decide` proved that the proposition is false")
    sys.exit(1)
'''

CHECKER = '''"""A stand-in for the kernel checker: it looks for the object file of the module.

The first directory of `LEAN_PATH` must have the object file that the
stand-in for Lean wrote. In the mode `failed`, the checker does not accept
the replay, and in the mode `slow`, it does not end.
"""
import os
import sys
import time
from pathlib import Path

mode, module = sys.argv[1], sys.argv[-1]
first, library = os.environ["LEAN_PATH"].split(os.pathsep)
with (Path(__file__).parent / "runs.txt").open("a", encoding="utf-8") as runs:
    runs.write(f"replay {module} {Path(library).name}\\n")
if not (Path(first) / f"{module}.olean").is_file():
    sys.exit(2)
if mode == "slow":
    time.sleep(30)
if mode == "failed":
    print("uncaught exception: (kernel) declaration type mismatch")
    sys.exit(1)
'''

WORKED: Json = oracle.WORKED_READING | {
    "units": oracle.WORKED_MAP_UNITS,
    "map": oracle.WORKED_MAP,
    "forms": oracle.WORKED_FORMS,
}
"""The reading of the reader `b1` of the worked example, with its map and its forms."""

OTHER_FORM: Json = {
    "props": {
        "P2": {
            "form": "all c. ex e. Event(e) & ~Causes(c, e)",
            "lex": oracle.WORKED_FORMS["props"]["P2"]["lex"][:2],
        }
    }
}
"""Another form of the second premise of the second step: a reading with it has another
certificate file."""

ROUNDS = 400
"""The largest number of times that a test asks for the state of a job."""


def lean(directory: Path, mode: str) -> tuple[str, ...]:
    """Return the command of the stand-in for Lean in a directory, for a mode."""
    directory.mkdir(parents=True, exist_ok=True)
    stub = directory / "stub.py"
    stub.write_text(STUB, encoding="utf-8")
    return (sys.executable, str(stub), mode)


def checker(directory: Path, mode: str) -> tuple[str, ...]:
    """Return the command of the stand-in for the kernel checker in a directory, for a mode."""
    directory.mkdir(parents=True, exist_ok=True)
    stub = directory / "checker.py"
    stub.write_text(CHECKER, encoding="utf-8")
    return (sys.executable, str(stub), mode)


def runs(directory: Path) -> list[str]:
    """Return the starts and the ends of the runs of the stand-in, in their order."""
    record = directory / "runs.txt"
    return record.read_text(encoding="utf-8").splitlines() if record.exists() else []


async def started(directory: Path, count: int = 1) -> None:
    """Wait until the stand-in has written `count` lines: a job starts after its tool call."""
    for _ in range(ROUNDS):
        if len(runs(directory)) >= count:
            break
        await anyio.sleep(0.02)


def text_of(result: CallToolResult) -> str:
    """Return the text of a tool result."""
    (block,) = result.content
    assert isinstance(block, TextContent)
    return block.text


async def opened(client: Client, reading: Json = WORKED) -> str:
    """Open the worked example and give its reading, and return the handle of the version."""
    result = await client.call_tool("doc_open", {"text": oracle.WORKED_EXAMPLE + "\n"})
    handle = str(result.structured_content["doc"])
    assert (await client.call_tool("reading_put", {"doc": handle, **reading})).structured_content[
        "accepted"
    ]
    return handle


async def certified(client: Client, handle: str) -> CallToolResult:
    """Call `certify` for the reading of the reader `b1` of a version."""
    return await client.call_tool("certify", {"doc": handle, "reader": "b1"})


async def ended(client: Client, job: str) -> CallToolResult:
    """Ask for the state of a job until Lean does not run for it, and return the last result."""
    result = await client.call_tool("job", {"job": job})
    for _ in range(ROUNDS):
        if result.is_error or result.structured_content["status"] != "running":
            break
        await anyio.sleep(0.02)
        result = await client.call_tool("job", {"job": job})
    return result


def cert_dir(workspace: Path, handle: str) -> Path:
    """Return the directory of the certificate of a version."""
    return store.version_dir(workspace, handle) / "cert"


def loaded(path: Path) -> Json:
    """Return the JSON object of a file."""
    return cast("Json", json.loads(path.read_text(encoding="utf-8")))


async def test_certify_writes_the_file_and_gives_the_handle_of_a_job(tmp_path: Path) -> None:
    """The result has the handle of the job and each theorem, and the workspace has the file."""
    workspace = tmp_path / "workspace"
    chosen = settings(BINARY, workspace, lean=lean(tmp_path, "gate"))
    async with Client(server.build_server(chosen)) as client:
        handle = await opened(client)
        result = await certified(client, handle)
        directory = cert_dir(workspace, handle)
        kept = sorted(path.name for path in directory.iterdir())
        record = loaded(directory / "job.json")

    assert not result.is_error
    content = result.structured_content
    assert store.JOB.fullmatch(content["job"])
    assert content["job"].startswith(handle + "#")
    assert f"call job with the handle {content['job']} for the result." in text_of(result)
    assert [item["name"] for item in content["theorems"]][:2] == ["cover_ok", "syntax_wf"]
    # The certificate file and the record of the job are for the workspace only.
    assert "cert" not in content
    assert "job_record" not in content
    assert kept == ["Cert.lean", "job.json", "lexicon", "profiles"]
    assert (directory / "Cert.lean").read_text(encoding="utf-8").startswith("import Baroco\n")
    assert sorted(path.name for path in (directory / "profiles").iterdir()) == [
        "layperson.json",
        "sceptic.json",
        "specialist.json",
    ]
    assert faults(SCHEMAS, "cert_job", record) == []
    assert record["id"] == content["job"]
    assert [item["name"] for item in record["theorems"]][-3:] == [
        "trace_layperson",
        "trace_sceptic",
        "trace_specialist",
    ]


async def test_job_gives_the_certificate_when_lean_accepted_the_file(tmp_path: Path) -> None:
    """A job whose run ended is certified, and the workspace has the certificate."""
    workspace = tmp_path / "workspace"
    chosen = settings(BINARY, workspace, lean=lean(tmp_path, "certified"))
    async with Client(server.build_server(chosen)) as client:
        handle = await opened(client)
        job = str((await certified(client, handle)).structured_content["job"])
        result = await ended(client, job)
        again = await client.call_tool("job", {"job": job})

    content = result.structured_content
    assert content["status"] == "certified"
    assert text_of(result).startswith(
        f"Certificate of {handle} for the reading of b1: certified. Lean accepted the file in "
    )
    assert text_of(result).endswith(
        "The files of the certificate are cert/Cert.lean and cert/certificate.json in the "
        "directory of the version."
    )
    directory = cert_dir(workspace, handle)
    certificate = loaded(directory / "certificate.json")
    assert certificate == content["certificate"]
    assert faults(SCHEMAS, "certificate", certificate) == []
    assert certificate["axioms"] == ["propext", "Classical.choice", "Quot.sound"]
    assert {item["status"] for item in certificate["theorems"]} == {"proved"}
    run = loaded(directory / "run.json")
    assert faults(SCHEMAS, "cert_run", run) == []
    assert run["elaborated"]
    assert len(run["axioms"]) == len(certificate["theorems"])
    # A later call gives the same state: the job is a fact of the workspace.
    assert again.structured_content == content


async def test_job_says_that_lean_runs(tmp_path: Path) -> None:
    """While Lean runs, the state is `running`, and the version has no certificate yet."""
    workspace = tmp_path / "workspace"
    chosen = settings(BINARY, workspace, lean=lean(tmp_path, "gate"))
    async with Client(server.build_server(chosen)) as client:
        handle = await opened(client)
        job = str((await certified(client, handle)).structured_content["job"])
        first = await client.call_tool("job", {"job": job})
        waiting = sorted(path.name for path in cert_dir(workspace, handle).iterdir())
        (tmp_path / "go").write_text("", encoding="utf-8")
        last = await ended(client, job)

    assert first.structured_content["status"] == "running"
    assert "certificate" not in first.structured_content
    assert text_of(first).endswith(f"Call job again with the handle {job}.")
    assert waiting == ["Cert.lean", "job.json", "lexicon", "profiles"]
    assert last.structured_content["status"] == "certified"


async def test_job_names_each_theorem_that_is_not_proved(tmp_path: Path) -> None:
    """A run that Lean ended with an error does not certify the file."""
    workspace = tmp_path / "workspace"
    chosen = settings(BINARY, workspace, lean=lean(tmp_path, "error"))
    async with Client(server.build_server(chosen)) as client:
        handle = await opened(client)
        job = str((await certified(client, handle)).structured_content["job"])
        result = await ended(client, job)

    assert result.structured_content["status"] == "failed"
    text = text_of(result)
    assert ": not certified. Lean ran for " in text
    assert "- cover_ok: not proved. Its proof has the axiom sorryAx outside the permitted" in text
    assert text.endswith(
        "The output of Lean starts with these lines:\n"
        "Cert.lean:70:2: error: Tactic `decide` proved that the proposition is false"
    )
    certificate = loaded(cert_dir(workspace, handle) / "certificate.json")
    assert certificate["status"] == "failed"
    assert certificate["theorems"][0] | {"states": ""} == {
        "name": "cover_ok",
        "states": "",
        "status": "forbidden",
        "axioms": ["sorryAx"],
    }


async def test_a_later_call_of_certify_stops_the_job_of_the_version(tmp_path: Path) -> None:
    """A version has one certificate: a second call replaces the file and stops the first job."""
    workspace = tmp_path / "workspace"
    chosen = settings(BINARY, workspace, lean=lean(tmp_path, "gate"))
    async with Client(server.build_server(chosen)) as client:
        handle = await opened(client)
        first = str((await certified(client, handle)).structured_content["job"])
        await started(tmp_path)
        other = {"doc": handle, "reader": oracle.B1, "forms": OTHER_FORM}
        assert (await client.call_tool("reading_put", other)).structured_content["accepted"]
        second = str((await certified(client, handle)).structured_content["job"])
        replaced = await client.call_tool("job", {"job": first})
        (tmp_path / "go").write_text("", encoding="utf-8")
        last = await ended(client, second)

    assert first != second
    assert replaced.is_error
    assert text_of(replaced).endswith(
        f"The job {first} is not the last job of the version: a later call of certify made the "
        f"job {second}. Call job with this handle."
    )
    assert last.structured_content["status"] == "certified"
    # Lean ran two times, and only the second run came to its end.
    assert runs(tmp_path) == ["start Cert.lean", "start Cert.lean", "end Cert.lean"]
    assert loaded(cert_dir(workspace, handle) / "certificate.json")["job"] == second


async def test_a_job_is_lost_when_its_server_stops(tmp_path: Path) -> None:
    """The run of Lean is a child of the server: a server that stops, stops the run."""
    workspace = tmp_path / "workspace"
    chosen = settings(BINARY, workspace, lean=lean(tmp_path, "gate"))
    async with Client(server.build_server(chosen)) as client:
        handle = await opened(client)
        job = str((await certified(client, handle)).structured_content["job"])
        await started(tmp_path)
        before = await client.call_tool("job", {"job": job})
    assert before.structured_content["status"] == "running"
    (tmp_path / "go").write_text("", encoding="utf-8")
    async with Client(server.build_server(chosen)) as client:
        result = await client.call_tool("job", {"job": job})

    assert result.structured_content["status"] == "lost"
    assert text_of(result) == (
        f"The job {job} has no result: the server that started it stopped before the end of "
        "the run of Lean. Call certify again."
    )
    assert runs(tmp_path) == ["start Cert.lean"]
    assert not (cert_dir(workspace, handle) / "run.json").exists()


async def test_job_says_what_is_wrong_with_a_handle(tmp_path: Path) -> None:
    """The tool says so for a text that is no job handle, and for a version with no job."""
    workspace = tmp_path / "workspace"
    chosen = settings(BINARY, workspace, lean=lean(tmp_path, "certified"))
    async with Client(server.build_server(chosen)) as client:
        handle = await opened(client)
        no_handle = await client.call_tool("job", {"job": handle})
        no_job = await client.call_tool("job", {"job": f"{handle}#1a2b3c4d"})
        no_version = await client.call_tool("job", {"job": "essay-3f9a@v001#1a2b3c4d"})

    assert no_handle.is_error
    assert text_of(no_handle).endswith(
        'The field "job" must be the handle of a job, such as "essay-3f9a@v001#1a2b3c4d".'
    )
    assert no_job.is_error
    assert text_of(no_job).endswith(
        f"The version {handle} has no job of a certificate. Call certify for a reading of the "
        "version."
    )
    assert no_version.is_error
    assert "There is no document" in text_of(no_version)


async def test_certify_refuses_a_reading_that_the_version_does_not_have(tmp_path: Path) -> None:
    """A rejection of the executable is an error of the tool, and the version gets no file."""
    workspace = tmp_path / "workspace"
    chosen = settings(BINARY, workspace, lean=lean(tmp_path, "certified"))
    async with Client(server.build_server(chosen)) as client:
        handle = await opened(client)
        result = await client.call_tool("certify", {"doc": handle, "reader": "b7"})

    assert result.is_error
    assert text_of(result).endswith(
        'There is no reading of the reader "b7". The readers with a reading are: b1.'
    )
    assert not cert_dir(workspace, handle).exists()


async def test_certify_needs_a_server_that_runs(tmp_path: Path) -> None:
    """A job is a task of a server that runs: a server that does not run starts none."""
    workspace = tmp_path / "workspace"
    chosen = settings(BINARY, workspace, lean=lean(tmp_path, "certified"))
    async with Client(server.build_server(chosen)) as client:
        handle = await opened(client)
    built = server.build_server(chosen)

    with pytest.raises(ToolError, match="The server does not run, so it cannot start a job"):
        await built.call_tool("certify", {"doc": handle, "reader": "b1"})

    assert not cert_dir(workspace, handle).exists()


async def test_the_server_runs_one_lean_job_at_a_time(tmp_path: Path) -> None:
    """The proof of a step waits for the end of the run of Lean on a certificate file."""
    workspace = tmp_path / "workspace"
    chosen = settings(BINARY, workspace, lean=lean(tmp_path, "gate"))
    asked = {"reader": "b1", "tiers": ["T4"], "profile": "sceptic"}
    async with Client(server.build_server(chosen)) as client:
        handle = await opened(client)
        job = str((await certified(client, handle)).structured_content["job"])
        await started(tmp_path)
        waiting: list[str] = []
        async with anyio.create_task_group() as group:
            group.start_soon(client.call_tool, "check", {"doc": handle, **asked})
            await anyio.sleep(1)
            waiting += runs(tmp_path)
            (tmp_path / "go").write_text("", encoding="utf-8")
        last = await ended(client, job)

    # The proof file of the second step starts after the end of the certificate file.
    assert waiting == ["start Cert.lean"]
    assert runs(tmp_path) == [
        "start Cert.lean",
        "end Cert.lean",
        "start step.lean",
        "end step.lean",
    ]
    assert last.structured_content["status"] == "certified"


async def test_the_run_of_a_certificate_reads_the_axioms_of_each_theorem(tmp_path: Path) -> None:
    """The runner reads if Lean accepted the file, the axioms and the rest of the output."""
    path = tmp_path / "cert" / "Cert.lean"
    path.parent.mkdir()
    path.write_text("#print axioms cover_ok\n#print axioms labels\n", encoding="utf-8")

    accepted = await prover.check_certificate(
        tmp_path, path, command=lean(tmp_path, "certified"), checker=NO_CHECKER
    )
    faulty = await prover.check_certificate(
        tmp_path, path, command=lean(tmp_path, "error"), checker=NO_CHECKER
    )

    permitted = ("propext", "Classical.choice", "Quot.sound")
    assert accepted.elaborated
    assert not accepted.stopped
    assert accepted.axioms == {"Certificate.cover_ok": permitted, "Certificate.labels": permitted}
    assert accepted.output == ""
    assert accepted.record() == {
        "elaborated": True,
        "stopped": False,
        "axioms": {name: list(permitted) for name in accepted.axioms},
        "seconds": round(accepted.seconds, 1),
        "output": "",
        "replay": {"status": "absent", "seconds": 0.0, "output": ""},
    }
    assert not faulty.elaborated
    assert faulty.axioms["Certificate.cover_ok"] == ("sorryAx",)
    assert faulty.output == (
        "Cert.lean:70:2: error: Tactic `decide` proved that the proposition is false"
    )


async def test_the_run_of_a_certificate_has_a_limit_of_time(tmp_path: Path) -> None:
    """The runner kills a run at its budget, and a command that cannot start gives no run."""
    path = tmp_path / "Cert.lean"
    path.write_text("#print axioms cover_ok\n", encoding="utf-8")

    slow = await prover.check_certificate(
        tmp_path, path, budget=0.3, command=lean(tmp_path, "gate")
    )
    absent = await prover.check_certificate(
        tmp_path, path, command=(str(tmp_path / "no-such-command"),)
    )

    assert (slow.elaborated, slow.stopped, slow.axioms, slow.output) == (False, True, {}, "")
    assert slow.seconds < 5  # noqa: PLR2004 - much less than the time that the stub waits
    assert (absent.elaborated, absent.stopped, absent.axioms) == (False, False, {})
    assert absent.output.startswith("Lean cannot start (")
    assert faults(SCHEMAS, "cert_run", slow.record()) == []
    assert faults(SCHEMAS, "cert_run", absent.record()) == []


async def test_the_kernel_checker_replays_a_file_that_lean_accepted(tmp_path: Path) -> None:
    """The server replays the certificate file, and the certificate has the result."""
    workspace = tmp_path / "workspace"
    chosen = settings(
        BINARY, workspace, lean=lean(tmp_path, "certified"), checker=checker(tmp_path, "passed")
    )
    async with Client(server.build_server(chosen)) as client:
        handle = await opened(client)
        job = str((await certified(client, handle)).structured_content["job"])
        result = await ended(client, job)

    assert result.structured_content["status"] == "certified"
    assert result.structured_content["certificate"]["replay"] == "passed"
    assert "The kernel checker replayed the file and each module that it imports in " in text_of(
        result
    )
    directory = cert_dir(workspace, handle)
    assert loaded(directory / "run.json")["replay"]["status"] == "passed"
    # The checker reads the object file of the module `Cert` and the library of the project.
    assert runs(tmp_path) == ["start Cert.lean", "end Cert.lean", "replay Cert lean"]
    # The object file is no file of the workspace.
    assert sorted(path.name for path in directory.iterdir()) == [
        "Cert.lean",
        "certificate.json",
        "job.json",
        "lexicon",
        "profiles",
        "run.json",
    ]


async def test_a_replay_that_the_kernel_checker_does_not_accept_is_no_certificate(
    tmp_path: Path,
) -> None:
    """Lean accepted the file and the kernel checker did not: the job failed."""
    workspace = tmp_path / "workspace"
    chosen = settings(
        BINARY, workspace, lean=lean(tmp_path, "certified"), checker=checker(tmp_path, "failed")
    )
    async with Client(server.build_server(chosen)) as client:
        handle = await opened(client)
        job = str((await certified(client, handle)).structured_content["job"])
        result = await ended(client, job)

    assert result.structured_content["status"] == "failed"
    assert result.structured_content["certificate"]["replay"] == "failed"
    assert text_of(result).endswith(
        "The output of the kernel checker starts with these lines:\n"
        "uncaught exception: (kernel) declaration type mismatch"
    )


async def test_a_file_that_lean_did_not_accept_has_no_replay(tmp_path: Path) -> None:
    """The kernel checker replays only a file that Lean accepted."""
    path = tmp_path / "cert" / "Cert.lean"
    path.parent.mkdir()
    path.write_text("#print axioms cover_ok\n", encoding="utf-8")
    passed = checker(tmp_path, "passed")

    faulty = await prover.check_certificate(
        tmp_path, path, command=lean(tmp_path, "error"), checker=passed
    )
    accepted = await prover.check_certificate(
        tmp_path, path, command=lean(tmp_path, "certified"), checker=passed
    )

    assert faulty.replay is None
    assert faulty.record()["replay"] is None
    assert accepted.replay is not None
    assert accepted.replay.status == "passed"
    assert accepted.record()["replay"] == {
        "status": "passed",
        "seconds": round(accepted.replay.seconds, 1),
        "output": "",
    }
    # The stand-in for Lean got the directory of the file as the root of its module.
    assert runs(tmp_path)[-1] == "replay Cert lean"


async def test_the_replay_has_a_limit_of_time_and_needs_a_checker(tmp_path: Path) -> None:
    """A checker that does not end is stopped, and a toolchain can have no checker."""
    path = tmp_path / "Cert.lean"
    path.write_text("#print axioms cover_ok\n", encoding="utf-8")
    command = lean(tmp_path, "certified")

    slow = await prover.check_certificate(
        tmp_path, path, budget=0.5, command=command, checker=checker(tmp_path, "slow")
    )
    absent = await prover.check_certificate(
        tmp_path, path, command=command, checker=(str(tmp_path / "no-such-checker"),)
    )

    assert slow.elaborated
    assert slow.replay is not None
    assert (slow.replay.status, slow.replay.output) == ("stopped", "")
    assert absent.elaborated
    assert absent.replay == prover.Replay(status="absent", seconds=0.0, output="")
    assert faults(SCHEMAS, "cert_run", slow.record()) == []
    assert faults(SCHEMAS, "cert_run", absent.record()) == []
