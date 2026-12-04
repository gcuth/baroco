"""The server runs the proof files that the verdicts of tier T4 wait for.

The executable starts no process: a response of `check` with the tier T4 has
the proof files that its verdicts wait for. The server runs Lean on each
file, keeps the record of the run with the document, and asks the executable
again with the runs. Most of these tests give the server a stand-in for
Lean, which counts its runs. One test runs Lean on the proof of the second
step of the worked example of the specification.
"""

import json
import sys
from importlib.metadata import version
from pathlib import Path
from typing import Any, cast

import pytest
from mcp import Client
from mcp.types import CallToolResult, TextContent

from baroco_mcp import server
from tests import oracle
from tests.helpers import settings

pytestmark = pytest.mark.anyio

REPO = Path(__file__).resolve().parents[2]
BINARY = REPO / ".lake" / "build" / "bin" / "baroco"

STUB = '''"""A stand-in for Lean: it counts its runs, and prints what its first argument names."""
import sys
import time
from pathlib import Path

mode, counter, path = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
with counter.open("a", encoding="utf-8") as runs:
    runs.write(path.read_text(encoding="utf-8").splitlines()[-4] + "\\n")
if mode == "proved":
    print("'step' depends on axioms: [propext, Classical.choice, Quot.sound]")
elif mode == "error":
    print(f"{path}:8:2: error: `grind` failed")
    print("'step' depends on axioms: [sorryAx]")
    sys.exit(1)
elif mode == "slow":
    time.sleep(30)
'''

WORKED: dict[str, Any] = oracle.WORKED_READING | {
    "units": oracle.WORKED_MAP_UNITS,
    "map": oracle.WORKED_MAP,
    "forms": oracle.WORKED_FORMS,
}
"""The reading of the worked example with its map and its forms. Its first step is not
valid, and its second step needs a proof."""

DENIAL: dict[str, Any] = {
    "props": {
        "P2": {
            "form": "all c. ex e. Event(e) & ~Causes(c, e)",
            "lex": oracle.WORKED_FORMS["props"]["P2"]["lex"][:2],
        }
    }
}
"""A form of the second premise of the second step that denies the first premise in other
words: the truth table does not show that the premises are inconsistent."""


def lean(tmp_path: Path, mode: str) -> tuple[str, ...]:
    """Return the command of the stand-in for Lean, for a mode."""
    stub = tmp_path / "stub.py"
    stub.write_text(STUB, encoding="utf-8")
    return (sys.executable, str(stub), mode, str(tmp_path / "runs.txt"))


def runs(tmp_path: Path) -> list[str]:
    """Return the conclusion of the proof file of each run of the stand-in, in their order."""
    counter = tmp_path / "runs.txt"
    return counter.read_text(encoding="utf-8").splitlines() if counter.exists() else []


async def opened(client: Client, forms: dict[str, Any] | None = None) -> str:
    """Open the worked example and give its reading, and return the handle of the document."""
    result = await client.call_tool("doc_open", {"text": oracle.WORKED_EXAMPLE + "\n"})
    handle = str(result.structured_content["doc"])
    await client.call_tool("reading_put", {"doc": handle, **WORKED})
    if forms:
        sent = {"doc": handle, "reader": oracle.B1, "forms": forms}
        assert (await client.call_tool("reading_put", sent)).structured_content["accepted"]
    return handle


async def checked(client: Client, handle: str, **more: object) -> CallToolResult:
    """Return the result of the checks of tier T4 on the reading of the worked example."""
    asked = {"doc": handle, "reader": "b1", "tiers": ["T4"], "profile": "sceptic"}
    return await client.call_tool("check", asked | more)


def verdicts(result: CallToolResult) -> list[tuple[str, str, str]]:
    """Return the id, the verdict and the certificate or the stage of each step of a result."""
    steps = cast("list[dict[str, str]]", result.structured_content["steps"])
    return [
        (step["id"], step["verdict"], step.get("certificate") or step["stage"]) for step in steps
    ]


def messages(result: CallToolResult) -> list[str]:
    """Return the check and the end of the message of each finding about the second step.

    The first step of the worked example is not valid, and it is valid with
    the live alternative of its premise: each result has its findings, which
    need no proof.
    """
    findings = cast("list[dict[str, Any]]", result.structured_content["findings"])
    first = [item["check"] for item in findings if item["evidence"]["step"] == "s1"]
    assert first == ["LOG-ALT", "LOG-GAP", "LOG-CIRCULAR"]
    return [
        f"{item['check']}: {item['message'].rsplit(', and ', 1)[-1]}"
        for item in findings
        if item["evidence"]["step"] != "s1"
    ]


def stored(workspace: Path, handle: str) -> list[dict[str, Any]]:
    """Return the records of the runs of the proof files of a document."""
    directory = workspace / "docs" / handle.partition("@")[0] / "proofs"
    return [
        json.loads(path.read_text(encoding="utf-8")) for path in sorted(directory.glob("*.json"))
    ]


async def test_check_runs_the_proof_of_a_step_and_keeps_the_run(tmp_path: Path) -> None:
    """A step that needs a proof is valid if Lean accepts its proof file.

    The server keeps the record of the run and the proof file with the
    document. A second check reads the record: it does not run Lean again.
    """
    workspace = tmp_path / "workspace"
    async with Client(
        server.build_server(settings(BINARY, workspace, lean=lean(tmp_path, "proved")))
    ) as client:
        handle = await opened(client)
        first = await checked(client, handle)
        second = await checked(client, handle)
    assert verdicts(first) == [("s1", "invalid", "model"), ("s2", "valid", "script")]
    assert messages(first) == []
    # The proof files are for the server: the result of the tool does not have them.
    assert "prove" not in first.structured_content
    (text,) = first.content
    assert isinstance(text, TextContent)
    assert (
        "Verdicts: s1 invalid (countermodel with 2 things; valid with the alternative 1 of P1), "
        "s2 valid (proof that Lean checked)."
    ) in text.text.splitlines()
    assert not any(line.startswith("Proof files") for line in text.text.splitlines())
    assert second.structured_content == first.structured_content
    assert len(runs(tmp_path)) == 1
    (record,) = stored(workspace, handle)
    assert record["version"] == version("baroco-mcp")
    assert (record["budget"], record["elaborated"], record["stopped"]) == (20.0, True, False)
    assert record["axioms"] == ["propext", "Classical.choice", "Quot.sound"]
    source = workspace / "docs" / handle.partition("@")[0] / "proofs" / f"{record['id']}.lean"
    assert "theorem step : Entails" in source.read_text(encoding="utf-8")


async def test_check_says_that_lean_did_not_accept_a_proof(tmp_path: Path) -> None:
    """A step whose proof Lean does not accept has no verdict, and the run stays."""
    workspace = tmp_path / "workspace"
    async with Client(
        server.build_server(settings(BINARY, workspace, lean=lean(tmp_path, "error")))
    ) as client:
        handle = await opened(client)
        first = await checked(client, handle)
        second = await checked(client, handle)
    assert verdicts(first) == [("s1", "invalid", "model"), ("s2", "unknown", "budget")]
    assert messages(first) == ["LOG-UNKNOWN: the tactic set found no proof of the step."]
    assert verdicts(second) == verdicts(first)
    assert len(runs(tmp_path)) == 1
    (record,) = stored(workspace, handle)
    assert (record["elaborated"], record["axioms"]) == (False, ["sorryAx"])
    assert "error: `grind` failed" in record["output"]


async def test_check_stops_a_proof_that_uses_its_time(tmp_path: Path) -> None:
    """A run has the budget of the call. A later check with a larger budget runs the file again."""
    workspace = tmp_path / "workspace"
    async with Client(
        server.build_server(settings(BINARY, workspace, lean=lean(tmp_path, "slow")))
    ) as client:
        handle = await opened(client)
        short = await checked(client, handle, budget=0.5)
        same = await checked(client, handle, budget=0.5)
    assert verdicts(short) == [("s1", "invalid", "model"), ("s2", "unknown", "budget")]
    assert messages(short) == ["LOG-UNKNOWN: the run of the proof used its time."]
    assert verdicts(same) == verdicts(short)
    assert len(runs(tmp_path)) == 1
    (record,) = stored(workspace, handle)
    assert (record["budget"], record["stopped"], record["elaborated"]) == (0.5, True, False)
    async with Client(
        server.build_server(settings(BINARY, workspace, lean=lean(tmp_path, "proved")))
    ) as client:
        longer = await checked(client, handle)
    assert verdicts(longer) == [("s1", "invalid", "model"), ("s2", "valid", "script")]
    stopped, proved = runs(tmp_path)
    assert stopped == proved
    (record,) = stored(workspace, handle)
    assert (record["budget"], record["stopped"], record["elaborated"]) == (20.0, False, True)


async def test_check_runs_the_proofs_of_a_step_one_after_the_other(tmp_path: Path) -> None:
    """A step can wait for two files: the proof that its premises are inconsistent comes first.

    With this proof, the step needs no proof of its own. Without it, the
    server runs the proof file of the step in a second round. The first
    round has one file more: the proof that the commitments of the author,
    which have the premises of the step, are inconsistent.
    """
    workspace = tmp_path / "workspace"
    async with Client(
        server.build_server(settings(BINARY, workspace, lean=lean(tmp_path, "proved")))
    ) as client:
        handle = await opened(client, DENIAL)
        shown = await checked(client, handle)
    assert verdicts(shown) == [("s1", "invalid", "model"), ("s2", "valid", "trivial")]
    assert [message.split(":")[0] for message in messages(shown)] == ["LOG-INCONSISTENT"]
    assert runs(tmp_path) == ["    Form.fls := by", "    Form.fls := by"]
    other = tmp_path / "other"
    other.mkdir()
    async with Client(
        server.build_server(settings(BINARY, other / "workspace", lean=lean(other, "error")))
    ) as client:
        handle = await opened(client, DENIAL)
        unknown = await checked(client, handle)
    assert verdicts(unknown) == [("s1", "invalid", "model"), ("s2", "unknown", "budget")]
    premises, commitments, step = runs(other)
    assert premises == commitments == "    Form.fls := by"
    assert step != premises
    assert len({record["id"] for record in stored(other / "workspace", handle)}) == 3  # noqa: PLR2004


async def test_check_gives_the_other_verdicts_if_lean_cannot_start(tmp_path: Path) -> None:
    """A server with no Lean runs no proof: a step that needs one has no verdict."""
    workspace = tmp_path / "workspace"
    absent = (str(tmp_path / "no-such-command"),)
    async with Client(server.build_server(settings(BINARY, workspace, lean=absent))) as client:
        handle = await opened(client)
        result = await checked(client, handle)
    assert not result.is_error
    assert verdicts(result) == [("s1", "invalid", "model"), ("s2", "unknown", "pending")]
    assert messages(result) == ["LOG-UNKNOWN: Lean did not run the proof of the step."]
    assert "prove" not in result.structured_content
    (text,) = result.content
    assert isinstance(text, TextContent)
    assert "Proof files with no run: 1." in text.text.splitlines()
    assert stored(workspace, handle) == []


async def test_check_of_tier_3_runs_no_proof(tmp_path: Path) -> None:
    """Only a check with the tier T4 runs proof files."""
    workspace = tmp_path / "workspace"
    async with Client(
        server.build_server(settings(BINARY, workspace, lean=lean(tmp_path, "proved")))
    ) as client:
        handle = await opened(client)
        result = await checked(client, handle, tiers=["T3"])
    assert not result.is_error
    assert runs(tmp_path) == []
    assert stored(workspace, handle) == []


@pytest.mark.parametrize("budget", [0, -1, 601])
async def test_check_refuses_a_budget_that_is_no_time(tmp_path: Path, budget: float) -> None:
    """The budget of a proof is a number of seconds, more than 0 and 600 at most."""
    workspace = tmp_path / "workspace"
    async with Client(
        server.build_server(settings(BINARY, workspace, lean=lean(tmp_path, "proved")))
    ) as client:
        handle = await opened(client)
        result = await checked(client, handle, budget=budget)
    assert result.is_error
    (text,) = result.content
    assert isinstance(text, TextContent)
    assert text.text.endswith(
        "The argument budget must be a number of seconds: more than 0, and 600 at most."
    )
    assert runs(tmp_path) == []


async def test_check_proves_the_second_step_of_the_worked_example(tmp_path: Path) -> None:
    """Lean accepts the proof of the tactic set for the second step of appendix C.

    The first step is not valid: a model with two things is a countermodel.
    """
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        handle = await opened(client)
        result = await checked(client, handle)
    assert verdicts(result) == [("s1", "invalid", "model"), ("s2", "valid", "script")]
    assert messages(result) == []
    (record,) = stored(tmp_path, handle)
    assert record["elaborated"]
    assert set(record["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
