"""The proof runner: process control with a stub, and Lean on the proof files of the fixtures."""

import sys
from pathlib import Path

import pytest

from baroco_mcp import prover
from tests.helpers import REPO

pytestmark = pytest.mark.anyio

PROOFS = REPO / "fixtures" / "proofs"

STUB = '''"""A stand-in for Lean: it prints what its first argument names."""
import sys
import time
from pathlib import Path

mode, path = sys.argv[1], Path(sys.argv[2])
assert path.read_text(encoding="utf-8") == "the source\\n", "the file has the source"
if mode == "proved":
    print("'step' depends on axioms: [propext, Classical.choice, Quot.sound]")
elif mode == "no-axiom":
    print("'step' does not depend on any axioms")
elif mode == "forbidden":
    print("'step' depends on axioms: [propext, sorryAx]")
elif mode == "other-theorem":
    print("'helper' depends on axioms: [propext]")
elif mode == "error":
    print(f"{path}:8:2: error: `grind` failed")
    sys.exit(1)
elif mode == "error-after-axioms":
    print("'step' depends on axioms: [propext]")
    sys.exit(1)
elif mode == "slow":
    time.sleep(30)
'''


def command(tmp_path: Path, mode: str) -> tuple[str, ...]:
    """Return the command of the stub for a mode."""
    stub = tmp_path / "stub.py"
    stub.write_text(STUB, encoding="utf-8")
    return (sys.executable, str(stub), mode)


async def run(tmp_path: Path, mode: str, budget: float = 20.0) -> prover.Run:
    """Run the stub on a source text."""
    return await prover.prove(
        tmp_path, "the source\n", budget=budget, command=command(tmp_path, mode)
    )


async def test_a_run_that_lean_accepts_has_its_axioms(tmp_path: Path) -> None:
    """The runner reads the axioms that Lean printed for the theorem."""
    proved = await run(tmp_path, "proved")
    assert (proved.elaborated, proved.stopped) == (True, False)
    assert proved.axioms == ("propext", "Classical.choice", "Quot.sound")
    assert proved.record() == {
        "elaborated": True,
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "stopped": False,
    }
    plain = await run(tmp_path, "no-axiom")
    assert (plain.elaborated, plain.axioms) == (True, ())
    # The runner does not decide: a forbidden axiom is in the record, for the executable.
    forbidden = await run(tmp_path, "forbidden")
    assert (forbidden.elaborated, forbidden.axioms) == (True, ("propext", "sorryAx"))


async def test_a_run_with_an_error_is_no_proof(tmp_path: Path) -> None:
    """Lean did not accept a file with an error, or a file with no line for the theorem."""
    failed = await run(tmp_path, "error")
    assert (failed.elaborated, failed.axioms, failed.stopped) == (False, (), False)
    assert "error: `grind` failed" in failed.output
    late = await run(tmp_path, "error-after-axioms")
    assert (late.elaborated, late.axioms) == (False, ("propext",))
    other = await run(tmp_path, "other-theorem")
    assert (other.elaborated, other.axioms) == (False, ())


async def test_a_run_that_uses_its_time_is_stopped(tmp_path: Path) -> None:
    """The runner kills a run at its budget, and the run is no proof."""
    slow = await run(tmp_path, "slow", budget=0.3)
    assert (slow.elaborated, slow.axioms, slow.stopped) == (False, (), True)
    assert slow.seconds < 5  # noqa: PLR2004 - much less than the 30 seconds of the stub
    assert slow.record() == {"elaborated": False, "axioms": [], "stopped": True}


async def test_the_runner_leaves_no_file(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The directory of a proof file is gone after the run, also after an error."""
    monkeypatch.setenv("TMPDIR", str(tmp_path / "scratch"))
    (tmp_path / "scratch").mkdir()
    monkeypatch.setattr("tempfile.tempdir", None)
    await run(tmp_path, "proved")
    await run(tmp_path, "error")
    await run(tmp_path, "slow", budget=0.2)
    assert list((tmp_path / "scratch").iterdir()) == []


def test_the_axioms_of_a_theorem_are_read_from_its_line() -> None:
    """The line of another theorem does not count, and a theorem with no line has no axioms."""
    output = (
        "'helper' depends on axioms: [sorryAx]\n'step' depends on axioms: [propext, Quot.sound]\n"
    )
    assert prover.axioms_of(output) == ("propext", "Quot.sound")
    assert prover.axioms_of(output, "helper") == ("sorryAx",)
    assert prover.axioms_of("'step' does not depend on any axioms\n") == ()
    assert prover.axioms_of("error: unknown tactic\n") is None
    assert prover.axioms_of("") is None


def test_the_axioms_of_each_theorem_are_read_from_the_output() -> None:
    """Each line of axioms gives a theorem, by the name that Lean printed.

    Lean puts the axioms of a theorem with a long name on more than one line.
    """
    output = (
        "Cert.lean:4:2: error: Tactic `decide` proved that the proposition\n  1 = 2\nis false\n"
        "'Certificate.«step_s-1_valid»' depends on axioms: [propext,\n Classical.choice,\n"
        " Quot.sound]\n"
        "'Certificate.labels' does not depend on any axioms\n"
        "'Certificate.cover_ok' depends on axioms: [sorryAx]\n"
    )
    assert prover.printed_axioms(output) == {
        "Certificate.«step_s-1_valid»": ("propext", "Classical.choice", "Quot.sound"),
        "Certificate.labels": (),
        "Certificate.cover_ok": ("sorryAx",),
    }
    assert prover.printed_axioms("") == {}


async def test_lean_proves_the_second_step_of_the_worked_example() -> None:
    """Lean accepts the proof file of a valid step, with the three permitted axioms."""
    source = (PROOFS / "second-step.lean").read_text(encoding="utf-8")
    proved = await prover.prove(REPO, source, budget=120.0)
    assert (proved.elaborated, proved.stopped) == (True, False), proved.output
    assert set(proved.axioms) == {"propext", "Classical.choice", "Quot.sound"}


async def test_lean_does_not_prove_the_first_step_of_the_worked_example() -> None:
    """The tactic set proves no step that is not valid: Lean gives an error.

    Lean goes on after the error and prints the axioms of the theorem: a
    theorem with no proof has the axiom `sorryAx`, which is not permitted.
    """
    source = (PROOFS / "first-step.lean").read_text(encoding="utf-8")
    failed = await prover.prove(REPO, source, budget=120.0)
    assert (failed.elaborated, failed.stopped) == (False, False)
    assert "sorryAx" in failed.axioms
    assert "error" in failed.output
