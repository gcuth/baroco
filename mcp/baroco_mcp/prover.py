"""Proof runner: Lean checks files that the executable wrote.

When neither a truth table nor a countermodel gives a step a verdict, the executable writes
a Lean file that states the step and uses the library's tactic set as its proof. `prove`
runs Lean on such a file inside the library's project, with a time limit, and reads two
things from the output: whether Lean accepted the file, and the axioms Lean printed for the
theorem.

This module decides nothing. The executable decides whether a run proves a step: Lean must
accept the file, and the theorem must use only permitted axioms.

A proof file contains no client text: the executable writes it from parsed forms, which are
numbers.

`check_certificate` runs Lean on a version's certificate file, which the executable also
wrote. It reads whether Lean accepted the file, and the axioms Lean printed for each
theorem. The toolchain's kernel checker then replays the file: the kernel checks every
declaration a second time, without relying on Lean's elaborator.
"""

import os
import re
import shutil
import tempfile
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path

import anyio

from baroco_mcp import JSON, procs

COMMAND = ("lake", "env", "lean")
"""Command that runs Lean on a file against the project's library."""

BUDGET = 20.0
"""Time limit, in seconds, for Lean to prove one step."""

THEOREM = "step"
"""Name of the theorem in a proof file."""

FILE_NAME = "step.lean"

OUTPUT_LIMIT = 2000
"""Number of leading characters of Lean's output that a run keeps."""

AXIOMS = re.compile(r"^'(?P<name>[^']+)' depends on axioms: \[(?P<axioms>[^\]]*)\]$", re.MULTILINE)
"""Line that Lean prints for a theorem that depends on axioms."""

NO_AXIOMS = re.compile(r"^'(?P<name>[^']+)' does not depend on any axioms$", re.MULTILINE)
"""Line that Lean prints for a theorem that depends on no axioms."""


@dataclass(frozen=True, slots=True)
class Run:
    """What the runner read from a run of Lean on a proof file."""

    elaborated: bool
    """Whether Lean exited without error and printed the theorem's axioms."""
    axioms: tuple[str, ...]
    """Axioms that Lean printed for the theorem."""
    stopped: bool
    """Whether the run hit its time limit and was stopped."""
    seconds: float
    """Duration of the run, in seconds."""
    output: str
    """Start of Lean's output, which holds the errors of a file that Lean rejected."""

    def record(self) -> dict[str, JSON]:
        """Return the run in the form the executable reads."""
        return {"elaborated": self.elaborated, "axioms": list(self.axioms), "stopped": self.stopped}


def printed_axioms(output: str) -> dict[str, tuple[str, ...]]:
    """Return the axioms that Lean printed for each theorem that has an axioms line.

    Theorem names are as Lean printed them, namespace included. A theorem that depends on no
    axioms maps to the empty tuple. Lean wraps a long list of axioms over several lines, and
    such a list is read whole.
    """
    printed: dict[str, tuple[str, ...]] = {
        found["name"]: () for found in NO_AXIOMS.finditer(output)
    }
    for found in AXIOMS.finditer(output):
        names = (name.strip() for name in found["axioms"].split(","))
        printed[found["name"]] = tuple(name for name in names if name)
    return printed


def axioms_of(output: str, theorem: str = THEOREM) -> tuple[str, ...] | None:
    """Return the axioms that Lean printed for a theorem, or `None` if it printed no line.

    A theorem that depends on no axioms has the empty tuple.
    """
    return printed_axioms(output).get(theorem)


def _file_with(source: str) -> Path:
    """Write a proof file into a new temporary directory and return its path."""
    path = Path(tempfile.mkdtemp(prefix="baroco-proof-")) / FILE_NAME
    path.write_text(source, encoding="utf-8")
    return path


async def prove(
    project: Path,
    source: str,
    *,
    budget: float = BUDGET,
    command: Sequence[str] = COMMAND,
) -> Run:
    """Run Lean on a proof file inside the library's project.

    `source` is the text of the file. The run has `budget` seconds, after which every
    process of the run is killed. Lean accepted the file if the run exited with code 0 and
    printed the theorem's axioms.

    Raises:
        OSError: The command cannot start.

    """
    path = _file_with(source)
    started = anyio.current_time()
    result: procs.Result | None = None
    try:
        with anyio.move_on_after(budget):
            result = await procs.run([*command, str(path)], stdin="", cwd=project)
    finally:
        shutil.rmtree(path.parent, ignore_errors=True)
    if result is None:
        seconds = anyio.current_time() - started
        return Run(elaborated=False, axioms=(), stopped=True, seconds=seconds, output="")
    output = result.stdout + result.stderr
    axioms = axioms_of(result.stdout)
    return Run(
        elaborated=result.returncode == 0 and axioms is not None,
        axioms=axioms or (),
        stopped=False,
        seconds=result.seconds,
        output=output[:OUTPUT_LIMIT],
    )


CERTIFICATE_BUDGET = 600.0
"""Time limit, in seconds, for Lean to check a certificate file."""


CHECKER = ("leanchecker", "--fresh")
"""Command of the toolchain's kernel checker, which replays a module, and every module it
imports, through Lean's kernel."""

MODULE = "Cert"
"""Module name of a certificate file."""


@dataclass(frozen=True, slots=True)
class Replay:
    """What the runner read from the kernel checker's replay of a certificate file."""

    status: str
    """`passed`, `failed`, `stopped` (the checker hit its time limit) or `absent` (the
    checker cannot start, because the toolchain does not have one)."""
    seconds: float
    """Duration of the replay, in seconds."""
    output: str
    """Start of the checker's output."""

    def record(self) -> dict[str, JSON]:
        """Return the replay in the form the executable reads and the workspace stores."""
        return {"status": self.status, "seconds": round(self.seconds, 1), "output": self.output}


@dataclass(frozen=True, slots=True)
class CertificateRun:
    """What the runner read from a finished run of Lean on a certificate file."""

    elaborated: bool
    """Whether Lean exited without error."""
    stopped: bool
    """Whether the run hit its time limit and was stopped."""
    axioms: dict[str, tuple[str, ...]]
    """Axioms that Lean printed, keyed by the name of each theorem that has an axioms line."""
    seconds: float
    """Duration of the run, in seconds."""
    output: str
    """Start of Lean's output, without the axioms lines."""
    replay: Replay | None = None
    """The kernel checker's replay of the file, if Lean accepted it."""

    def record(self) -> dict[str, JSON]:
        """Return the run in the form the executable reads and the workspace stores."""
        return {
            "elaborated": self.elaborated,
            "stopped": self.stopped,
            "axioms": {name: list(axioms) for name, axioms in self.axioms.items()},
            "seconds": round(self.seconds, 1),
            "output": self.output,
            "replay": self.replay.record() if self.replay else None,
        }


async def _replay(project: Path, objects: Path, command: Sequence[str], budget: float) -> Replay:
    """Replay the module of a certificate file through the kernel.

    `objects` is the directory that holds the object file Lean wrote for the certificate
    file. The checker reads it, along with the object files of the project's library.
    """
    paths = os.pathsep.join([str(objects), str(project / ".lake" / "build" / "lib" / "lean")])
    started = anyio.current_time()
    result: procs.Result | None = None
    try:
        with anyio.move_on_after(budget):
            result = await procs.run(
                [*command, MODULE], stdin="", cwd=project, env={"LEAN_PATH": paths}
            )
    except OSError:
        return Replay(status="absent", seconds=0.0, output="")
    if result is None:
        return Replay(status="stopped", seconds=anyio.current_time() - started, output="")
    return Replay(
        status="passed" if result.returncode == 0 else "failed",
        seconds=result.seconds,
        output=(result.stdout + result.stderr).strip()[:OUTPUT_LIMIT],
    )


async def check_certificate(
    project: Path,
    path: Path,
    *,
    budget: float = CERTIFICATE_BUDGET,
    command: Sequence[str] = COMMAND,
    checker: Sequence[str] = CHECKER,
) -> CertificateRun:
    """Run Lean on the certificate file `path` inside the library's project.

    The file stays in its own directory, because it reads workspace files by paths relative
    to that directory. The run has `budget` seconds, after which every process of the run is
    killed. If Lean cannot start, the result is a run that Lean did not accept, with output
    that says why.

    Lean writes the certificate's object file to a temporary directory that is removed
    after the run. If Lean accepted the file, the kernel checker `checker` replays that
    object file, with `budget` seconds of its own.
    """
    objects = Path(tempfile.mkdtemp(prefix="baroco-cert-"))
    started = anyio.current_time()
    result: procs.Result | None = None
    argv = [*command, "-R", str(path.parent), "-o", str(objects / f"{MODULE}.olean"), str(path)]
    try:
        try:
            with anyio.move_on_after(budget):
                result = await procs.run(argv, stdin="", cwd=project)
        except OSError as error:
            output = f"Lean cannot start ({error})."
            return CertificateRun(False, False, {}, 0.0, output)  # noqa: FBT003
        if result is None:
            seconds = anyio.current_time() - started
            return CertificateRun(False, True, {}, seconds, "")  # noqa: FBT003
        accepted = result.returncode == 0
        text = result.stdout + result.stderr
        rest = NO_AXIOMS.sub("", AXIOMS.sub("", text))
        return CertificateRun(
            elaborated=accepted,
            stopped=False,
            axioms=printed_axioms(result.stdout),
            seconds=result.seconds,
            output="\n".join(line for line in rest.splitlines() if line)[:OUTPUT_LIMIT],
            replay=await _replay(project, objects, checker, budget) if accepted else None,
        )
    finally:
        shutil.rmtree(objects, ignore_errors=True)
