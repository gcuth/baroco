"""The proof runner: Lean checks a file that the executable wrote.

When the executable has no verdict for a step from a truth table or from a
countermodel, it writes a Lean file that states the step and proves it with
the tactic set of the library (the specification, section 11.6, step 3c).
`prove` runs Lean on such a file in the project of the library, with a limit
of time, and reads two things from the output: whether Lean accepted the
file, and the axioms that Lean printed for the theorem.

This module decides nothing. The executable decides whether a run proves a
step: Lean accepted the file, with permitted axioms only.

The file has no text of a client: the executable writes it from parsed forms,
which are numbers.

`check_certificate` runs Lean on the certificate file of a version, which
the executable wrote too (the specification, section 16). It reads if Lean
accepted the file, and the axioms that Lean printed for each theorem. Then
the kernel checker of the toolchain replays the file: a second check of each
declaration by the kernel, which does not read the elaborator of Lean.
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
"""The command that runs Lean on a file with the library of the project."""

BUDGET = 20.0
"""The number of seconds that Lean has for the proof of one step."""

THEOREM = "step"
"""The name of the theorem of a proof file."""

FILE_NAME = "step.lean"

OUTPUT_LIMIT = 2000
"""The number of characters of the output of Lean that a run keeps."""

AXIOMS = re.compile(r"^'(?P<name>[^']+)' depends on axioms: \[(?P<axioms>[^\]]*)\]$", re.MULTILINE)
"""The line that Lean prints for a theorem with axioms."""

NO_AXIOMS = re.compile(r"^'(?P<name>[^']+)' does not depend on any axioms$", re.MULTILINE)
"""The line that Lean prints for a theorem with no axiom."""


@dataclass(frozen=True, slots=True)
class Run:
    """What the runner read of a run of Lean on a proof file."""

    elaborated: bool
    """Whether Lean ended with no error and printed the axioms of the theorem."""
    axioms: tuple[str, ...]
    """The axioms that Lean printed for the theorem."""
    stopped: bool
    """Whether the run used its time and was stopped."""
    seconds: float
    """The time of the run."""
    output: str
    """The start of the output of Lean: the errors of a file that Lean did not accept."""

    def record(self) -> dict[str, JSON]:
        """Return the run as the executable reads it."""
        return {"elaborated": self.elaborated, "axioms": list(self.axioms), "stopped": self.stopped}


def printed_axioms(output: str) -> dict[str, tuple[str, ...]]:
    """Return the axioms that Lean printed for each theorem with a line of axioms.

    The name of a theorem is the name that Lean printed, with its namespace.
    A theorem with no axiom has the empty tuple. Lean puts a long list of
    axioms on more than one line.
    """
    printed: dict[str, tuple[str, ...]] = {
        found["name"]: () for found in NO_AXIOMS.finditer(output)
    }
    for found in AXIOMS.finditer(output):
        names = (name.strip() for name in found["axioms"].split(","))
        printed[found["name"]] = tuple(name for name in names if name)
    return printed


def axioms_of(output: str, theorem: str = THEOREM) -> tuple[str, ...] | None:
    """Return the axioms that Lean printed for a theorem, or `None` if it printed none.

    A theorem with no axiom has the empty tuple.
    """
    return printed_axioms(output).get(theorem)


def _file_with(source: str) -> Path:
    """Write a proof file to a new directory, and return its path."""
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
    """Run Lean on a proof file in the project of the library.

    `source` is the text of the file. The run has `budget` seconds: after
    this time, each process of the run is killed. Lean accepted the file if
    the run ended with the exit code 0 and printed the axioms of the theorem.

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
"""The number of seconds that Lean has for a certificate file (the specification, section
18)."""


CHECKER = ("leanchecker", "--fresh")
"""The command of the kernel checker of the toolchain: it replays a module, and each module
that it imports, through the kernel of Lean."""

MODULE = "Cert"
"""The name of the module of a certificate file."""


@dataclass(frozen=True, slots=True)
class Replay:
    """What the runner read of a replay of a certificate file by the kernel checker."""

    status: str
    """`passed`, `failed`, `stopped` (the checker used its time) or `absent` (the checker
    cannot start: the toolchain has none)."""
    seconds: float
    """The time of the replay."""
    output: str
    """The start of the output of the checker."""

    def record(self) -> dict[str, JSON]:
        """Return the replay as the executable reads it, and as the workspace keeps it."""
        return {"status": self.status, "seconds": round(self.seconds, 1), "output": self.output}


@dataclass(frozen=True, slots=True)
class CertificateRun:
    """What the runner read of the end of a run of Lean on a certificate file."""

    elaborated: bool
    """Whether Lean ended with no error."""
    stopped: bool
    """Whether the run used its time and was stopped."""
    axioms: dict[str, tuple[str, ...]]
    """The axioms that Lean printed, for the name of each theorem with a line of axioms."""
    seconds: float
    """The time of the run."""
    output: str
    """The start of the output of Lean, without the lines of axioms."""
    replay: Replay | None = None
    """The replay of the file by the kernel checker, for a file that Lean accepted."""

    def record(self) -> dict[str, JSON]:
        """Return the run as the executable reads it, and as the workspace keeps it."""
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

    `objects` is the directory of the object file that Lean wrote for the
    certificate file. The checker reads it, and the object files of the
    library in the project.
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
    """Run Lean on the certificate file `path` in the project of the library.

    The file stays in its directory, because it reads files of the workspace
    by their paths from this directory. The run has `budget` seconds: after
    this time, each process of the run is killed. If Lean cannot start, the
    result is a run that Lean did not accept, and its output says why.

    Lean writes the object file of the certificate file to a directory that
    is removed after the run. If Lean accepted the file, the kernel checker
    `checker` replays this object file, with `budget` seconds of its own.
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
