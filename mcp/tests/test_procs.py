"""Child processes: process groups, timeouts, cancellation, and the protocol of `baroco`."""

import os
import stat
import sys
import time
from collections.abc import Callable
from pathlib import Path

import anyio
import pytest

from baroco_mcp import procs

pytestmark = pytest.mark.anyio

Stub = Callable[[str], Path]


@pytest.fixture
def stub(tmp_path: Path) -> Stub:
    """Return a function that writes an executable Python script and returns its path."""
    counter = iter(range(1000))

    def make(code: str) -> Path:
        path = tmp_path / f"stub{next(counter)}"
        path.write_text(f"#!{sys.executable}\n{code}", encoding="utf-8")
        path.chmod(path.stat().st_mode | stat.S_IXUSR)
        return path

    return make


def alive(pid: int) -> bool:
    """Say whether a process with the id `pid` exists."""
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    return True


async def wait_until(condition: Callable[[], bool], seconds: float = 5.0) -> bool:
    """Wait until `condition` holds. Return False if it does not hold after `seconds`."""
    deadline = time.monotonic() + seconds
    while time.monotonic() < deadline:
        if condition():
            return True
        await anyio.sleep(0.01)
    return condition()


# A stub that starts a grandchild, records both process ids, and then does not end.
FAMILY = """
import os, subprocess, sys, time
child = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)"])
with open(sys.argv[1], "w") as record:
    record.write(f"{os.getpid()} {child.pid}")
time.sleep(60)
"""


def family(record: Path) -> list[int]:
    """Return the process ids that the stub `FAMILY` wrote to `record`."""
    return [int(pid) for pid in record.read_text(encoding="utf-8").split()]


def recorded(record: Path, count: int) -> bool:
    """Say whether a stub has written `count` process ids to `record`."""
    return record.exists() and len(record.read_text(encoding="utf-8").split()) == count


async def expire_when_recorded(scope: anyio.CancelScope, record: Path, count: int) -> None:
    """Move the deadline of `scope` to now as soon as `record` holds `count` process ids."""
    await wait_until(lambda: recorded(record, count), seconds=30)
    scope.deadline = anyio.current_time()


# ---------------------------------------------------------------- run


async def test_run_passes_input_and_collects_output(stub: Stub) -> None:
    """The child reads the input and the result holds both output streams."""
    echo = stub(
        "import sys\nsys.stdout.write(sys.stdin.read().upper())\nsys.stderr.write('note')\n"
    )
    result = await procs.run([str(echo)], stdin="every event")
    assert (result.returncode, result.stdout, result.stderr) == (0, "EVERY EVENT", "note")
    assert result.seconds >= 0


async def test_run_reports_the_exit_code(stub: Stub) -> None:
    """A child that fails gives its exit code."""
    result = await procs.run([str(stub("raise SystemExit(3)\n"))], stdin="")
    assert result.returncode == 3  # noqa: PLR2004


async def test_run_passes_arguments_and_directory(stub: Stub, tmp_path: Path) -> None:
    """The child gets the arguments and starts in the given directory."""
    show = stub("import os, sys\nprint(sys.argv[1], os.getcwd())\n")
    result = await procs.run([str(show), "guide"], stdin="", cwd=tmp_path)
    assert result.stdout.split() == ["guide", str(await anyio.Path(tmp_path).resolve())]


async def test_run_gives_the_child_its_environment_with_some_other_variables(
    stub: Stub, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The child has the variables of this process, and those of `env` in the place of its own."""
    monkeypatch.setenv("BAROCO_TEST_KEPT", "kept")
    monkeypatch.setenv("BAROCO_TEST_CHANGED", "before")
    code = (
        "import os\n"
        "print(os.environ['BAROCO_TEST_KEPT'], os.environ['BAROCO_TEST_CHANGED'], "
        "os.environ.get('BAROCO_TEST_NEW'))"
    )
    plain = await procs.run([str(stub(code))], stdin="")
    changed = await procs.run(
        [str(stub(code))],
        stdin="",
        env={"BAROCO_TEST_CHANGED": "after", "BAROCO_TEST_NEW": "new"},
    )
    assert plain.stdout == "kept before None\n"
    assert changed.stdout == "kept after new\n"


async def test_run_moves_large_texts_without_deadlock(stub: Stub) -> None:
    """Input and output larger than a pipe buffer pass through."""
    echo = stub(
        "import sys\ndata = sys.stdin.read()\nsys.stdout.write(data)\nsys.stderr.write(data)\n"
    )
    text = "0123456789" * 200_000
    result = await procs.run([str(echo)], stdin=text)
    assert result.stdout == text
    assert result.stderr == text


async def test_run_survives_a_child_that_does_not_read_its_input(stub: Stub) -> None:
    """A child can end before it reads a large input."""
    result = await procs.run([str(stub("raise SystemExit(4)\n"))], stdin="0123456789" * 400_000)
    assert result.returncode == 4  # noqa: PLR2004


async def test_run_replaces_bytes_that_are_not_utf8(stub: Stub) -> None:
    """Output that is not UTF-8 does not stop the run."""
    result = await procs.run(
        [str(stub("import sys\nsys.stdout.buffer.write(b'a\\xffb')\n"))], stdin=""
    )
    assert result.stdout == "a\N{REPLACEMENT CHARACTER}b"


async def test_run_starts_the_child_in_its_own_process_group(stub: Stub) -> None:
    """The child is the leader of a new process group."""
    result = await procs.run([str(stub("import os\nprint(os.getpid(), os.getpgrp())\n"))], stdin="")
    pid, group = result.stdout.split()
    assert pid == group
    assert int(group) != os.getpgrp()


async def test_run_kills_the_group_at_a_deadline(stub: Stub, tmp_path: Path) -> None:
    """When a deadline cancels the run, the child and its own child are gone."""
    record = tmp_path / "pids"
    with anyio.move_on_after(60) as scope:
        async with anyio.create_task_group() as group:
            group.start_soon(expire_when_recorded, scope, record, 2)
            await procs.run([str(stub(FAMILY)), str(record)], stdin="")
    assert scope.cancelled_caught
    pids = family(record)
    assert await wait_until(lambda: not any(alive(pid) for pid in pids))


async def test_run_kills_the_group_on_cancellation(stub: Stub, tmp_path: Path) -> None:
    """When the caller is cancelled, the child and its own child are gone."""
    record = tmp_path / "pids"
    pids: list[int] = []
    async with anyio.create_task_group() as group:

        async def call() -> None:
            await procs.run([str(stub(FAMILY)), str(record)], stdin="")

        group.start_soon(call)
        assert await wait_until(lambda: recorded(record, 2))
        pids.extend(family(record))
        assert all(alive(pid) for pid in pids)
        group.cancel_scope.cancel()
    assert len(pids) == 2  # noqa: PLR2004
    assert await wait_until(lambda: not any(alive(pid) for pid in pids))


async def test_run_kills_a_child_that_outlives_the_leader(stub: Stub, tmp_path: Path) -> None:
    """A grandchild that keeps the output open after the leader ends is killed at the deadline."""
    record = tmp_path / "pid"
    leader = stub(
        "import subprocess, sys\n"
        "child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])\n"
        "open(sys.argv[1], 'w').write(str(child.pid))\n"
    )
    with anyio.move_on_after(60) as scope:
        async with anyio.create_task_group() as group:
            group.start_soon(expire_when_recorded, scope, record, 1)
            await procs.run([str(leader), str(record)], stdin="")
    assert scope.cancelled_caught
    (pid,) = family(record)
    assert await wait_until(lambda: not alive(pid))


async def test_run_fails_when_the_program_does_not_exist(tmp_path: Path) -> None:
    """A missing program is an error of the operating system."""
    with pytest.raises(FileNotFoundError):
        await procs.run([str(tmp_path / "missing")], stdin="")


# ---------------------------------------------------------------- call

OK = """
import json, sys
request = json.load(sys.stdin)
print(json.dumps({"schema": "baroco/0.1", "subcommand": sys.argv[1], "request": request}))
"""


async def test_call_sends_the_request_with_the_schema_id(stub: Stub) -> None:
    """The request carries the schema id, and the response is the JSON object of the child."""
    response = await procs.call(stub(OK), "guide", {"topic": "usage"}, timeout=10)
    assert response == {
        "schema": "baroco/0.1",
        "subcommand": "guide",
        "request": {"schema": "baroco/0.1", "topic": "usage"},
    }


async def test_call_raises_rejected_for_exit_code_2(stub: Stub) -> None:
    """A rejected request gives the code and the correction of the child."""
    reject = stub(
        "import json\n"
        "print(json.dumps({'schema': 'baroco/0.1',"
        " 'error': {'code': 'unknown-topic', 'message': 'The topics are: usage.'}}))\n"
        "raise SystemExit(2)\n"
    )
    with pytest.raises(procs.Rejected) as caught:
        await procs.call(reject, "guide", {"topic": "x"}, timeout=10)
    assert caught.value.code == "unknown-topic"
    assert str(caught.value) == "The topics are: usage."


@pytest.mark.parametrize(
    ("code", "expected"),
    [
        pytest.param(
            "import sys\nsys.stderr.write('boom')\nraise SystemExit(1)\n",
            "ended with exit code 1: boom",
            id="crash",
        ),
        pytest.param("print('not json')\n", "is not a JSON object", id="output-not-json"),
        pytest.param("print('[1, 2]')\n", "is not a JSON object", id="output-not-object"),
        pytest.param(
            'print(\'{"schema": "baroco/9.9"}\')\n',
            'has the schema id "baroco/9.9"',
            id="other-schema",
        ),
        pytest.param(
            'print(\'{"schema": "baroco/0.1", "error": {"code": 3}}\')\nraise SystemExit(2)\n',
            "rejected the request without a code and a message",
            id="rejection-without-message",
        ),
        pytest.param(
            'print(\'{"schema": "baroco/0.1"}\')\nraise SystemExit(2)\n',
            "rejected the request without a code and a message",
            id="rejection-without-error",
        ),
        pytest.param("import time\ntime.sleep(60)\n", "did not end in 0.5 seconds", id="timeout"),
    ],
)
async def test_call_raises_failed_when_the_child_gives_no_response(
    stub: Stub, code: str, expected: str
) -> None:
    """Each fault of the tool, not of the request, is a `Failed` that names the subcommand."""
    with pytest.raises(procs.Failed) as caught:
        await procs.call(stub(code), "guide", {}, timeout=0.5 if "sleep" in code else 10)
    assert "baroco guide" in str(caught.value)
    assert expected in str(caught.value)


async def test_call_raises_failed_when_the_binary_does_not_exist(tmp_path: Path) -> None:
    """A missing executable is a fault of the installation, and the message says what to do."""
    with pytest.raises(procs.Failed, match="lake build"):
        await procs.call(tmp_path / "baroco", "guide", {}, timeout=10)


async def test_call_keeps_only_the_end_of_a_long_error_text(stub: Stub) -> None:
    """A long text on standard error is cut to its last lines."""
    noisy = stub("import sys\nsys.stderr.write('x' * 5000 + 'the end')\nraise SystemExit(1)\n")
    with pytest.raises(procs.Failed) as caught:
        await procs.call(noisy, "guide", {}, timeout=10)
    assert str(caught.value).endswith("the end")
    assert len(str(caught.value)) < 2500  # noqa: PLR2004
