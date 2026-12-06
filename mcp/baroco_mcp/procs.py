"""Child processes.

Every child runs in its own process group. When the caller is cancelled, by a timeout for
example, the whole group is killed, so no process outlives the call that started it.

`call` adds the protocol of the `baroco` executable on top: one JSON request on standard
input, one JSON response on standard output, and exit code 0 for a result or 2 for a
rejected request.
"""

import contextlib
import json
import os
import signal
import time
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from subprocess import PIPE
from typing import cast

import anyio
from anyio.abc import ByteReceiveStream, ByteSendStream

from baroco_mcp import JSON, SCHEMA

EXIT_RESULT = 0
EXIT_REJECTED = 2

ERROR_TEXT_LIMIT = 2000
"""Number of trailing characters of standard error that a failure message keeps."""


@dataclass(frozen=True, slots=True)
class Result:
    """Outcome of a finished child process."""

    returncode: int
    stdout: str
    stderr: str
    seconds: float
    """How long the child ran, in seconds."""


class Rejected(Exception):  # noqa: N818 - a rejection is an answer, not a fault of the tool
    """`baroco` rejected the request. The message says how to correct it."""

    def __init__(self, code: str, message: str) -> None:
        """Store the rejection code; the message becomes the text of the exception."""
        super().__init__(message)
        self.code = code


class Failed(Exception):  # noqa: N818 - the name pairs with `Rejected`
    """`baroco` returned no response. This is a fault of the tool, not of the request."""


def _kill_group(pid: int) -> None:
    """Kill every process in the process group that `pid` leads."""
    with contextlib.suppress(ProcessLookupError):
        os.killpg(pid, signal.SIGKILL)


async def _drain(stream: ByteReceiveStream, chunks: list[bytes]) -> None:
    """Append every chunk read from `stream` to `chunks`."""
    chunks.extend([chunk async for chunk in stream])


async def _feed(stream: ByteSendStream, data: bytes) -> None:
    """Write `data` to `stream` and close it, even if the child exits before reading it all."""
    with contextlib.suppress(anyio.BrokenResourceError):
        if data:
            await stream.send(data)
        await stream.aclose()


async def run(
    argv: Sequence[str],
    *,
    stdin: str,
    cwd: Path | None = None,
    env: Mapping[str, str] | None = None,
) -> Result:
    """Run a program in its own process group and wait for it to finish.

    The child receives `stdin`, encoded as UTF-8, on standard input. It inherits the
    environment of this process, with the variables in `env` overriding it. If the caller is
    cancelled before the child ends, every process in the group is killed; to limit a
    child's run time, call this function inside a cancel scope with a deadline. Output that
    is not valid UTF-8 is decoded with replacement characters.

    Raises:
        OSError: The program cannot start.

    """
    started = time.monotonic()
    stdout: list[bytes] = []
    stderr: list[bytes] = []
    async with await anyio.open_process(
        list(argv),
        stdin=PIPE,
        stdout=PIPE,
        stderr=PIPE,
        cwd=cwd,
        env={**os.environ, **(env or {})},
        start_new_session=True,
    ) as process:
        # `open_process` returns every pipe the call requests, but its types cannot say so.
        child_in = cast("ByteSendStream", process.stdin)
        child_out = cast("ByteReceiveStream", process.stdout)
        child_err = cast("ByteReceiveStream", process.stderr)
        try:
            async with anyio.create_task_group() as group:
                group.start_soon(_drain, child_out, stdout)
                group.start_soon(_drain, child_err, stderr)
                group.start_soon(_feed, child_in, stdin.encode())
            returncode = await process.wait()
        except BaseException:
            _kill_group(process.pid)
            raise
        return Result(
            returncode=returncode,
            stdout=b"".join(stdout).decode(errors="replace"),
            stderr=b"".join(stderr).decode(errors="replace"),
            seconds=time.monotonic() - started,
        )


def _json_object(text: str) -> dict[str, JSON] | None:
    """Return `text` parsed as a JSON object, or `None` if it is not a single JSON object."""
    try:
        value = json.loads(text)
    except json.JSONDecodeError:
        return None
    return cast("dict[str, JSON]", value) if isinstance(value, dict) else None


async def call(
    binary: Path,
    subcommand: str,
    request: Mapping[str, JSON],
    *,
    timeout: float,  # noqa: ASYNC109 - every child needs a time limit, so this is required
) -> dict[str, JSON]:
    """Send one request to a `baroco` subcommand and return its response.

    The schema id is added to the request. The result is the response object of the
    subcommand.

    Raises:
        Rejected: The subcommand rejected the request (exit code 2).
        Failed: The executable returned no response: it cannot start, exited with another
            code, did not finish within `timeout` seconds, or wrote output that is not a
            response in this schema.

    """
    name = f"baroco {subcommand}"
    payload = json.dumps({**request, "schema": SCHEMA}, ensure_ascii=False)
    try:
        with anyio.fail_after(timeout):
            result = await run([str(binary), subcommand], stdin=payload)
    except TimeoutError as error:
        message = f"{name} did not end in {timeout:g} seconds."
        raise Failed(message) from error
    except OSError as error:
        message = f"{name} cannot start ({error}). Run `lake build` in the repository."
        raise Failed(message) from error
    if result.returncode not in {EXIT_RESULT, EXIT_REJECTED}:
        message = f"{name} ended with exit code {result.returncode}: "
        raise Failed(message + result.stderr[-ERROR_TEXT_LIMIT:])
    response = _json_object(result.stdout)
    if response is None:
        message = f"The output of {name} is not a JSON object."
        raise Failed(message)
    if response.get("schema") != SCHEMA:
        message = (
            f'The output of {name} has the schema id "{response.get("schema")}". '
            f'This server reads "{SCHEMA}". Build the executable and the server from one version.'
        )
        raise Failed(message)
    if result.returncode == EXIT_REJECTED:
        raise _rejection(name, response)
    return response


def _rejection(name: str, response: Mapping[str, JSON]) -> Rejected | Failed:
    """Return the exception for a response with exit code 2.

    The exception is `Rejected` if the response carries an error code and message, and
    `Failed` otherwise.
    """
    error = response.get("error")
    if isinstance(error, Mapping):
        code, message = error.get("code"), error.get("message")
        if isinstance(code, str) and isinstance(message, str):
            return Rejected(code, message)
    return Failed(f"{name} rejected the request without a code and a message.")
