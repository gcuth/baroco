"""The parser as a reader: a statistical Universal Dependencies parser run as a child process.

The parser is optional and off by default: the server has one only if the environment
variable `BAROCO_PARSER` holds its command. The command reads CoNLL-U text on standard
input, holding the words of one paragraph's sentences with each word's id and form and `_`
in every other column. It writes CoNLL-U text with the same sentences and words to standard
output. The `udpipe` program of UDPipe 1 is such a command:

    BAROCO_PARSER="udpipe --tag --parse /path/to/english.udpipe"

The server does not inspect the parser's rows: the executable validates them as it
validates the rows of any other reader.
"""

import shlex
from collections.abc import Mapping, Sequence

import anyio

from baroco_mcp import procs

VARIABLE = "BAROCO_PARSER"
"""Environment variable that holds the parser command."""

BUDGET = 120.0
"""Time limit, in seconds, for parsing one paragraph."""

OUTPUT_LIMIT = 500
"""Number of trailing characters of the parser's standard error that an error message keeps."""


class ParserError(Exception):
    """The parser produced no output. The message says why."""


def command(environ: Mapping[str, str]) -> tuple[str, ...]:
    """Return the parser command: the words of `BAROCO_PARSER`, split as a shell splits them.

    If the variable is unset or empty, there is no parser and the command is empty.
    """
    return tuple(shlex.split(environ.get(VARIABLE, "")))


async def parse(argv: Sequence[str], text: str, *, budget: float = BUDGET) -> str:
    """Run the parser on the words of a paragraph and return its output.

    Raises:
        ParserError: The parser cannot start, does not finish within `budget` seconds, or
            exits with a nonzero code.

    """
    ended: procs.Result | None = None
    try:
        with anyio.move_on_after(budget):
            ended = await procs.run(argv, stdin=text)
    except OSError as error:
        message = f'The parser "{argv[0]}" cannot start ({error.strerror}).'
        raise ParserError(message) from error
    if ended is None:
        message = f"The parser did not end in {budget:g} seconds."
        raise ParserError(message)
    if ended.returncode != 0:
        said = ended.stderr.strip()[-OUTPUT_LIMIT:]
        message = f"The parser ended with the exit code {ended.returncode}: {said}"
        raise ParserError(message)
    return ended.stdout
