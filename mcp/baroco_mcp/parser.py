"""The parser reader: a statistical parser of Universal Dependencies as a child process.

The parser is an optional extra, and it is off by default: the server has one
only if the environment variable `BAROCO_PARSER` holds its command. The
command reads CoNLL-U text on standard input: the words of the sentences of
one paragraph, each with its id and its form, and `_` in each other column.
It writes CoNLL-U text with the same sentences and the same words on standard
output. The program `udpipe` of UDPipe 1 is such a command:

    BAROCO_PARSER="udpipe --tag --parse /path/to/english.udpipe"

The server does not read the rows of the parser: the executable validates
them as it validates the rows of each other reader.
"""

import shlex
from collections.abc import Mapping, Sequence

import anyio

from baroco_mcp import procs

VARIABLE = "BAROCO_PARSER"
"""The environment variable that holds the command of the parser."""

BUDGET = 120.0
"""The largest number of seconds that the parser gets for one paragraph."""

OUTPUT_LIMIT = 500
"""The number of characters of the standard error of the parser that a message keeps."""


class ParserError(Exception):
    """The parser gave no output. The message says why."""


def command(environ: Mapping[str, str]) -> tuple[str, ...]:
    """Return the command of the parser: the words of `BAROCO_PARSER`, as a shell cuts them.

    Without the variable, or with an empty one, there is no parser: the
    command is empty.
    """
    return tuple(shlex.split(environ.get(VARIABLE, "")))


async def parse(argv: Sequence[str], text: str, *, budget: float = BUDGET) -> str:
    """Run the parser on the words of a paragraph, and return its output.

    Raises:
        ParserError: The parser cannot start, it does not end in `budget` seconds, or it
            ends with an error.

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
