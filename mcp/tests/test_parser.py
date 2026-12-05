"""The parser reader: the command of the parser, and its run as a child process."""

import sys
from pathlib import Path

import pytest

from baroco_mcp import parser

pytestmark = pytest.mark.anyio

STAND_IN = '''"""A stand-in for a parser: it reads rows, and writes them with labels.

In the mode `rows`, the first word of each sentence is the root, and each
other word is its dependent. In the mode `wrong`, the head of each other word
is no word of the sentence. In the mode `fail`, it ends with an error. In the
mode `slow`, it does not end.
"""
import sys
import time

mode = sys.argv[1]
if mode == "slow":
    time.sleep(600)
if mode == "fail":
    sys.stderr.write("no model\\n")
    sys.exit(3)
for line in sys.stdin.read().split("\\n"):
    columns = line.split("\\t")
    if len(columns) < 2:
        print()
        continue
    first = columns[0] == "1"
    labels = ["0", "root"] if first else ["99" if mode == "wrong" else "1", "dep"]
    print("\\t".join([*columns[:2], columns[1].lower(), "X", "_", "_", *labels, "_", "_"]))
'''
"""The text of the stand-in for a parser."""


def stand_in(directory: Path, mode: str) -> tuple[str, ...]:
    """Write the stand-in for a parser to a directory, and return its command."""
    script = directory / "parser.py"
    script.write_text(STAND_IN, encoding="utf-8")
    return (sys.executable, "-I", str(script), mode)


def test_the_command_is_the_words_of_the_variable() -> None:
    """Without the variable there is no parser, and a path can have a space in quotation marks."""
    assert parser.command({}) == ()
    assert parser.command({"BAROCO_PARSER": "  "}) == ()
    assert parser.command({"BAROCO_PARSER": 'udpipe --tag --parse "/my models/en.udpipe"'}) == (
        "udpipe",
        "--tag",
        "--parse",
        "/my models/en.udpipe",
    )


async def test_parse_gives_the_output_of_the_parser(tmp_path: Path) -> None:
    """The parser gets the words on standard input, and its standard output is the result."""
    words = "1\tIt\t_\t_\t_\t_\t_\t_\t_\t_\n2\tfollows\t_\t_\t_\t_\t_\t_\t_\t_\n"
    output = await parser.parse(stand_in(tmp_path, "rows"), words)
    assert output.splitlines()[:2] == [
        "1\tIt\tit\tX\t_\t_\t0\troot\t_\t_",
        "2\tfollows\tfollows\tX\t_\t_\t1\tdep\t_\t_",
    ]


async def test_a_parser_that_ends_with_an_error_gives_no_output(tmp_path: Path) -> None:
    """The message has the exit code and what the parser wrote to standard error."""
    with pytest.raises(parser.ParserError, match="ended with the exit code 3: no model"):
        await parser.parse(stand_in(tmp_path, "fail"), "")


async def test_a_parser_that_does_not_end_is_stopped(tmp_path: Path) -> None:
    """The parser has a budget of time for one paragraph."""
    with pytest.raises(parser.ParserError, match=r"did not end in 0\.2 seconds"):
        await parser.parse(stand_in(tmp_path, "slow"), "", budget=0.2)


async def test_a_parser_that_is_no_program_cannot_start(tmp_path: Path) -> None:
    """A command that names no program is an error of the settings."""
    with pytest.raises(parser.ParserError, match="cannot start"):
        await parser.parse((str(tmp_path / "no-such-parser"),), "")
