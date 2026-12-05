"""The certificate file of a document: Lean accepts the file that the executable writes.

The golden cases of `certify` do not hold the text of the file, because the
oracle does not write Lean text. These tests are the check of this text: they
ask the executable for the file of each golden request with a result, and
run Lean on it in the project of the library. A file that Lean accepts has
literals that Lean reads with their types.

One case has the marks that end a comment and a string of Lean in the source
and in the reading. A text of a client is data of the file, not Lean code
(the specification, section 11.6).
"""

import json
from pathlib import Path
from typing import Any

import pytest

from baroco_mcp import procs, prover
from tests import oracle
from tests.golden import MADE, request_text, results
from tests.helpers import BINARY, LEXICON, REPO

pytestmark = pytest.mark.anyio

Json = dict[str, Any]

FIELD = MADE["certify"]
"""The field of a response of `certify` that holds the text of the file."""


async def file_of(request: str) -> str:
    """Return the text of the certificate file that the executable writes for a request."""
    result = await procs.run([str(BINARY), "certify"], stdin=request)
    assert result.returncode == procs.EXIT_RESULT, result.stdout
    text: str = json.loads(result.stdout)[FIELD]
    return text


async def lean(text: str, directory: Path) -> procs.Result:
    """Run Lean on a certificate file in the project of the library."""
    path = directory / "Cert.lean"
    path.write_text(text, encoding="utf-8")
    return await procs.run([*prover.COMMAND, str(path)], stdin="", cwd=REPO)


@pytest.mark.parametrize("case", results("certify"))
async def test_lean_accepts_the_file_of_a_golden_request(case: str, tmp_path: Path) -> None:
    """Lean reads each literal of the file with its type, and reports nothing."""
    text = await file_of(request_text("certify", case))

    result = await lean(text, tmp_path)

    assert result.stdout + result.stderr == ""
    assert result.returncode == 0
    for name in oracle.LITERALS:
        assert text.count(f"\ndef {name} : ") == 1


async def test_lean_accepts_the_file_with_the_lexicon_of_the_repository(tmp_path: Path) -> None:
    """The file of the worked example has the whole lexicon of the repository as a literal."""
    request: Json = json.loads(request_text("certify", "worked-example"))
    request["lexicon"] = {
        name: json.loads((LEXICON / f"{name}.json").read_text(encoding="utf-8"))
        for name in ("base", "triggers", "house")
    } | {"local": None}

    result = await lean(await file_of(json.dumps(request)), tmp_path)

    assert result.stdout + result.stderr == ""
    assert result.returncode == 0


async def test_a_text_of_a_client_is_data_of_the_file() -> None:
    """The marks of Lean in a text of a client are inside a literal, with their escapes."""
    text = await file_of(request_text("certify", "text-with-the-marks-of-lean"))

    literal = 'label := "the \\"note\\" -/ of the café \\\\"'
    assert text.count(literal) == 1
    assert "'\\\\'" in text
    rest = text.replace(literal, "")
    assert rest.count("/-") == rest.count("-/") == len(oracle.LITERALS) + 1
