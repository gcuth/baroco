"""Malformed annotations: `syntax_put` rejects each file of `fixtures/syntax/malformed`.

A file is the CoNLL-U text of the annotation of one paragraph. Its comments
hold the case:

    # expect = SYN-ECHO 2 3
    # text = It doesn't follow.

A comment `expect` holds a finding that the validation must give: the check,
the number of the first word, and the number of the word after the last word.
These comments are in the order of the findings. A comment `text` holds the
text of a sentence, as in a treebank. The paragraph is the sentences with a
space between each two of them.
"""

import json

import pytest

from baroco_mcp import JSON, procs
from tests.helpers import BINARY, LEXICON, REPO

pytestmark = pytest.mark.anyio

MALFORMED = REPO / "fixtures" / "syntax" / "malformed"
FILES = {path.stem: path.read_text(encoding="utf-8") for path in MALFORMED.glob("*.conllu")}
"""The text of each fixture file, by the name of the file without `.conllu`."""

MINIMUM = 10
"""The number of malformed files that the milestone asks for."""

ERROR_CHECKS = {"SYN-ECHO", "SYN-COVER", "SYN-ROOT", "SYN-CYCLE", "SYN-LABEL"}
"""The checks of the validation that reject an annotation."""

Expected = tuple[str, int, int]
"""A finding of a case: its check, its first word, and the word after its last word."""


def case_of(text: str) -> tuple[str, list[Expected]]:
    """Return the paragraph and the expected findings of a fixture file."""
    comments = [line.removeprefix("# ") for line in text.splitlines() if line.startswith("# ")]
    sentences = [item.removeprefix("text = ") for item in comments if item.startswith("text = ")]
    expected: list[Expected] = []
    for item in comments:
        if item.startswith("expect = "):
            check, start, stop = item.removeprefix("expect = ").split(" ")
            expected.append((check, int(start), int(stop)))
    return " ".join(sentences), expected


async def validated(paragraph: str, annotation: str) -> dict[str, JSON]:
    """Return the response of `syntax_put` for the annotation of a document of one paragraph."""
    source = paragraph + "\n"
    base = json.loads((LEXICON / "base.json").read_text(encoding="utf-8"))
    opened = await procs.call(
        BINARY, "doc_open", {"text": source, "lexicon": {"base": base}}, timeout=30
    )
    records = opened["records"]
    assert isinstance(records, dict)
    request: dict[str, JSON] = {
        "para": "p01",
        "reader": "s1",
        "conllu": annotation,
        "lexicon": {"base": base},
        "source": source,
        "blocks": records["blocks"],
    }
    return await procs.call(BINARY, "syntax_put", request, timeout=30)


def test_fixture_directory_has_the_files_of_the_milestone() -> None:
    """The directory has ten files or more, and each check that rejects has a file."""
    cases = [case_of(annotation) for annotation in FILES.values()]
    assert len(cases) >= MINIMUM
    assert {expected[0][0] for _, expected in cases} == ERROR_CHECKS


@pytest.mark.parametrize("name", sorted(FILES))
async def test_syntax_put_rejects_a_malformed_file(name: str) -> None:
    """The validation rejects the annotation, with each expected check at its words."""
    annotation = FILES[name]
    paragraph, expected = case_of(annotation)
    assert paragraph, "a case gives the text of its paragraph"
    assert expected, "a case names one finding or more"
    response = await validated(paragraph, annotation)
    assert response["accepted"] is False
    assert "annotation" not in response
    findings = response["findings"]
    assert isinstance(findings, list)
    found: list[Expected] = []
    for finding in findings:
        assert isinstance(finding, dict)
        span = finding["span"]
        assert isinstance(span, list)
        assert finding["severity"] == "error"
        assert finding["para"] == "p01"
        found.append((str(finding["check"]), int(str(span[0])), int(str(span[1]))))
    assert found == expected


async def test_syntax_put_accepts_the_corrected_file() -> None:
    """A malformed file with its fault corrected is accepted: the cases hold no other fault."""
    annotation = FILES["label-relation-v1"]
    paragraph, _ = case_of(annotation)
    response = await validated(paragraph, annotation.replace("\tdobj\t", "\tobj\t"))
    assert (response["accepted"], response["findings"]) == (True, [])
