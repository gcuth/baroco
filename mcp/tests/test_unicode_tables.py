"""The tables of the quick check for Unicode NFC, and the check of the executable."""

import re
import unicodedata
from typing import Any

import pytest

from baroco_mcp import JSON, SCHEMA, procs
from tests import unicode_tables
from tests.helpers import BINARY

pytestmark = pytest.mark.anyio

SAMPLES = [
    "A plain text.",
    "caf\u00e9",
    "cafe\u0301",
    "x\u0305",
    "\u212b",
    "\u2126",
    "\u03bb\u1f79\u03b3\u03bf\u03c2",
    "\uf900",
    "\ufb01",
    "\ud55c",
    "\u1112\u1161\u11ab",
    "a\u0323\u0301",
    "a\u0301\u0323",
    "e\u0327\u0301",
    "\u0915\u093c",
    "\u0958",
]
"""Texts in NFC and texts that are not in it. Each character is in each version of Unicode
that the supported versions of Python have."""


def holds(code: int, table: list[unicode_tables.Range]) -> bool:
    """Say whether a code point is in a table of ranges."""
    return any(low <= code <= high for low, high, _ in table)


def test_ranges_join_code_points_with_one_value() -> None:
    """Code points that follow each other and have one value make one range."""
    values = [(1, 5), (2, 5), (3, 6), (5, 6), (6, 6)]
    assert unicode_tables.ranges(values) == [(1, 2, 5), (3, 3, 6), (5, 6, 6)]
    assert unicode_tables.ranges([]) == []


def test_tables_have_the_known_characters() -> None:
    """Each table has characters whose property is known, and does not have their neighbours."""
    classes = {low: value for low, _, value in unicode_tables.combining_classes()}
    assert (classes[0x300], classes[0x316]) == (230, 220)
    never, maybe = unicode_tables.never(), unicode_tables.maybe()
    assert all(holds(code, never) for code in (0x212B, 0x2126, 0x340, 0xF900, 0x958))
    assert not any(holds(code, never) for code in (0x41, 0xC5, 0x301, 0xFB01, 0xD55C))
    assert all(holds(code, maybe) for code in (0x301, 0x323, 0x93C, 0x1161, 0x11A8))
    assert not any(holds(code, maybe) for code in (0x305, 0x212B, 0x1100, 0x41))


def test_the_lean_module_has_the_tables_of_this_python() -> None:
    """The module in the repository is what the generator writes, for one version of Unicode."""
    text = unicode_tables.TARGET.read_text(encoding="utf-8")
    recorded = re.search(r'unicodeVersion : String := "([^"]+)"', text)
    assert recorded is not None
    if recorded.group(1) != unicodedata.unidata_version:
        pytest.skip(f"the tables are of Unicode {recorded.group(1)}, and this Python has another")
    assert text == unicode_tables.render()


@pytest.mark.parametrize("text", SAMPLES)
async def test_executable_agrees_with_the_normalization_of_python(text: str) -> None:
    """A text with no finding is in NFC, and a text with the result `no` is not in it."""
    request: dict[str, JSON] = {"text": text, "lexicon": {"base": {"schema": SCHEMA, "cls": {}}}}
    response: dict[str, Any] = await procs.call(BINARY, "doc_open", request, timeout=30)
    results = [
        finding["evidence"]["result"]
        for finding in response["findings"]
        if finding["check"] == "SRC-NFC"
    ]
    in_nfc = unicodedata.is_normalized("NFC", text)
    assert results in ([], ["no"], ["maybe"])
    assert in_nfc or results, "a text that is not in NFC has a finding"
    assert not in_nfc or results != ["no"], "the result `no` is only for such a text"
