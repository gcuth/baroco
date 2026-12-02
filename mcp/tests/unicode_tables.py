"""The tables of the quick check for Unicode NFC, from the Unicode data of Python.

The Lean library has no Unicode tables of its own. This module derives the two
properties that the quick check of Unicode Standard Annex #15 reads, and writes
them as the Lean module `Baroco/Source/NfcData.lean`:

* the canonical combining class of each character that has a class other than 0;
* the characters with the value `No` and with the value `Maybe` of the
  property `NFC_Quick_Check`.

The Unicode version of the tables is that of the Python that runs the module.
Run `uv run python -m tests.unicode_tables` in the directory `mcp` to write the
file again.
"""

import sys
import unicodedata
from collections.abc import Iterable

from tests.helpers import REPO

TARGET = REPO / "Baroco" / "Source" / "NfcData.lean"
"""The Lean module that holds the tables."""

SURROGATES = range(0xD800, 0xE000)
"""The code points that are no characters."""

HANGUL_VOWELS = range(0x1161, 0x1176)
HANGUL_TRAILERS = range(0x11A8, 0x11C3)
"""The jamo that compose by a rule and not by a table: each can follow a syllable part."""

PER_LINE = 3
"""The number of ranges on one line of the Lean module."""

TIMES = "\u00d7"
"""The sign of a product type in Lean."""

Range = tuple[int, int, int]
"""The first code point of a range, its last code point, and the value of each of them."""


def code_points() -> list[int]:
    """Return each code point that is a character."""
    return [code for code in range(sys.maxunicode + 1) if code not in SURROGATES]


def ranges(values: Iterable[tuple[int, int]]) -> list[Range]:
    """Return the ranges of some code points with values, which are in order.

    Code points that follow each other and have one value make one range.
    """
    found: list[Range] = []
    for code, value in values:
        if found and found[-1][1] == code - 1 and found[-1][2] == value:
            found[-1] = (found[-1][0], code, value)
        else:
            found.append((code, code, value))
    return found


def combining_classes() -> list[Range]:
    """Return the ranges of the characters with a canonical combining class other than 0."""
    classes = ((code, unicodedata.combining(chr(code))) for code in code_points())
    return ranges((code, value) for code, value in classes if value)


def never() -> list[Range]:
    """Return the ranges of the characters that a text in NFC does not have.

    These are the characters with `NFC_Quick_Check=No`: the normalization of
    such a character, alone, is another text.
    """
    changed = (
        code for code in code_points() if unicodedata.normalize("NFC", chr(code)) != chr(code)
    )
    return ranges((code, 0) for code in changed)


def maybe() -> list[Range]:
    """Return the ranges of the characters that can combine with the character before them.

    These are the characters with `NFC_Quick_Check=Maybe`: the second
    character of each canonical decomposition in two characters that NFC
    composes again, and the Hangul jamo that follow the first part of a
    syllable.
    """
    second: set[int] = {*HANGUL_VOWELS, *HANGUL_TRAILERS}
    for code in code_points():
        mapping = unicodedata.decomposition(chr(code))
        parts = [] if mapping.startswith("<") else [chr(int(part, 16)) for part in mapping.split()]
        if len(parts) == 2 and unicodedata.normalize("NFC", "".join(parts)) == chr(code):  # noqa: PLR2004
            second.add(ord(parts[1]))
    return ranges((code, 0) for code in sorted(second))


def lean_list(items: list[str]) -> str:
    """Return a Lean list of some items, with a fixed number of items on each line."""
    lines = [", ".join(items[at : at + PER_LINE]) for at in range(0, len(items), PER_LINE)]
    return "[\n  " + ",\n  ".join(lines) + "]"


def render() -> str:
    """Return the text of the Lean module with the tables."""
    classes, no, possible = combining_classes(), never(), maybe()
    first = min(table[0][0] for table in (classes, no, possible))
    triples = [f"(0x{low:04X}, 0x{high:04X}, {value})" for low, high, value in classes]
    pairs = [[f"(0x{low:04X}, 0x{high:04X})" for low, high, _ in table] for table in (no, possible)]
    return f"""/-!
# Tables for the quick check of Unicode NFC

This module is generated: do not change it by hand. The module
`mcp/tests/unicode_tables.py` writes it from the Unicode data of Python. The
tables are from the Unicode Character Database, under the Unicode License V3
(`LICENSES/Unicode-3.0.txt`).

Each table is a list of ranges of code points, in order. A range has its first
code point and its last code point.
-/

namespace Baroco.Source.NfcData

/-- The version of Unicode of the tables. -/
def unicodeVersion : String := "{unicodedata.unidata_version}"

/-- The first code point that is in a table. Each character before it has the canonical
combining class 0 and the value `Yes` of `NFC_Quick_Check`. -/
def firstCodePoint : Nat := 0x{first:04X}

/-- The characters with a canonical combining class other than 0: for each range, also the
class. -/
def combiningClasses : List (Nat {TIMES} Nat {TIMES} Nat) := {lean_list(triples)}

/-- The characters that a text in NFC does not have: `NFC_Quick_Check=No`. -/
def never : List (Nat {TIMES} Nat) := {lean_list(pairs[0])}

/-- The characters that can combine with the character before them: `NFC_Quick_Check=Maybe`.
A text in NFC can have such a character. -/
def maybe : List (Nat {TIMES} Nat) := {lean_list(pairs[1])}

end Baroco.Source.NfcData
"""


def main() -> None:
    """Write the Lean module."""
    TARGET.write_text(render(), encoding="utf-8")


if __name__ == "__main__":
    main()
