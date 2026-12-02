"""The list of common English words, from the word lists of SCOWL.

`lexicon/common-words.txt` holds the forms that each reader knows. A word of a
draft that is not in the list needs a decision in the local lexicon. The list
is made from SCOWL (Spell Checking Oriented Word Lists) by Kevin Atkinson: the
lists of words, of capitalized words and of contractions up to the size 50,
for the spellings of each region. `lexicon/NOTICE.md` names the version, and `LICENSES/SCOWL.txt`
holds the copyright notices.

The repository does not hold SCOWL. To make the list again, give the directory
`final` of the SCOWL archive:

    uv run python -m tests.common_words /path/to/scowl/final

A line of the list is the key of a form, as the lexicon compares words: ASCII
letters in lower case. The tokenizer cuts the possessive ending from a word, so
the list has no form with this ending.
"""

import sys
from pathlib import Path

from tests.helpers import REPO

TARGET = REPO / "lexicon" / "common-words.txt"
"""The file of the list."""

SPELLINGS = ("english", "american", "british", "british_z", "canadian", "australian")
"""The spelling categories of SCOWL that the list takes: the words of each region."""

KINDS = ("words", "upper", "contractions")
"""The sub-categories that the list takes: words, capitalized words of a dictionary, and
words with an apostrophe such as `o'clock`."""

LARGEST = 50
"""The largest size of SCOWL that the list takes: the size of a medium dictionary."""

LOWER = str.maketrans({chr(code): chr(code + 32) for code in range(ord("A"), ord("Z") + 1)})
"""The ASCII capital letters, each with its small letter."""

POSSESSIVE = "'s"
"""The ending that the tokenizer cuts from a word."""


def sources(final: Path) -> list[Path]:
    """Return the files of SCOWL that the list takes, in the order of their names."""
    found = [
        path
        for path in final.iterdir()
        if path.suffix[1:].isdigit()
        and int(path.suffix[1:]) <= LARGEST
        and path.stem in {f"{spelling}-{kind}" for spelling in SPELLINGS for kind in KINDS}
    ]
    return sorted(found)


def build(final: Path) -> list[str]:
    """Return the keys of the common words, sorted and with no key twice.

    `final` is the directory `final` of SCOWL. Its files are in ISO 8859-1.
    """
    keys: set[str] = set()
    for path in sources(final):
        for line in path.read_text(encoding="iso-8859-1").splitlines():
            word = line.strip().translate(LOWER)
            if word and not word.endswith(POSSESSIVE):
                keys.add(word)
    return sorted(keys)


def main() -> None:
    """Write the list from the directory of SCOWL that the command line names."""
    TARGET.write_text("".join(f"{key}\n" for key in build(Path(sys.argv[1]))), encoding="utf-8")


if __name__ == "__main__":
    main()
