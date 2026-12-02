"""The list of common words: its generator, and the file of the repository."""

import re
from pathlib import Path

from tests import common_words
from tests.helpers import REPO

KEY = re.compile(r"[^A-Z\s]+")
"""The form of a line of the list: a key has no ASCII capital letter and no whitespace."""


def scowl(directory: Path, files: dict[str, str]) -> Path:
    """Write some files of SCOWL to a directory, in ISO 8859-1, and return the directory."""
    for name, text in files.items():
        (directory / name).write_bytes(text.encode("iso-8859-1"))
    return directory


def test_build_takes_the_words_of_each_region(tmp_path: Path) -> None:
    """The list has the words of three kinds and of six spellings, up to the size 50, as keys."""
    final = scowl(
        tmp_path,
        {
            "english-words.10": "the\nword\nword's\n",
            "english-words.50": "caf\u00e9\n",
            "english-words.55": "larger\n",
            "english-upper.35": "English\nMonday\n",
            "american-words.20": "color\n",
            "british-words.20": "colour\n",
            "british_z-words.35": "organize\n",
            "canadian-words.35": "centre\n",
            "australian-words.35": "organise\nthe\n",
            "english-contractions.35": "don't\n",
            "english-proper-names.50": "Zebedee\n",
            "variant_1-words.20": "judgement\n",
            "special-hacker.50": "grep\n",
            "README": "not a list\n",
        },
    )
    assert common_words.build(final) == [
        "caf\u00e9",
        "centre",
        "color",
        "colour",
        "don't",
        "english",
        "monday",
        "organise",
        "organize",
        "the",
        "word",
    ]
    assert [path.name for path in common_words.sources(final)] == [
        "american-words.20",
        "australian-words.35",
        "british-words.20",
        "british_z-words.35",
        "canadian-words.35",
        "english-contractions.35",
        "english-upper.35",
        "english-words.10",
        "english-words.50",
    ]


def test_main_writes_the_list(tmp_path: Path, monkeypatch: object) -> None:
    """The command writes one key on each line of the file of the list."""
    import pytest  # noqa: PLC0415

    assert isinstance(monkeypatch, pytest.MonkeyPatch)
    final = scowl(tmp_path, {"english-words.10": "b\nA\n"})
    target = tmp_path / "out.txt"
    monkeypatch.setattr(common_words, "TARGET", target)
    monkeypatch.setattr("sys.argv", ["common_words", str(final)])
    common_words.main()
    assert target.read_text(encoding="utf-8") == "a\nb\n"


def test_the_list_of_the_repository_is_a_sorted_list_of_keys() -> None:
    """Each line is one key, the keys are in order, and no key is in the list twice."""
    lines = common_words.TARGET.read_text(encoding="utf-8").splitlines()
    assert lines == sorted(set(lines))
    assert all(KEY.fullmatch(line) for line in lines)
    assert not any(line.endswith("'s") for line in lines)
    assert 60_000 < len(lines) < 80_000  # noqa: PLR2004


def test_the_list_has_the_common_words_and_not_the_terms_of_a_field() -> None:
    """The list has words of each spelling and common names, and no term of philosophy."""
    keys = set(common_words.TARGET.read_text(encoding="utf-8").splitlines())
    common = "the argument follows premise conclusion colour color organise organize english"
    assert set(common.split()) <= keys
    assert {"paragraphs", "argued", "caf\u00e9", "o'clock"} <= keys
    # SCOWL has no compound with a hyphen: the audit reads the parts of such a word.
    assert not any("-" in key for key in keys)
    terms = {"ontology", "epistemic", "supervenience", "deontic", "counterfactual", "baroco"}
    assert not terms & keys


def test_the_notices_of_the_list_are_in_the_repository() -> None:
    """The copyright notices of SCOWL are in `LICENSES`, and the notice of the lexicon names it."""
    notice = (REPO / "LICENSES" / "SCOWL.txt").read_text(encoding="utf-8")
    assert "Copyright 2000-2018 by Kevin Atkinson" in notice
    assert "Permission to use, copy, modify, distribute and sell these word" in notice
    about = (REPO / "lexicon" / "NOTICE.md").read_text(encoding="utf-8")
    assert "common-words.txt" in about
    assert "LICENSES/SCOWL.txt" in about
