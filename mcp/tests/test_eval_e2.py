"""The evaluation set E2 and its script, `eval/e2.py`.

The set has short arguments with a known status. These tests make sure of the
set (its size, its classes and its balance), of the script, and of the two
conditions that the specification gives for the set: the checks of tier T4
give no wrong verdict, and they give a verdict to 0.7 of the arguments or more
(sections 17.2 and 17.3). The test of the conditions runs Lean on the proof
files of the valid arguments.
"""

import json
from pathlib import Path
from typing import Any

import e2
import pytest

from tests.helpers import BINARY, settings

pytestmark = pytest.mark.anyio

Json = dict[str, Any]


def small_corpus(directory: Path, names: tuple[str, ...] = ("p01", "m12")) -> Path:
    """Return a corpus with some arguments of the set."""
    directory.mkdir()
    records = json.loads((e2.CORPUS / e2.ARGUMENTS).read_text(encoding="utf-8"))
    kept = [record for record in records if record["id"] in names]
    (directory / e2.ARGUMENTS).write_text(json.dumps(kept), encoding="utf-8")
    return directory


def result(name: str, status: str, verdict: str, basis: str, kind: str = "monadic") -> Json:
    """Return what tier T4 knows of an argument, as the script has it."""
    return {"item": name, "class": kind, "status": status, "verdict": verdict, "basis": basis}


# ---------------------------------------------------------------- the set


def test_the_set_has_sixty_arguments_or_more_and_one_half_of_them_are_valid() -> None:
    """The set has no fault: its size, its balance and its classes are those of section 17.2."""
    items = e2.load(e2.CORPUS)
    assert e2.faults(items) == []
    assert len(items) >= e2.SMALLEST
    valid = [item for item in items if item.status == "valid"]
    assert abs(len(valid) / len(items) - 0.5) <= e2.BALANCE
    for kind in e2.CLASSES:
        of_class = [item for item in items if item.kind == kind]
        assert len(of_class) >= e2.SMALLEST // len(e2.CLASSES)
        assert {item.status for item in of_class} == set(e2.STATUSES)


def test_the_class_of_an_argument_is_the_class_of_its_forms() -> None:
    """A relation or an identity makes an argument relational.

    A predicate of one argument makes an argument monadic, and an argument with
    neither is propositional.
    """
    items = {item.name: item for item in e2.load(e2.CORPUS)}
    assert all(e2.class_of(item) == item.kind for item in items.values())
    # The argument of the two names of one planet has no relation: its identity makes it
    # relational.
    assert e2.class_of(items["r06"]) == "relational"
    assert "=" in items["r06"].premises[0]


def test_each_argument_has_a_sentence_for_each_premise_and_for_its_conclusion() -> None:
    """The text of an argument has its premises in order, and then its conclusion."""
    for item in e2.load(e2.CORPUS):
        sentences = [part for part in item.text.split(". ") if part]
        assert len(sentences) == len(item.premises) + 1, item.name
        assert sentences[-1].startswith("So "), item.name
        assert item.text.endswith("."), item.name


def test_the_faults_of_a_set_name_what_is_missing(tmp_path: Path) -> None:
    """A set that is too small, with no balance or with a wrong class has faults."""
    items = e2.load(small_corpus(tmp_path / "corpus", ("p01", "p02", "m01")))
    assert e2.faults(items) == [
        "The set has 3 arguments: it needs 60 or more.",
        "The set has 3 valid arguments of 3: it needs about one half.",
        "The set has no invalid argument of the class propositional.",
        "The set has no invalid argument of the class monadic.",
        "The set has no valid argument of the class relational.",
        "The set has no invalid argument of the class relational.",
    ]
    first = items[0]
    wrong = [
        e2.Item("p01", "monadic", "valid", "", first.text, first.signature, first.premises, "Wet"),
        e2.Item("p01", "logic", "true", "", first.text, first.signature, (), "Wet"),
    ]
    assert e2.faults(wrong)[:6] == [
        "The name p01 is the name of more than one argument.",
        "The set has 2 arguments: it needs 60 or more.",
        "The argument p01 has the class monadic, and its forms are propositional.",
        "The argument p01 has the status 'true'.",
        "The argument p01 has the class 'logic'.",
        "The argument p01 has no premise.",
    ]


def test_a_file_that_is_no_list_of_arguments_stops_the_load(tmp_path: Path) -> None:
    """The load names a set with no file, and a file with a record that has no status."""
    with pytest.raises(e2.SetError, match="has no file"):
        e2.load(tmp_path)
    (tmp_path / e2.ARGUMENTS).write_text('[{"id": "p01"}]', encoding="utf-8")
    with pytest.raises(e2.SetError, match="is not a list of arguments"):
        e2.load(tmp_path)


def test_check_prints_the_size_of_the_set(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """The command `check` reads the set and says what it has, or it prints the faults."""
    assert e2.main(["check"]) == 0
    assert capsys.readouterr().out == (
        "E2: 62 arguments, 32 valid and 30 invalid. By class: propositional 20; monadic 21; "
        "relational 21.\n"
    )
    assert e2.main(["check", "--corpus", str(small_corpus(tmp_path / "corpus"))]) == 1
    assert capsys.readouterr().out.startswith("The set has 2 arguments: it needs 60 or more.\n")
    assert e2.main(["check", "--corpus", str(tmp_path)]) == 1
    assert "has no file" in capsys.readouterr().out


# ---------------------------------------------------------------- the reading


def test_the_reading_of_an_argument_has_a_unit_for_each_sentence() -> None:
    """The reading has one step from the premises to the conclusion, and the forms of the set."""
    (item,) = [item for item in e2.load(e2.CORPUS) if item.name == "m06"]
    sentences = [{"para": "p01", "span": [start, start + 5]} for start in (0, 5, 10)]
    reading = e2.reading_of(item, sentences)
    assert [(unit["id"], unit["span"], unit["props"]) for unit in reading["units"]] == [
        ("u1", [0, 5], ["P1"]),
        ("u2", [5, 10], ["P2"]),
        ("u3", [10, 15], ["C"]),
    ]
    (step,) = reading["map"]["steps"]
    assert (step["prems"], step["concl"], step["mode"]) == (["P1", "P2"], "C", "deductive")
    forms = reading["forms"]["props"]
    assert forms["P2"] == {
        "form": "Human(socrates)",
        "lex": [{"sym": "Human", "implicit": True}, {"sym": "socrates", "implicit": True}],
    }
    # A variable is no symbol of the signature.
    assert [entry["sym"] for entry in forms["P1"]["lex"]] == ["Human", "Mortal"]
    with pytest.raises(e2.SetError, match="has 2 sentences"):
        e2.reading_of(item, sentences[:2])


# ---------------------------------------------------------------- the measures


def test_the_measures_count_the_verdicts_and_the_proofs() -> None:
    """The summary has the share with a verdict, the wrong verdicts and the proofs."""
    results = [
        result("p01", "valid", "valid", "table", "propositional"),
        result("p02", "invalid", "invalid", "model", "propositional"),
        result("m01", "valid", "valid", "script"),
        result("m02", "valid", "unknown", "budget"),
        result("m03", "invalid", "valid", "script"),
        result("r01", "invalid", "unknown", "budget", "relational"),
    ]
    assert e2.summary(results) == {
        "items": 6,
        "valid": 3,
        "decided": 4,
        "wrong": ["m03"],
        "undecided": [("m02", "budget"), ("r01", "budget")],
        "classes": {"propositional": (2, 2), "monadic": (2, 3), "relational": (0, 1)},
        "needed": 2,
        "proved": 1,
    }
    assert e2.render(results).splitlines() == [
        "E2: 6 arguments, 3 valid and 3 invalid.",
        "With a verdict: 4 of 6 (0.67). The threshold of milestone M5 is 0.70: not met.",
        "By class: propositional 2 of 2 (1.00); monadic 2 of 3 (0.67); relational 0 of 1 (0.00).",
        "Wrong verdicts: 1 (m03).",
        (
            "Tactic set: a proof for 1 of 2 (0.50) of the valid arguments that the truth table "
            "does not show. Under 0.70, the specification asks for a tableau prover."
        ),
        "No verdict: m02 (budget), r01 (budget).",
    ]
    assert e2.render([]).splitlines()[1] == (
        "With a verdict: 0 of 0. The threshold of milestone M5 is 0.70: not met."
    )


async def test_the_checks_give_no_wrong_verdict_and_a_verdict_to_most_arguments(
    tmp_path: Path,
) -> None:
    """On the set, tier T4 gives no wrong verdict, and it meets the threshold of M5.

    A valid argument has the truth table or a proof that Lean checked as its
    certificate, and an invalid argument has a countermodel. The tactic set
    has a proof for 0.7 or more of the valid arguments that need one: under
    this share, the specification asks for a tableau prover.
    """
    results = await e2.measure(settings(BINARY, tmp_path), e2.CORPUS)
    found = e2.summary(results)
    assert found["wrong"] == []
    assert found["decided"] / found["items"] >= e2.THRESHOLD
    assert found["proved"] / found["needed"] >= e2.THRESHOLD
    for known in results:
        if known["verdict"] == "valid":
            assert known["basis"] in {"table", "script"}, known["item"]
        if known["verdict"] == "invalid":
            assert known["basis"] == "model", known["item"]
    # Each propositional argument has a verdict: the truth table or a countermodel with one
    # thing decides it.
    assert found["classes"]["propositional"] == (20, 20)
    # The argument that only an infinite situation refutes has no verdict.
    assert ("r20", "budget") in found["undecided"]


def test_the_command_measure_prints_the_measures(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """The command takes the directory of a workspace, and it prints the measures of a set."""
    corpus = small_corpus(tmp_path / "corpus")
    assert e2.main(["measure", str(tmp_path / "home"), "--corpus", str(corpus)]) == 0
    assert capsys.readouterr().out.splitlines() == [
        "E2: 2 arguments, 1 valid and 1 invalid.",
        "With a verdict: 2 of 2 (1.00). The threshold of milestone M5 is 0.70: met.",
        "By class: propositional 1 of 1 (1.00); monadic 1 of 1 (1.00); relational 0 of 0.",
        "Wrong verdicts: 0.",
        (
            "Tactic set: a proof for 0 of 0 of the valid arguments that the truth table does not "
            "show. Under 0.70, the specification asks for a tableau prover."
        ),
    ]
    # A text with one sentence less than the argument needs stops the measure.
    records = json.loads((corpus / e2.ARGUMENTS).read_text(encoding="utf-8"))
    records[0]["text"] = "It rains. So the street is wet."
    (corpus / e2.ARGUMENTS).write_text(json.dumps(records), encoding="utf-8")
    assert e2.main(["measure", str(tmp_path / "other"), "--corpus", str(corpus)]) == 1
    assert "has 2 sentences" in capsys.readouterr().out
