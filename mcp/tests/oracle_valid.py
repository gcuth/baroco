"""An independent model of tier T4: the verdicts of the steps of a reading.

Tier T4 reads the steps of the argument map that the text presents as
necessary, and the forms of their propositions (the specification, section
11.6). `results_of` gives what the tier knows of each such step, with the
verdict procedure of `oracle_logic`. `faults_of` gives the findings of the
checks `LOG-INCONSISTENT` and `LOG-UNKNOWN`.
"""

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import Any

from tests import oracle_logic as logic
from tests import oracle_reading as reading

Json = dict[str, Any]

REPAIRS: dict[str, tuple[str, ...]] = {
    "LOG-INCONSISTENT": (
        "Find the premises that contradict each other, and remove one of them or state it again.",
        "If a form says more than its sentence says, correct the form with reading_put.",
    ),
    "LOG-UNKNOWN": (
        "If a proposition of the step has no form, give its form with reading_put.",
        (
            "If the step is too large for the checks, state the steps between its premises and "
            "its conclusion."
        ),
        (
            "If the text does not present the conclusion as necessary, give the step the mode "
            "defeasible."
        ),
    ),
}
"""The repairs of each check of tier T4."""

CHECKS = tuple(REPAIRS)
"""The checks of tier T4, in the order of the table of repairs."""


def form_of(source: Json, prop: str) -> logic.Form | None:
    """Return the form of a proposition of a reading, with the numbers of its symbols.

    A proposition with no form has none: the reading has no form of it, or the
    reader cannot state it in the language of the forms.
    """
    forms = reading.forms_of(source)
    record = forms["props"].get(prop)
    if record is None or record["form"] is None:
        return None
    try:
        return logic.indexed(forms["sig"], logic.parse(forms["sig"], record["form"]))
    except logic.FormFault:
        return None


@dataclass(frozen=True, slots=True)
class StepResult:
    """What tier T4 knows of a step that the text presents as necessary."""

    step: Json
    missing: tuple[str, ...]
    """The propositions of the step with no form, in the order of the step."""
    premises: tuple[logic.Form, ...]
    conclusion: logic.Form | None
    result: logic.Result | None
    """The result of the verdict procedure, for a step with a form of each proposition."""
    liberties: tuple[Any, ...]
    """The liberties of the forms of the step, in the order of the step, each one time."""


def results_of(runs: Mapping[str, Json], source: Json) -> list[StepResult]:
    """Return what tier T4 knows of each deductive step of a reading, in the order of the map."""
    forms = reading.forms_of(source)["props"]
    found: list[StepResult] = []
    for step in reading.map_of(source)["steps"]:
        if step["mode"] != "deductive":
            continue
        props = reading.unique([*step["prems"], step["concl"]])
        liberties = reading.unique(
            [item for prop in props for item in forms.get(prop, {}).get("liberties", [])]
        )
        missing = tuple(prop for prop in props if form_of(source, prop) is None)
        if missing:
            found.append(StepResult(step, missing, (), None, None, tuple(liberties)))
            continue
        premises = [form for prop in step["prems"] if (form := form_of(source, prop))]
        conclusion = form_of(source, step["concl"])
        assert conclusion is not None
        result = logic.result_of(runs, premises, conclusion)
        found.append(StepResult(step, (), tuple(premises), conclusion, result, tuple(liberties)))
    return found


def awaited(found: StepResult) -> tuple[list[logic.Form], logic.Form] | None:
    """Return the proof file that the result of a step waits for."""
    if found.result is None or found.conclusion is None:
        return None
    return logic.awaits(found.premises, found.conclusion, found.result)


def verdict_of(found: StepResult) -> str:
    """Return the name of the verdict of a step: `valid`, `invalid` or `unknown`."""
    name = found.result.verdict[0] if found.result else "unknown"
    return "valid" if name == "trivial" else name


def certificate_of(found: StepResult) -> str | None:
    """Return the name of the certificate of a verdict, if the step has a verdict."""
    verdict = found.result.verdict if found.result else ("unknown",)
    return {"valid": verdict[-1], "trivial": "trivial", "invalid": "model"}.get(verdict[0])


def stage_of(found: StepResult) -> str | None:
    """Return the name of the stage at which the procedure stopped with no verdict."""
    if found.result is None:
        return "unformalised"
    if found.result.verdict[0] != "unknown":
        return None
    reason: str = found.result.verdict[1][0]
    return {"modal": "unsupported", "pending": "pending", "unproved": "budget"}[reason]


def fields_of(found: StepResult) -> Json:
    """Return the fields of the record of a step that say what tier T4 knows of it."""
    fields: Json = {"verdict": verdict_of(found)}
    named = {
        "certificate": certificate_of(found),
        "stage": stage_of(found),
        "consistency": found.result.consistency[0] if found.result else None,
    }
    fields |= {name: value for name, value in named.items() if value is not None}
    return fields | {"liberties": list(found.liberties)}


def verdict_text(found: StepResult) -> str:
    """Return the verdict of a step as a part of a line of text, with what it rests on."""
    certificate, stage = certificate_of(found), stage_of(found)
    if certificate == "model" and found.result:
        things = found.result.verdict[1]["n"] + 1
        basis = f"countermodel with {things} thing{'' if things == 1 else 's'}"
    elif certificate:
        basis = {
            "table": "truth table",
            "script": "proof that Lean checked",
            "trivial": "inconsistent premises",
        }[certificate]
    else:
        basis = {
            "unformalised": "no form",
            "unsupported": "modal operator",
            "pending": "proof not run",
            "budget": "no proof",
        }[stage or ""]
    return f"{found.step['id']} {verdict_of(found)} ({basis})"


def proof_files(results: Sequence[StepResult]) -> list[str]:
    """Return the texts of the proof files that some results wait for, each one time."""
    waiting = [goal for found in results if (goal := awaited(found))]
    return reading.unique([logic.proof_file(*goal) for goal in waiting])


def verdict_lines(results: Sequence[StepResult]) -> list[str]:
    """Return the lines of a response of `check` about the verdicts of tier T4."""
    count = len(proof_files(results))
    listed = ", ".join(verdict_text(found) for found in results)
    return [
        f"Verdicts: {listed}."
        if results
        else "Verdicts: no step of the map has the mode deductive.",
        *([f"Proof files with no run: {count}."] if count else []),
    ]


def marker_of(obligations: Sequence[Json], step: Json) -> Json | None:
    """Return the obligation of the marker of a step, if the document has it."""
    return next((item for item in obligations if item["id"] == step["marker"]), None)


def place_of(
    text: reading.Text, obligations: Sequence[Json], source: Json, step: Json
) -> reading.Place | None:
    """Return the words of a step for a finding of the logic.

    They are the words of the marker of the step or, for a step with no
    marker, the last unit that expresses its conclusion, in the order of the
    text.
    """
    marker = marker_of(obligations, step)
    if marker:
        return reading.place_of(marker)
    units = [
        unit
        for para in text.order
        for unit in source["units"]
        if unit["para"] == para and step["concl"] in unit.get("props", [])
    ]
    return reading.place_of(units[-1]) if units else None


def and_list(names: Sequence[str]) -> str:
    """Return some names as a list in words: `a and b`, or `a, b and c`."""
    return " and ".join([", ".join(names[:-1]), names[-1]] if len(names) > 1 else names)


def named(props: Sequence[str]) -> str:
    """Return some propositions as a part of a sentence, such as `the propositions P1 and P2`."""
    return f"the proposition{'' if len(props) == 1 else 's'} {and_list(props)}"


def unknown_reason(source: Json, found: StepResult) -> tuple[str, Json] | None:
    """Return why a step has no verdict, as the end of a sentence, with the evidence for it."""
    if found.result is None:
        forms = reading.forms_of(source)["props"]
        stated = [prop for prop in found.missing if prop in forms and forms[prop]["form"] is None]
        absent = [prop for prop in found.missing if prop not in stated]
        parts = [
            *([f"the reading has no form of {named(absent)}"] if absent else []),
            *(
                [f"the reader cannot state {named(stated)} in the language of the forms"]
                if stated
                else []
            ),
        ]
        return " and ".join(parts), {"props": list(found.missing)}
    if found.result.verdict[0] != "unknown":
        return None
    reason = found.result.verdict[1]
    if reason[0] == "modal":
        props = [
            prop
            for prop in reading.unique([*found.step["prems"], found.step["concl"]])
            if (form := form_of(source, prop)) and logic.is_modal(form)
        ]
        text = (
            f"the form of {named(props)} has a modal operator, and this build has no check for "
            "a modal step"
        )
        return text, {"props": props}
    search = (
        f"no model with {logic.MAX_DOMAIN} things or less is a countermodel"
        if reason[1]
        else "the search for a countermodel used its budget"
    )
    if reason[0] == "pending":
        last = "Lean did not run the proof of the step"
    elif reason[2]:
        last = "the run of the proof used its time"
    else:
        last = "the tactic set found no proof of the step"
    return f"the truth table does not show that the step is valid, {search}, and {last}", {}


def faults_of(
    text: reading.Text,
    obligations: Sequence[Json],
    by_syntax: Mapping[str, str],
    source: Json,
    found: StepResult,
) -> list[reading.Fault]:
    """Return the findings of the checks of tier T4 for the result of a step.

    `by_syntax` has the reader of the syntax annotation for each obligation
    that only an annotation raises: a finding at such a marker rests on this
    reader too.
    """
    step = found.step
    marker = marker_of(obligations, step)
    annotators = (by_syntax[marker["id"]],) if marker and marker["id"] in by_syntax else ()

    def fault(check: str, severity: str, message: str, evidence: Json) -> reading.Fault:
        return reading.Fault(
            check,
            severity,
            place_of(text, obligations, source, step),
            message,
            {"step": step["id"]} | evidence,
            REPAIRS[check][0],
            annotators,
            REPAIRS[check],
        )

    faults: list[reading.Fault] = []
    if found.result and found.result.consistency[0] == "inconsistent":
        premises = reading.unique(step["prems"])
        one = len(premises) == 1
        message = (
            f"The premise{'' if one else 's'} {and_list(premises)} of the step {step['id']} "
            f"{'is' if one else 'are'} inconsistent: no situation makes "
            f"{'it' if one else 'each of them'} true. So the step is valid for a trivial reason, "
            "and it gives no support to its conclusion."
        )
        evidence = {"props": premises, "by": found.result.consistency[1]}
        faults.append(fault("LOG-INCONSISTENT", "error", message, evidence))
    unknown = unknown_reason(source, found)
    if unknown:
        reason, evidence = unknown
        message = f"The step {step['id']} has no verdict: {reason}."
        faults.append(fault("LOG-UNKNOWN", "note", message, {"stage": stage_of(found)} | evidence))
    return faults
