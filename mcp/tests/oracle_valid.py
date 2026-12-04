"""An independent model of tier T4: the verdicts of the steps of a reading.

Tier T4 reads the steps of the argument map that the text presents as
necessary, and the forms of their propositions (the specification, section
11.6). `results_of` gives what the tier knows of each such step, with the
verdict procedure of `oracle_logic`. `faults_of` gives the findings of the
checks about one step, and `circle_faults` gives the findings for the valid
steps that form a circle.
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
    "LOG-IDLE": (
        "Remove the premise from the step, or say what the step needs it for.",
        "If the conclusion needs the premise, correct the forms with reading_put.",
    ),
    "LOG-CIRCULAR": (
        "Give a reason for the conclusion that does not rest on the conclusion.",
        "If the sentence only says a premise again, do not present it as a conclusion.",
    ),
    "LOG-GAP": (
        "State the premise that the step needs, and give a reason for it.",
        "Remove the sign of the inference, and give another reason for the conclusion.",
        "If a form does not say what its sentence says, correct the form with reading_put.",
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
    repeats: tuple[str, ...] = ()
    """For a valid step: the premises that the conclusion repeats. Such a premise is the
    conclusion, or it has the form of the conclusion."""
    needs: tuple[tuple[str, tuple[logic.Form, ...], logic.Answer], ...] = ()
    """For a valid step whose conclusion repeats no premise: each premise, with the forms
    of the other premises and with what the checks know of the need for it."""
    bridges: tuple[tuple[str, logic.Form, logic.Result | None], ...] = ()
    """For a step that is not valid: each bridge premise of the reading, with its text, its
    form, and the result of the step with this premise. A bridge premise that is the step
    itself as a premise has no result."""


def results_of(runs: Mapping[str, Json], source: Json) -> list[StepResult]:
    """Return what tier T4 knows of each deductive step of a reading, in the order of the map.

    A premise that a step names two times is one premise.
    """
    forms = reading.forms_of(source)["props"]
    found: list[StepResult] = []
    for step in reading.map_of(source)["steps"]:
        if step["mode"] != "deductive":
            continue
        names: list[str] = reading.unique(step["prems"])
        props = reading.unique([*names, step["concl"]])
        liberties = tuple(
            reading.unique(
                [item for prop in props for item in forms.get(prop, {}).get("liberties", [])]
            )
        )
        known = {prop: form_of(source, prop) for prop in props}
        missing = tuple(prop for prop in props if known[prop] is None)
        conclusion = known[step["concl"]]
        if missing or conclusion is None:
            found.append(StepResult(step, missing, (), None, None, liberties))
            continue
        given = {prop: form for prop, form in known.items() if form is not None}
        premises = tuple(given[prop] for prop in names)
        result = logic.result_of(runs, premises, conclusion)
        repeats: tuple[str, ...] = ()
        needs: list[tuple[str, tuple[logic.Form, ...], logic.Answer]] = []
        if result.verdict[0] == "valid":
            repeats = tuple(
                prop for prop in names if prop == step["concl"] or known[prop] == conclusion
            )
            for prop in [] if repeats else names:
                rest = tuple(given[other] for other in names if other != prop)
                needs.append((prop, rest, logic.need_of(runs, rest, conclusion)))
        bridges: list[tuple[str, logic.Form, logic.Result | None]] = []
        signature = reading.forms_of(source)["sig"]
        texts: list[str] = reading.forms_of(source).get("bridges", {}).get(step["id"], [])
        for text in texts if result.verdict[0] == "invalid" else []:
            bridge = logic.indexed(signature, logic.parse(signature, text))
            with_bridge = (
                None
                if is_step_itself(premises, conclusion, bridge)
                else logic.result_of(runs, [*premises, bridge], conclusion)
            )
            bridges.append((text, bridge, with_bridge))
        found.append(
            StepResult(
                step,
                (),
                premises,
                conclusion,
                result,
                liberties,
                repeats,
                tuple(needs),
                tuple(bridges),
            )
        )
    return found


def conjuncts(form: logic.Form) -> list[logic.Form]:
    """Return the parts of a form that the connective `and` joins."""
    if form[0] != "and":
        return [form]
    return [part for side in form[1:] for part in conjuncts(side)]


def is_step_itself(
    premises: Sequence[logic.Form], conclusion: logic.Form, bridge: logic.Form
) -> bool:
    """Say whether a bridge premise is the step itself as a premise.

    Such a premise is the conclusion of the step, or the conditional from
    each premise of the step to its conclusion, with the premises in each
    order.
    """
    if bridge == conclusion:
        return True
    needed = {part for premise in premises for part in conjuncts(premise)}
    return (
        bridge[0] == "imp"
        and bridge[2] == conclusion
        and bool(needed)
        and set(conjuncts(bridge[1])) == needed
    )


def outcome_of(bridge: tuple[str, logic.Form, logic.Result | None]) -> str:
    """Return what a bridge premise does to the gap of its step.

    `closes`: with it, the step is valid. `trivial`: it is the step itself as
    a premise. `clashes`: it is inconsistent with the premises of the step.
    `stays`: with it, the step is not valid. `unknown`: the checks do not
    know.
    """
    with_bridge = bridge[2]
    if with_bridge is None:
        return "trivial"
    names = {"valid": "closes", "trivial": "clashes", "invalid": "stays", "unknown": "unknown"}
    return names[with_bridge.verdict[0]]


def awaited(found: StepResult) -> list[tuple[list[logic.Form], logic.Form]]:
    """Return the proof files that the result of a step waits for.

    They are the file of the verdict, and the files of the answers about the
    premises, each as the premises and the conclusion of the file.
    """
    if found.result is None or found.conclusion is None:
        return []
    own = logic.awaits(found.premises, found.conclusion, found.result)
    waiting = [
        (list(rest), found.conclusion)
        for _, rest, need in found.needs
        if need[0] == "unknown" and need[1][0] == "pending"
    ]
    for _, bridge, with_bridge in found.bridges:
        premises = [*found.premises, bridge]
        goal = with_bridge and logic.awaits(premises, found.conclusion, with_bridge)
        waiting += [goal] if goal else []
    return [*([own] if own else []), *waiting]


def idle_of(found: StepResult) -> list[str]:
    """Return the premises that the conclusion of a step does not need."""
    return [prop for prop, _, need in found.needs if need[0] == "idle"]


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
    if found.result and found.result.verdict[0] == "valid":
        fields["idle"] = idle_of(found)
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
    waiting = [goal for found in results for goal in awaited(found)]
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


def conclusion_place(
    text: reading.Text, obligations: Sequence[Json], source: Json, step: Json
) -> reading.Place | None:
    """Return the words of the conclusion of a step: the last unit that expresses it.

    A step whose conclusion no unit expresses has the words of its marker.
    """
    return place_of(text, [], source, step) or place_of(text, obligations, source, step)


def and_list(names: Sequence[str]) -> str:
    """Return some names as a list in words: `a and b`, or `a, b and c`."""
    return " and ".join([", ".join(names[:-1]), names[-1]] if len(names) > 1 else names)


def named(props: Sequence[str]) -> str:
    """Return some propositions as a part of a sentence, such as `the propositions P1 and P2`."""
    return f"the proposition{'' if len(props) == 1 else 's'} {and_list(props)}"


def prop_text(source: Json, prop: str) -> str:
    """Return a proposition as text: its id and its gloss, or its id if the map has no gloss."""
    found: Json | None = reading.map_of(source)["props"].get(prop)
    return f'{prop} "{found["gloss"]}"' if found else prop


def liberty_text(liberty: str | Json) -> str:
    """Return a liberty as text for the evidence of a finding: its name, and its note."""
    return liberty if isinstance(liberty, str) else f"other: {liberty['other']}"


def gap_of(source: Json, found: StepResult) -> tuple[str, Json] | None:
    """Return the message and the evidence of `LOG-GAP` for a step that is not valid.

    The message has the countermodel in words: the things of a situation, its
    atomic facts, and what is true and false in it.
    """
    if found.result is None or found.result.verdict[0] != "invalid":
        return None
    step = found.step
    premises: list[str] = reading.unique(step["prems"])
    conclusion = prop_text(source, step["concl"])
    model: logic.Model = found.result.verdict[1]
    situation = " ".join(logic.say_model(reading.forms_of(source)["sig"], model))
    if not premises:
        start = (
            f"The conclusion {conclusion} of the step {step['id']} is false in one situation, "
            "and the step has no premise."
        )
    elif len(premises) == 1:
        start = (
            f"The conclusion {conclusion} of the step {step['id']} does not follow from its "
            f"premise {prop_text(source, premises[0])}: in one situation, the premise is true "
            "and the conclusion is false."
        )
    else:
        start = (
            f"The conclusion {conclusion} of the step {step['id']} does not follow from its "
            f"premises {and_list([prop_text(source, prop) for prop in premises])}: in one "
            "situation, each premise is true and the conclusion is false."
        )
    evidence = {
        "props": premises,
        "verdict": "invalid",
        "countermodel": situation,
        "liberties": [liberty_text(item) for item in found.liberties],
    }
    for name, outcome in (("bridges", "closes"), ("trivial", "trivial")):
        texts = [bridge[0] for bridge in found.bridges if outcome_of(bridge) == outcome]
        evidence |= {name: texts} if texts else {}
    return " ".join([start, situation, *bridge_sentences(source, found)]), evidence


def bridge_sentences(source: Json, found: StepResult) -> list[str]:
    """Return what the bridge premises of a reading do to the gap of a step, as sentences."""
    if not found.bridges:
        return []
    signature = reading.forms_of(source)["sig"]
    count = len(found.bridges)
    lines = [
        f"The reading proposes {count} bridge premise{'' if count == 1 else 's'} for the step."
    ]
    ends = {
        "closes": "closes the gap: with it, the step is valid.",
        "trivial": "is the step itself as a premise: it closes the gap for a trivial reason.",
        "clashes": "is inconsistent with the premises of the step.",
        "stays": "does not close the gap.",
    }
    for number, bridge in enumerate(found.bridges, start=1):
        said = f'ridge premise {number} ("{logic.say(signature, bridge[1])}")'
        outcome = outcome_of(bridge)
        lines.append(
            f"The checks do not know if b{said} closes the gap."
            if outcome == "unknown"
            else f"B{said} {ends[outcome]}"
        )
    return lines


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

    def fault(
        check: str, severity: str, message: str, evidence: Json, *, at_conclusion: bool = False
    ) -> reading.Fault:
        place = conclusion_place if at_conclusion else place_of
        return reading.Fault(
            check,
            severity,
            place(text, obligations, source, step),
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
    idle = idle_of(found)
    if idle:
        if len(found.needs) == 1:
            reason = "its conclusion is true in each situation."
        elif len(idle) == 1:
            reason = "its other premises entail its conclusion."
        else:
            reason = "for each of them, the other premises of the step entail its conclusion."
        message = (
            f"The step {step['id']} does not need its premise{'' if len(idle) == 1 else 's'} "
            f"{and_list(idle)}: {reason}"
        )
        faults.append(fault("LOG-IDLE", "note", message, {"props": idle}))
    if found.repeats:
        repeated = list(found.repeats)
        one = len(repeated) == 1
        start = (
            f"The conclusion {step['concl']} of the step {step['id']} is one of its premises."
            if step["concl"] in repeated
            else f"The conclusion {step['concl']} of the step {step['id']} says what its "
            f"premise{'' if one else 's'} {and_list(repeated)} say{'s' if one else ''}: the "
            f"{'two' if one else 'forms'} have one form."
        )
        message = f"{start} The step is valid, and it gives no new support to its conclusion."
        evidence = {"props": repeated}
        faults.append(fault("LOG-CIRCULAR", "note", message, evidence, at_conclusion=True))
    gap = gap_of(source, found)
    if gap:
        faults.append(fault("LOG-GAP", "error", *gap))
    unknown = unknown_reason(source, found)
    if unknown:
        reason, evidence = unknown
        message = f"The step {step['id']} has no verdict: {reason}."
        faults.append(fault("LOG-UNKNOWN", "note", message, {"stage": stage_of(found)} | evidence))
    return faults


def circles_of(uses: Mapping[str, Sequence[str]]) -> list[list[str]]:
    """Return the circles of a relation: each set of names that lead to each other.

    `uses` has, for a name, the names that it leads to in one move. The
    circles are in the order of the names, and each circle is in the result
    one time.
    """

    def reached(name: str) -> set[str]:
        found: set[str] = set()
        new = set(uses.get(name, ()))
        while new:
            found |= new
            new = {other for item in new for other in uses.get(item, ())} - found
        return found

    reach = {name: reached(name) for name in uses}
    found: list[list[str]] = []
    for name in uses:
        circle = [other for other in uses if other in reach[name] and name in reach[other]]
        if circle and circle[0] == name:
            found.append(circle)
    return found


def circle_faults(
    text: reading.Text,
    obligations: Sequence[Json],
    by_syntax: Mapping[str, str],
    source: Json,
    results: Sequence[StepResult],
) -> list[reading.Fault]:
    """Return the findings of `LOG-CIRCULAR` for the valid steps of a reading that form a circle.

    Each step of a circle has a premise that another step of the circle
    concludes. A circle has one finding, at the conclusion of its first step.
    """
    valid = [found.step for found in results if verdict_of(found) == "valid"]
    uses = {
        step["id"]: [
            other["id"]
            for other in valid
            if other["id"] != step["id"] and other["concl"] in step["prems"]
        ]
        for step in valid
    }
    faults: list[reading.Fault] = []
    for circle in circles_of(uses):
        step = next(item for item in valid if item["id"] == circle[0])
        marker = marker_of(obligations, step)
        annotators = (by_syntax[marker["id"]],) if marker and marker["id"] in by_syntax else ()
        message = (
            f"The steps {and_list(circle)} form a circle: each of them has a premise that "
            "another of them concludes. The steps are valid, and they give no support to their "
            "conclusions."
        )
        faults.append(
            reading.Fault(
                "LOG-CIRCULAR",
                "note",
                conclusion_place(text, obligations, source, step),
                message,
                {"step": step["id"], "steps": circle},
                REPAIRS["LOG-CIRCULAR"][0],
                annotators,
                REPAIRS["LOG-CIRCULAR"],
            )
        )
    return faults
