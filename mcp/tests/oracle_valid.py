"""An independent model of tier T4: the verdicts of the steps of a reading.

Tier T4 reads the steps of the argument map that the text presents as
necessary, and the forms of their propositions (the specification, section
11.6). `results_of` gives what the tier knows of each such step, with the
verdict procedure of `oracle_logic`. `faults_of` gives the findings of the
checks about one step, and `circle_faults` gives the findings for the valid
steps that form a circle.
"""

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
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
    "LOG-ALT": (
        "Say in the text which of the two things the sentence means.",
        (
            "If the sentence cannot have the other form, give the alternative the status remote "
            "with reading_put."
        ),
    ),
    "LOG-EQUIVOC": (
        (
            "If the word means two things, use two words in the text, or state the premise that "
            "connects the two things."
        ),
        (
            "If the word means one thing in the two places, give the two places one symbol with "
            "reading_put."
        ),
    ),
    "LOG-DRIFT": (
        "Say one thing in the two places: use the words of one place in the other place.",
        "If the text needs the stronger claim, argue for the stronger claim.",
        (
            "If the two places say one thing, give the two units one proposition, or correct a "
            "form, with reading_put."
        ),
    ),
    "LOG-ROUNDTRIP": (
        "Correct the form with reading_put, and review the new form.",
        "If the form says what the author means, change the words of the text.",
        "If the form makes a simplification on purpose, name it in the field liberties.",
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
    alternatives: tuple["Alternative", ...] = ()
    """For a step with a form of each proposition: the live alternatives of these forms, in
    the order of the step, each with the result of the step with it."""
    identified: tuple["Identified", ...] = ()
    """For a step that is not valid: each pair of symbols of its forms that the reading gives
    to one word in two places, with the result of the step if the two are one symbol."""
    frames: tuple[tuple[str, str], ...] = ()
    """For a modal step that the checks read: the name and the frame condition of each
    modality of its forms, in the order of the signature. They are the assumptions of the
    verdict."""
    signature: Json = field(default_factory=dict[str, Any])
    """The signature of the forms of the reading."""


def posed_result(
    signature: Json, runs: Mapping[str, Json], premises: Sequence[logic.Form], goal: logic.Form
) -> logic.Result:
    """Return what the checks know of a step with forms of a signature.

    A modal step goes to the verdict procedure as its first-order step.
    """
    return logic.result_of(runs, *logic.pose(signature, premises, goal))


def posed_awaits(
    signature: Json, premises: Sequence[logic.Form], goal: logic.Form, result: logic.Result
) -> tuple[list[logic.Form], logic.Form] | None:
    """Return the proof file that the result of a step with forms of a signature waits for."""
    return logic.awaits(*logic.pose(signature, premises, goal), result)


def frames_of(
    signature: Json, premises: Sequence[logic.Form], conclusion: logic.Form
) -> tuple[tuple[str, str], ...]:
    """Return the assumptions of the verdict of a step: the frame conditions of its modalities.

    A step that is no modal step that the checks read has none.
    """
    if not logic.is_modal_step(premises, conclusion):
        return ()
    used = {number for form in [conclusion, *premises] for number in logic.modalities_of(form)}
    declared: Json = signature.get("modals") or {}
    return tuple(
        (name, str(modality["frame"]))
        for index, (name, modality) in enumerate(declared.items())
        if index in used
    )


@dataclass(frozen=True, slots=True)
class Words:
    """What tier T4 reads of the words of a document."""

    lemmas: Mapping[str, Sequence[str | None]]
    """For each paragraph, the lemma of each word as a key, or `None` for a word that the
    tier does not read: a punctuation mark or, in a paragraph with a syntax annotation in
    force, a word of no open class."""
    readers: Mapping[str, str]
    """The reader of the syntax annotation in force for each paragraph that has one."""


LexWord = tuple[str, str, reading.Place]
"""A word of the lexical map of a symbol: the symbol, the lemma, and the place of the word."""


@dataclass(frozen=True, slots=True)
class Identified:
    """Two symbols of a step that the reading gives to one word in two places.

    It has what tier T4 knows of the step if the two are one symbol.
    """

    first: LexWord
    """The symbol that stays, with its word."""
    second: LexWord
    """The symbol that becomes the first symbol, with its word."""
    premises: tuple[logic.Form, ...]
    conclusion: logic.Form
    result: logic.Result
    readers: tuple[str, ...]
    """The readers of the syntax annotations that give the lemma of the two words."""


def lex_words(words: Words, source: Json, props: Sequence[str]) -> list[LexWord]:
    """Return the words of the lexical maps of some propositions, in the order of the maps."""
    forms = reading.forms_of(source)["props"]
    found: list[LexWord] = []
    for prop in props:
        for entry in forms.get(prop, {}).get("lex", []):
            lemmas = words.lemmas.get(entry.get("para", ""), [])
            start, stop = entry.get("span", (0, 0))
            for number in range(start, min(stop, len(lemmas))):
                lemma = lemmas[number]
                if lemma is not None:
                    found.append((entry["sym"], lemma, (entry["para"], number, number + 1)))
    return found


def shared_word(
    found: Sequence[LexWord], first: str, second: str
) -> tuple[LexWord, LexWord] | None:
    """Return a lemma that two symbols have in two places, as the two words, if there is one."""
    for one in found:
        for other in found:
            same = one[1] == other[1] and one[2] != other[2]
            if one[0] == first and other[0] == second and same:
                return one, other
    return None


def identified_of(
    runs: Mapping[str, Json],
    words: Words,
    source: Json,
    step: Json,
    forms: tuple[Sequence[logic.Form], logic.Form],
) -> tuple[Identified, ...]:
    """Return the pairs of symbols of a step that one word has, each with its result: step 7.

    The two symbols of a pair are two predicates with one number of
    arguments, or two constants. The first symbol is then in each place of
    the second one, and the step goes to the verdict procedure.
    """
    signature = reading.forms_of(source)["sig"]
    preds: dict[str, Json] = signature.get("preds") or {}
    consts: dict[str, Json] = signature.get("consts") or {}
    props = reading.unique([*step["prems"], step["concl"]])
    texts = [reading.forms_of(source)["props"][prop]["form"] for prop in props]
    symbols = reading.unique(
        [name for text in texts for name in logic.symbols_of(logic.parse(signature, text))]
    )
    in_map = lex_words(words, source, props)
    found: list[Identified] = []
    for index, first in enumerate(symbols):
        for second in symbols[index + 1 :]:
            pair = shared_word(in_map, first, second)
            if first in preds and second in preds:
                same_kind = preds[first]["arity"] == preds[second]["arity"]
                numbers = {list(preds).index(second): list(preds).index(first)}
                new_preds, new_consts = numbers, dict[int, int]()
            else:
                same_kind = first in consts and second in consts
                numbers = (
                    {list(consts).index(second): list(consts).index(first)} if same_kind else {}
                )
                new_preds, new_consts = dict[int, int](), numbers
            if pair is None or not same_kind:
                continue
            premises = tuple(
                dict.fromkeys(logic.renamed(form, new_preds, new_consts) for form in forms[0])
            )
            conclusion = logic.renamed(forms[1], new_preds, new_consts)
            by = tuple(words.readers[word[2][0]] for word in pair if word[2][0] in words.readers)
            result = posed_result(signature, runs, premises, conclusion)
            found.append(Identified(pair[0], pair[1], premises, conclusion, result, by))
    return tuple(found)


@dataclass(frozen=True, slots=True)
class Alternative:
    """A live alternative of the form of a proposition of a step.

    It has what tier T4 knows of the step if the proposition has this form
    and each other proposition has its first form.
    """

    prop: str
    number: int
    """The number of the alternative among those of its proposition, from 1."""
    text: str
    form: logic.Form
    premises: tuple[logic.Form, ...]
    conclusion: logic.Form
    result: logic.Result
    repeats: tuple[str, ...] = ()
    needs: tuple[tuple[str, tuple[logic.Form, ...], logic.Answer], ...] = ()
    """The answers of step 4, if the alternative makes valid a step that is not valid."""


def step_four(
    signature: Json,
    runs: Mapping[str, Json],
    step: Json,
    known: Mapping[str, logic.Form],
    conclusion: logic.Form,
) -> tuple[tuple[str, ...], tuple[tuple[str, tuple[logic.Form, ...], logic.Answer], ...]]:
    """Return the answers of step 4 for a valid step whose propositions have the forms `known`.

    The first result has the premises that the conclusion repeats. If it
    repeats none, the second result has what the checks know of the need for
    each premise.
    """
    names: list[str] = reading.unique(step["prems"])
    repeats = tuple(prop for prop in names if prop == step["concl"] or known[prop] == conclusion)
    needs: list[tuple[str, tuple[logic.Form, ...], logic.Answer]] = []
    for prop in [] if repeats else names:
        rest = tuple(known[other] for other in names if other != prop)
        need = logic.need_of(runs, *logic.pose(signature, rest, conclusion))
        needs.append((prop, rest, need))
    return repeats, tuple(needs)


def alternatives_of(
    runs: Mapping[str, Json],
    source: Json,
    step: Json,
    known: Mapping[str, logic.Form],
    *,
    deep: bool,
) -> tuple[Alternative, ...]:
    """Return the live alternatives of the forms of a step, each with its result: step 6.

    One proposition has its alternative, and each other proposition has its
    first form. `deep` says if the step is not valid with its first forms:
    then an alternative that makes it valid has the answers of step 4 too.
    """
    forms = reading.forms_of(source)
    names: list[str] = reading.unique(step["prems"])
    found: list[Alternative] = []
    for prop in reading.unique([*names, step["concl"]]):
        alts: list[Json] = forms["props"].get(prop, {}).get("alts", [])
        for number, alt in enumerate(alts, start=1):
            if alt["status"] != "live":
                continue
            form = logic.indexed(forms["sig"], logic.parse(forms["sig"], alt["form"]))
            with_alt = {**known, prop: form}
            premises = tuple(with_alt[name] for name in names)
            conclusion = with_alt[step["concl"]]
            result = posed_result(forms["sig"], runs, premises, conclusion)
            four = (
                step_four(forms["sig"], runs, step, with_alt, conclusion)
                if deep and result.verdict[0] == "valid"
                else ((), ())
            )
            found.append(
                Alternative(prop, number, alt["form"], form, premises, conclusion, result, *four)
            )
    return tuple(found)


def results_of(runs: Mapping[str, Json], words: Words, source: Json) -> list[StepResult]:
    """Return what tier T4 knows of each deductive step of a reading, in the order of the map.

    A premise that a step names two times is one premise. `words` gives the
    lemma of each word of the document.
    """
    forms = reading.forms_of(source)["props"]
    signature = reading.forms_of(source)["sig"]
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
        result = posed_result(signature, runs, premises, conclusion)
        valid = result.verdict[0] == "valid"
        repeats, needs = step_four(signature, runs, step, given, conclusion) if valid else ((), ())
        alternatives = alternatives_of(
            runs, source, step, given, deep=result.verdict[0] == "invalid"
        )
        identified = (
            identified_of(runs, words, source, step, (premises, conclusion))
            if result.verdict[0] == "invalid"
            else ()
        )
        bridges: list[tuple[str, logic.Form, logic.Result | None]] = []
        texts: list[str] = reading.forms_of(source).get("bridges", {}).get(step["id"], [])
        for text in texts if result.verdict[0] == "invalid" else []:
            bridge = logic.indexed(signature, logic.parse(signature, text))
            with_bridge = (
                None
                if is_step_itself(premises, conclusion, bridge)
                else posed_result(signature, runs, [*premises, bridge], conclusion)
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
                needs,
                tuple(bridges),
                alternatives,
                identified,
                frames_of(signature, premises, conclusion),
                signature,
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
    premises, each as the premises and the conclusion of the file. A file has
    the forms of a step as the checks read it for the signature of the
    reading.
    """
    if found.result is None or found.conclusion is None:
        return []
    signature = found.signature
    own = posed_awaits(signature, found.premises, found.conclusion, found.result)
    waiting = [
        logic.pose(signature, rest, found.conclusion)
        for _, rest, need in found.needs
        if need[0] == "unknown" and need[1][0] == "pending"
    ]
    for _, bridge, with_bridge in found.bridges:
        premises = [*found.premises, bridge]
        goal = with_bridge and posed_awaits(signature, premises, found.conclusion, with_bridge)
        waiting += [goal] if goal else []
    for alt in found.alternatives:
        goal = posed_awaits(signature, alt.premises, alt.conclusion, alt.result)
        waiting += [goal] if goal else []
        waiting += [
            logic.pose(signature, rest, alt.conclusion)
            for _, rest, need in alt.needs
            if need[0] == "unknown" and need[1][0] == "pending"
        ]
    for pair in found.identified:
        goal = posed_awaits(signature, pair.premises, pair.conclusion, pair.result)
        waiting += [goal] if goal else []
    return [*([own] if own else []), *waiting]


def idle_of(found: StepResult) -> list[str]:
    """Return the premises that the conclusion of a step does not need."""
    return [prop for prop, _, need in found.needs if need[0] == "idle"]


def verdict_name(verdict: logic.Answer) -> str:
    """Return the name of a verdict: `valid`, `invalid` or `unknown`."""
    name: str = verdict[0]
    return "valid" if name == "trivial" else name


def certificate_name(verdict: logic.Answer) -> str | None:
    """Return the name of the certificate of a verdict, or `None` for no verdict."""
    return {"valid": verdict[-1], "trivial": "trivial", "invalid": "model"}.get(verdict[0])


def stage_name(verdict: logic.Answer) -> str | None:
    """Return the name of the stage at which the procedure stopped with no verdict."""
    if verdict[0] != "unknown":
        return None
    reason: str = verdict[1][0]
    return {"modal": "unsupported", "pending": "pending", "unproved": "budget"}[reason]


def verdict_of(found: StepResult) -> str:
    """Return the name of the verdict of a step: `valid`, `invalid` or `unknown`."""
    return verdict_name(found.result.verdict) if found.result else "unknown"


def certificate_of(found: StepResult) -> str | None:
    """Return the name of the certificate of a verdict, if the step has a verdict."""
    return certificate_name(found.result.verdict) if found.result else None


def stage_of(found: StepResult) -> str | None:
    """Return the name of the stage at which the procedure stopped with no verdict."""
    return stage_name(found.result.verdict) if found.result else "unformalised"


def fields_of(found: StepResult) -> Json:
    """Return the fields of the record of a step that say what tier T4 knows of it."""
    fields: Json = {"verdict": verdict_of(found)}
    named = {
        "certificate": certificate_of(found),
        "stage": stage_of(found),
        "consistency": found.result.consistency[0] if found.result else None,
    }
    fields |= {name: value for name, value in named.items() if value is not None}
    if found.frames:
        fields["frames"] = dict(found.frames)
    if found.result and found.result.verdict[0] == "valid":
        fields["idle"] = idle_of(found)
    if found.alternatives:
        fields["alternatives"] = [
            {"prop": alt.prop, "alt": alt.number, "verdict": verdict_name(alt.result.verdict)}
            | {
                name: value
                for name, value in (
                    ("certificate", certificate_name(alt.result.verdict)),
                    ("stage", stage_name(alt.result.verdict)),
                )
                if value is not None
            }
            for alt in found.alternatives
        ]
    if found.identified:
        fields["identified"] = [
            {
                "symbols": [pair.first[0], pair.second[0]],
                "lemma": pair.first[1],
                "verdict": verdict_name(pair.result.verdict),
            }
            | {
                name: value
                for name, value in (
                    ("certificate", certificate_name(pair.result.verdict)),
                    ("stage", stage_name(pair.result.verdict)),
                )
                if value is not None
            }
            for pair in found.identified
        ]
    return fields | {"liberties": list(found.liberties)}


def verdict_text(found: StepResult) -> str:
    """Return the verdict of a step as a part of a line of text, with what it rests on."""
    certificate, stage = certificate_of(found), stage_of(found)
    if certificate == "model" and found.result:
        things = found.result.verdict[1]["n"] + 1
        thing = "world" if found.frames else "thing"
        basis = f"countermodel with {things} {thing}{'' if things == 1 else 's'}"
    elif certificate:
        basis = {
            "table": "truth table",
            "script": "proof that Lean checked",
            "trivial": "inconsistent premises",
        }[certificate]
    else:
        basis = {
            "unformalised": "no form",
            "unsupported": "modal operator with no check",
            "pending": "proof not run",
            "budget": "no proof",
        }[stage or ""]
    was = found.result.verdict[0] if found.result else "unknown"
    changes = "".join(
        f"; {alt.result.verdict[0]} with the alternative {alt.number} of {alt.prop}"
        for alt in found.alternatives
        if {was, alt.result.verdict[0]} == {"valid", "invalid"}
    )
    frames = "".join(f"; {name} as {frame}" for name, frame in found.frames)
    return f"{found.step['id']} {verdict_of(found)} ({basis}{frames}{changes})"


@dataclass(frozen=True, slots=True)
class Commitments:
    """What tier T4 knows of the commitments of the author of a reading."""

    claims: tuple[tuple[str, bool], ...]
    """The commitments to a proposition with a form: the proposition, and if the author takes
    it to be so."""
    forms: tuple[logic.Form, ...]
    """The forms of the commitments, each one time: a denial is the denial of the form."""
    consistency: logic.Answer
    """What the checks know of the consistency of the forms: step 2."""
    frames: tuple[tuple[str, str], ...] = ()
    """For forms with a modal operator that the checks read: the name and the frame condition
    of each modality of the forms. They are the assumptions of the answer."""
    posed: tuple[logic.Form, ...] = ()
    """The forms as the checks read them for the signature of the reading."""


def commitments_of(
    runs: Mapping[str, Json], source: Json, claims: Sequence[tuple[str, bool]]
) -> Commitments:
    """Return what tier T4 knows of the commitments `claims` of the author of a reading.

    Only a commitment to a proposition with a form is read. Modal forms with
    letters only are read for Kripke models, with the frame conditions of
    their modalities. A modal form with a term, an equality or a quantifier
    has no check in this build.
    """
    signature = reading.forms_of(source)["sig"]
    formal = [(claim, form_of(source, claim[0])) for claim in claims]
    kept = [(claim, form) for claim, form in formal if form is not None]
    forms = tuple(dict.fromkeys(form if claim[1] else ("not", form) for claim, form in kept))
    posed = tuple(logic.pose(signature, forms, logic.FALSE)[0])
    consistency = (
        ("unknown", ("modal",))
        if any(logic.is_modal(form) for form in posed)
        else logic.consistency_of(runs, posed, logic.MAX_DOMAIN, logic.BUDGET)
    )
    frames = frames_of(signature, forms, logic.FALSE)
    return Commitments(tuple(claim for claim, _ in kept), forms, consistency, frames, posed)


Clash = tuple[Sequence[tuple[str, bool]], str, Sequence[tuple[str, str]]]
"""Commitments that the logic refutes: each as its proposition and if the author takes it to
be so, the certificate (`table` or `script`), and the frame conditions that the answer
assumes."""


def clash_of(known: Commitments) -> Clash | None:
    """Return the commitments for the check of tier T3, if the logic refutes them."""
    name, basis = known.consistency
    return (known.claims, basis, known.frames) if name == "inconsistent" else None


def commitments_line(known: Commitments) -> str:
    """Return the line of a response of `check` about the commitments of the author."""
    if not known.claims:
        return "Commitments of the author: none with a form."
    name, basis = known.consistency
    frames = "".join(f"; {modality} as {frame}" for modality, frame in known.frames)
    if name == "consistent":
        things = basis["n"] + 1
        model = (
            f"Kripke model with {things} world{'' if things == 1 else 's'}{frames}"
            if known.frames
            else f"model with {things} thing{'' if things == 1 else 's'}"
        )
        said = f"consistent ({model})"
    elif name == "inconsistent":
        how = "truth table" if basis == "table" else "proof that Lean checked"
        said = f"inconsistent ({how}{frames})"
    elif basis[0] == "modal":
        said = "consistency unknown (modal operator with no check)"
    else:
        why = {"pending": "proof not run", "unproved": "no proof"}
        said = f"consistency unknown ({why[basis[0]]}{frames})"
    return f"Commitments of the author: {len(known.claims)} with a form; {said}."


def commitments_fields(known: Commitments) -> Json:
    """Return what tier T4 knows of the commitments of the author, for a response."""
    name, basis = known.consistency
    more: Json = {}
    if name == "inconsistent":
        more = {"by": basis}
    elif name == "unknown":
        more = {"stage": stage_name(known.consistency)}
    return (
        {
            "props": [prop for prop, polarity in known.claims if polarity],
            "denied": [prop for prop, polarity in known.claims if not polarity],
            "consistency": name,
        }
        | more
        | ({"frames": dict(known.frames)} if known.frames else {})
    )


def renderings_of(source: Json, units: Sequence[Json]) -> list[tuple[str, str, list[Json]]]:
    """Return each form of a reading in words, with the units of its proposition.

    `units` has the units of the reading in the order of the text. A
    rendering has the proposition, its form in controlled English, and the
    units that express it. The propositions are in the order of their first
    units, and a proposition that no unit expresses is after the other ones.
    """
    forms = reading.forms_of(source)
    stated = reading.unique([prop for unit in units for prop in unit.get("props", [])])
    props = [*stated, *(prop for prop in forms["props"] if prop not in stated)]
    found: list[tuple[str, str, list[Json]]] = []
    for prop in props:
        form = form_of(source, prop)
        if form is not None:
            expressing = [unit for unit in units if prop in unit.get("props", [])]
            found.append((prop, logic.say(forms["sig"], form), expressing))
    return found


Reviewed = tuple[str, str, Json, bool]
"""A review of a form of a reading: the reviewer, the proposition, the review, and whether
the review is for the form that the proposition has."""


def reviews_of(
    source: Json,
    renderings: Sequence[tuple[str, str, Sequence[Json]]],
    others: Sequence[Json],
) -> list[Reviewed]:
    """Return the reviews of the forms of a reading in the readings of the other readers.

    A review is current if the words that its reader read are the words of
    the form of its proposition.
    """
    name = source["reader"]["id"]
    words = {prop: say for prop, say, _ in renderings}
    found: list[Reviewed] = []
    for other in others:
        every: dict[str, dict[str, Json]] = other.get("reviews") or {}
        for prop, review in every.get(name, {}).items():
            found.append((other["reader"]["id"], prop, review, words.get(prop) == review["say"]))
    return found


ROUNDTRIP = {
    "more": "says more than its words",
    "less": "says less than its words",
    "different": "says another thing than its words",
}
"""What an answer of a review other than `same` says of a form, in a message."""


def roundtrip_faults(
    text: reading.Text, source: Json, reviews: Sequence[Reviewed]
) -> list[reading.Fault]:
    """Return the findings of `LOG-ROUNDTRIP`: a reviewer says that a form is not its words.

    There is a finding for each current review with an answer other than
    `same`, at the first unit that expresses the proposition.
    """
    faults: list[reading.Fault] = []
    for reviewer, prop, review, current in reviews:
        if not current or review["answer"] == "same":
            continue
        note = f' The reader says: "{review["note"]}"' if review.get("note") else ""
        message = (
            f"The form of {prop_text(source, prop)} {ROUNDTRIP[review['answer']]}, for the "
            f'reader {reviewer}. The form in words: "{review["say"]}".{note}'
        )
        evidence = {
            "prop": prop,
            "answer": review["answer"],
            "reviewer": reviewer,
            "say": review["say"],
        }
        faults.append(
            reading.Fault(
                "LOG-ROUNDTRIP",
                "warn",
                prop_place(text, source, prop),
                message,
                evidence,
                REPAIRS["LOG-ROUNDTRIP"][0],
                (reviewer,),
                REPAIRS["LOG-ROUNDTRIP"],
            )
        )
    return faults


@dataclass(frozen=True, slots=True)
class Drift:
    """A pair of units of a reading that are held to say one thing.

    It has what tier T4 knows of the two directions: the first unit entails
    the second one, and the second one entails the first one.
    """

    first: Json
    second: Json
    marked: bool
    """Whether the reading marks the second unit as a restatement of the first one."""
    readers: tuple[str, ...]
    """The other readers who give one proposition to the two places."""
    sides: tuple[tuple[logic.Form, ...], tuple[logic.Form, ...]]
    """The forms of the propositions of the first unit, and of the second one."""
    forward: logic.Result
    backward: logic.Result
    frames: tuple[tuple[str, str], ...] = ()
    """For forms with a modal operator that the checks read: the assumptions of the two
    results."""
    signature: Json = field(default_factory=dict[str, Any])
    """The signature of the forms of the reading."""


def conj_of(forms: Sequence[logic.Form]) -> logic.Form:
    """Return the forms of a list as one form: their conjunction."""
    if not forms:
        return ("not", logic.FALSE)
    return forms[0] if len(forms) == 1 else ("and", forms[0], conj_of(forms[1:]))


def relation_of(drift: Drift) -> str:
    """Return what the two directions say of the second unit of a pair."""
    names = (drift.forward.verdict[0], drift.backward.verdict[0])
    return {
        ("valid", "valid"): "same",
        ("invalid", "valid"): "stronger",
        ("valid", "invalid"): "weaker",
        ("invalid", "invalid"): "unrelated",
    }.get(names, "unknown")


def drift_pairs(
    source: Json, others: Sequence[tuple[str, Sequence[Json]]]
) -> dict[tuple[str, str], list[str | None]]:
    """Return the pairs of units of a reading that are held to say one thing.

    The result has, for the ids of the two units of a pair, who holds it: the
    name of another reader, or `None` for the reading itself. A pair that the
    reading marks comes first.
    """
    units = {unit["id"]: unit for unit in source["units"]}
    places = {reading.place_of(unit): unit for unit in reversed(source["units"])}
    pairs: dict[tuple[str, str], list[str | None]] = {}
    for answer in source.get("answers", {}).values():
        if answer.get("type") != "restatement" or answer.get("to") not in units:
            continue
        for item in answer["from"]:
            if isinstance(item, str) and item in units:
                pairs.setdefault((item, answer["to"]), []).append(None)
    for name, theirs in others:
        seen: list[tuple[str, str]] = []
        for prop in reading.unique([prop for unit in theirs for prop in unit.get("props", [])]):
            earliest, *later = [unit for unit in theirs if prop in unit.get("props", [])]
            for unit in later:
                one = places.get(reading.place_of(earliest))
                two = places.get(reading.place_of(unit))
                if one and two and (one["id"], two["id"]) not in seen:
                    seen.append((one["id"], two["id"]))
                    pairs.setdefault((one["id"], two["id"]), []).append(name)
    return pairs


def drifts_of(
    runs: Mapping[str, Json], source: Json, others: Sequence[tuple[str, Sequence[Json]]]
) -> list[Drift]:
    """Return what tier T4 knows of each pair of units that are held to say one thing.

    A pair is two units that the reading joins with the relation
    `restatement`, or the units at two places to which another reader gives
    one proposition. `others` has, for each other reader, the name and the
    units in the order of the text. A pair of units with the same
    propositions, or with a proposition that has no form, has no test.
    """
    units = {unit["id"]: unit for unit in source["units"]}
    signature = reading.forms_of(source)["sig"]
    found: list[Drift] = []
    for (one_id, two_id), sources in drift_pairs(source, others).items():
        sides = [reading.unique(units[name].get("props", [])) for name in (one_id, two_id)]
        forms = [[form_of(source, prop) for prop in props] for props in sides]
        if one_id == two_id or set(sides[0]) == set(sides[1]) or not all(sides):
            continue
        if any(form is None for side in forms for form in side):
            continue
        left, right = (tuple(form for form in side if form is not None) for side in forms)
        found.append(
            Drift(
                units[one_id],
                units[two_id],
                None in sources,
                tuple(name for name in sources if name is not None),
                (left, right),
                posed_result(signature, runs, left, conj_of(right)),
                posed_result(signature, runs, right, conj_of(left)),
                frames_of(signature, left, conj_of(right)),
                signature,
            )
        )
    return found


def drift_awaited(drift: Drift) -> list[tuple[list[logic.Form], logic.Form]]:
    """Return the proof files that a pair of units waits for."""
    first, second = drift.sides
    goals = [
        posed_awaits(drift.signature, first, conj_of(second), drift.forward),
        posed_awaits(drift.signature, second, conj_of(first), drift.backward),
    ]
    return [goal for goal in goals if goal]


def drift_text(drift: Drift) -> str:
    """Return what the forms say of a pair of units, as a part of a line of text."""
    first, second = drift.first["id"], drift.second["id"]
    return {
        "same": f"{second} says what {first} says",
        "stronger": f"{second} says more than {first}",
        "weaker": f"{second} says less than {first}",
        "unrelated": f"{second} and {first} say two things",
        "unknown": f"{second} and {first} have no answer",
    }[relation_of(drift)]


def restated_fields(drifts: Sequence[Drift]) -> list[Json]:
    """Return what tier T4 knows of the pairs of units, for a response."""
    return [
        {
            "units": [drift.first["id"], drift.second["id"]],
            "relation": relation_of(drift),
            "marked": drift.marked,
            "readers": list(drift.readers),
        }
        | ({"frames": dict(drift.frames)} if drift.frames else {})
        for drift in drifts
    ]


def frames_parts(frames: Sequence[tuple[str, str]]) -> tuple[list[str], Json]:
    """Return the assumptions of an answer about modal forms, as a sentence and as evidence.

    They are the frame conditions of the modalities of the forms. An answer
    about forms with no modal operator has no sentence and no evidence.
    """
    if not frames:
        return [], {}
    each = [f"{frame} for the modality {name}" for name, frame in frames]
    sentence = (
        f"The verdict assumes the frame condition {each[0]}."
        if len(each) == 1
        else f"The verdict assumes these frame conditions: {and_list(each)}."
    )
    return [sentence], {"frames": [f"{name} {frame}" for name, frame in frames]}


def drift_faults(source: Json, drifts: Sequence[Drift]) -> list[reading.Fault]:
    """Return the findings of `LOG-DRIFT`: the second unit of a pair says another thing.

    The finding is at the second unit, with a situation for each direction
    that fails.
    """
    signature = reading.forms_of(source)["sig"]
    faults: list[reading.Fault] = []
    for drift in drifts:
        relation = relation_of(drift)
        if relation in {"same", "unknown"}:
            continue
        first, second = drift.first, drift.second
        names = [and_list(reading.unique(unit["props"])) for unit in (first, second)]
        texts = [
            and_list([prop_text(source, prop) for prop in reading.unique(unit["props"])])
            for unit in (first, second)
        ]
        marked = f"The reading gives the unit {second['id']} as a restatement of the unit "
        why = [marked + first["id"]] if drift.marked else []
        if drift.readers:
            who = (
                f"reader {drift.readers[0]} gives"
                if len(drift.readers) == 1
                else f"readers {and_list(drift.readers)} give"
            )
            why.append(
                f"the {who} one proposition to the two units"
                if drift.marked
                else f"The {who} one proposition to the units {first['id']} and {second['id']}"
            )
        said = {
            "stronger": (
                f"the unit {second['id']} says more: {texts[1]} entails {texts[0]}, and "
                f"{names[0]} does not entail {names[1]}."
            ),
            "weaker": (
                f"the unit {second['id']} says less: {texts[0]} entails {texts[1]}, and "
                f"{names[1]} does not entail {names[0]}."
            ),
            "unrelated": (
                f"the two units say two things: {texts[0]} does not entail {texts[1]}, and "
                f"{names[1]} does not entail {names[0]}."
            ),
        }[relation]
        parts = [f"{', '.join(why)}, and with the forms of the reading {said}"]
        for result, true, false in (
            (drift.forward, names[0], names[1]),
            (drift.backward, names[1], names[0]),
        ):
            if result.verdict[0] == "invalid":
                start = "In one situation" if len(parts) == 1 else "In another situation"
                parts.append(f"{start}, {true} is true and {false} is false.")
                say = logic.say_kripke if drift.frames else logic.say_model
                parts.append(" ".join(say(signature, result.verdict[1])))
        assumed, named = frames_parts(drift.frames)
        parts += assumed
        evidence = {
            "units": [first["id"], second["id"]],
            "relation": relation,
            "marked": "yes" if drift.marked else "no",
            "readers": list(drift.readers),
        } | named
        faults.append(
            reading.Fault(
                "LOG-DRIFT",
                "warn",
                reading.place_of(second),
                " ".join(parts),
                evidence,
                REPAIRS["LOG-DRIFT"][0],
                tuple(sorted(set(drift.readers))),
                REPAIRS["LOG-DRIFT"],
            )
        )
    return faults


def proof_files(
    results: Sequence[StepResult], commitments: Commitments | None, drifts: Sequence[Drift]
) -> list[str]:
    """Return the texts of the proof files that some answers wait for, each one time.

    The files are those of the steps, the file that says that the commitments
    of the author are inconsistent, and those of the pairs of units that are
    held to say one thing. With no commitments, the files are for the steps
    and the pairs only.
    """
    waiting = [goal for found in results for goal in awaited(found)]
    if commitments is not None:
        name, basis = commitments.consistency
        if name == "unknown" and basis[0] == "pending":
            waiting.append((list(commitments.posed), logic.FALSE))
    waiting += [goal for drift in drifts for goal in drift_awaited(drift)]
    return reading.unique([logic.proof_file(*goal) for goal in waiting])


def verdict_lines(
    results: Sequence[StepResult], commitments: Commitments, drifts: Sequence[Drift]
) -> list[str]:
    """Return the lines of a response of `check` about what tier T4 knows of a reading."""
    count = len(proof_files(results, commitments, drifts))
    listed = ", ".join(verdict_text(found) for found in results)
    return [
        f"Verdicts: {listed}."
        if results
        else "Verdicts: no step of the map has the mode deductive.",
        commitments_line(commitments),
        *([f"Restatements: {'; '.join(drift_text(drift) for drift in drifts)}."] if drifts else []),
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
    say = logic.say_kripke if found.frames else logic.say_model
    situation = " ".join(say(reading.forms_of(source)["sig"], model))
    where = "in one world of one situation" if found.frames else "in one situation"
    if not premises:
        start = (
            f"The conclusion {conclusion} of the step {step['id']} is false {where}, "
            "and the step has no premise."
        )
    elif len(premises) == 1:
        start = (
            f"The conclusion {conclusion} of the step {step['id']} does not follow from its "
            f"premise {prop_text(source, premises[0])}: {where}, the premise is true "
            "and the conclusion is false."
        )
    else:
        start = (
            f"The conclusion {conclusion} of the step {step['id']} does not follow from its "
            f"premises {and_list([prop_text(source, prop) for prop in premises])}: {where}, "
            "each premise is true and the conclusion is false."
        )
    evidence = {
        "props": premises,
        "verdict": "invalid",
        "countermodel": situation,
        "liberties": [liberty_text(item) for item in found.liberties],
    }
    assumed, named = frames_parts(found.frames)
    evidence |= named
    for name, outcome in (("bridges", "closes"), ("trivial", "trivial")):
        texts = [bridge[0] for bridge in found.bridges if outcome_of(bridge) == outcome]
        evidence |= {name: texts} if texts else {}
    return " ".join([start, situation, *assumed, *bridge_sentences(source, found)]), evidence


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


Need = tuple[str, tuple[logic.Form, ...], logic.Answer]
"""What the checks know of the need for a premise: the premise, the forms of the other
premises, and the answer."""


def lead(step: Json, alt: Alternative | None) -> str:
    """Return the start of a sentence about a step, for its first forms or for an alternative."""
    if alt is None:
        return "The"
    return (
        f"On the reading that makes the step {step['id']} valid (the alternative {alt.number} "
        f"of {alt.prop}), the"
    )


def alt_evidence(alt: Alternative | None) -> Json:
    """Return the evidence that names the alternative of a finding about its forms."""
    return {"prop": alt.prop, "alt": alt.number} if alt else {}


def idle_parts(
    step: Json, needs: Sequence[Need], alt: Alternative | None = None
) -> tuple[str, Json] | None:
    """Return the message and the evidence of `LOG-IDLE` for the answers of step 4."""
    idle = [prop for prop, _, need in needs if need[0] == "idle"]
    if not idle:
        return None
    if len(needs) == 1:
        reason = "its conclusion is true in each situation."
    elif len(idle) == 1:
        reason = "its other premises entail its conclusion."
    else:
        reason = "for each of them, the other premises of the step entail its conclusion."
    name = "" if alt else f"{step['id']} "
    message = (
        f"{lead(step, alt)} step {name}does not need its premise{'' if len(idle) == 1 else 's'} "
        f"{and_list(idle)}: {reason}"
    )
    return message, {"props": idle} | alt_evidence(alt)


def repeat_parts(
    step: Json, repeats: Sequence[str], alt: Alternative | None = None
) -> tuple[str, Json] | None:
    """Return the message and the evidence of `LOG-CIRCULAR` for a conclusion that repeats."""
    if not repeats:
        return None
    repeated = list(repeats)
    one = len(repeated) == 1
    conclusion = f"{lead(step, alt)} conclusion {step['concl']}"
    conclusion += "" if alt else f" of the step {step['id']}"
    start = (
        f"{conclusion} is one of its premises."
        if step["concl"] in repeated
        else f"{conclusion} says what its premise{'' if one else 's'} {and_list(repeated)} "
        f"say{'s' if one else ''}: the {'two' if one else 'forms'} have one form."
    )
    message = (
        f"{start} The step is {'then ' if alt else ''}valid, and it gives no new support to its "
        "conclusion."
    )
    return message, {"props": repeated} | alt_evidence(alt)


def prop_place(text: reading.Text, source: Json, prop: str) -> reading.Place | None:
    """Return the words of a proposition: the first unit that expresses it, in text order."""
    units = [
        unit
        for para in text.order
        for unit in source["units"]
        if unit["para"] == para and prop in unit.get("props", [])
    ]
    return reading.place_of(units[0]) if units else None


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
            if (form := form_of(source, prop)) and not logic.is_modal_prop(form)
        ]
        text = (
            f"the step has a modal operator, and the form of {named(props)} has a term, an "
            "equality or a quantifier. This build has a check for a modal step with letters only"
        )
        return text, {"props": props}
    model = "Kripke model" if found.frames else "model"
    search = (
        f"no {model} with {logic.MAX_DOMAIN} {'worlds' if found.frames else 'things'} or less "
        "is a countermodel"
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


@dataclass(frozen=True, slots=True)
class Raw:
    """A finding about a step, before it has its words and its readers."""

    check: str
    severity: str
    message: str
    evidence: Json
    at: str = "step"
    """Where the finding is: `step` for the words of the step, `conclusion` for the unit of
    its conclusion, or the id of a proposition for the first unit that expresses it."""
    place: reading.Place | None = None
    """The words of the finding, for a finding at words that `at` does not name."""
    readers: tuple[str, ...] = ()
    """The readers that the finding rests on, with the reader of the reading and the reader
    of the marker of the step."""


def equivoc_raw(text: reading.Text, found: StepResult) -> list[Raw]:
    """Return the findings of `LOG-EQUIVOC` for a step that is not valid: step 7.

    The step is valid with one symbol for two symbols that the reading gives
    to one word in two places. The finding is at the later of the two places.
    """
    step = found.step
    raw: list[Raw] = []
    for pair in found.identified:
        if pair.result.verdict[0] != "valid":
            continue
        (first, lemma, one), (second, _, other) = pair.first, pair.second
        at_one, at_other = (f"{place[0]} [{place[1]}, {place[2]})" for place in (one, other))
        message = (
            f"The step {step['id']} is not valid, and it is valid if the symbols {first} and "
            f"{second} are one symbol. The reading gives the two symbols to the word "
            f'"{lemma}": {first} at {at_one}, and {second} at {at_other}. So the step works '
            "only if the word means one thing in the two places, and the reading says that it "
            "does not."
        )
        evidence = {"symbols": [first, second], "lemma": lemma, "places": [at_one, at_other]}
        later = max(other, one, key=lambda place: (text.order.index(place[0]), place[1]))
        raw.append(Raw("LOG-EQUIVOC", "warn", message, evidence, place=later, readers=pair.readers))
    return raw


def step_four_raw(
    step: Json, needs: Sequence[Need], repeats: Sequence[str], alt: Alternative | None = None
) -> list[Raw]:
    """Return the findings of step 4 for a valid step, or for a step with an alternative."""
    idle, repeated = idle_parts(step, needs, alt), repeat_parts(step, repeats, alt)
    return [
        *([Raw("LOG-IDLE", "note", *idle)] if idle else []),
        *([Raw("LOG-CIRCULAR", "note", *repeated, at="conclusion")] if repeated else []),
    ]


def inconsistent_raw(found: StepResult) -> list[Raw]:
    """Return the finding of `LOG-INCONSISTENT` for a step with inconsistent premises."""
    if found.result is None or found.result.consistency[0] != "inconsistent":
        return []
    step = found.step
    premises = reading.unique(step["prems"])
    one = len(premises) == 1
    message = (
        f"The premise{'' if one else 's'} {and_list(premises)} of the step {step['id']} "
        f"{'is' if one else 'are'} inconsistent: no situation makes "
        f"{'it' if one else 'each of them'} true. So the step is valid for a trivial reason, "
        "and it gives no support to its conclusion."
    )
    assumed, named = frames_parts(found.frames)
    evidence = {"props": premises, "by": found.result.consistency[1]} | named
    return [Raw("LOG-INCONSISTENT", "error", " ".join([message, *assumed]), evidence)]


def alternative_raw(source: Json, found: StepResult) -> list[Raw]:
    """Return the findings of the live alternatives of the forms of a step: step 6.

    `LOG-ALT`: an alternative makes valid a step that is not valid, or it
    makes not valid a step that is valid. An alternative that makes the step
    valid has the findings of step 4 for its forms too.
    """
    step = found.step
    signature = reading.forms_of(source)["sig"]
    was = found.result.verdict[0] if found.result else "unknown"
    raw: list[Raw] = []
    for alt in found.alternatives:
        now: str = alt.result.verdict[0]
        if {was, now} != {"valid", "invalid"}:
            continue
        message = (
            f"The step {step['id']} is {'valid' if now == 'valid' else 'not valid'} if "
            f"{prop_text(source, alt.prop)} is read as its alternative {alt.number}: "
            f'"{logic.say(signature, alt.form)}". The reader gave this alternative as live.'
        )
        evidence = {"prop": alt.prop, "alt": alt.number, "form": alt.text, "verdict": now}
        raw.append(Raw("LOG-ALT", "warn", message, evidence, at=alt.prop))
        raw += step_four_raw(step, alt.needs, alt.repeats, alt)
    return raw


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
    own = place_of(text, obligations, source, step)
    gap = gap_of(source, found)
    unknown = unknown_reason(source, found)
    raw = [
        *inconsistent_raw(found),
        *step_four_raw(step, found.needs, found.repeats),
        *([Raw("LOG-GAP", "error", *gap)] if gap else []),
        *alternative_raw(source, found),
        *equivoc_raw(text, found),
    ]
    if unknown:
        message = f"The step {step['id']} has no verdict: {unknown[0]}."
        raw.append(Raw("LOG-UNKNOWN", "note", message, {"stage": stage_of(found)} | unknown[1]))
    places = {"step": own, "conclusion": conclusion_place(text, obligations, source, step)}
    return [
        reading.Fault(
            item.check,
            item.severity,
            item.place
            or (places[item.at] if item.at in places else prop_place(text, source, item.at) or own),
            item.message,
            {"step": step["id"]} | item.evidence,
            REPAIRS[item.check][0],
            tuple(sorted({*annotators, *item.readers})),
            REPAIRS[item.check],
        )
        for item in raw
    ]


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
