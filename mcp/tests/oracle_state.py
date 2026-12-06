"""The state of a reader, derived a second time in plain Python.

The model works on the JSON form of a reading, as `oracle_reading` does: the
caller gives the paragraphs of the document in the order of the text and the
obligations of the document. The rules are those of the specification,
section 10.1.

A reader takes the units of a reading in the order of the text. After each
unit, the state has the terms that the text has defined, the chains that it
has introduced, the commitments with their grounds, the suppositions that
are open, the questions with no answer yet, the promises that the text has
not kept yet, and the objections with no reply of the author yet.
"""

from collections.abc import Callable, Collection, Mapping, Sequence
from dataclasses import dataclass, replace
from typing import Any

from tests import oracle_diff as compare
from tests import oracle_oblig as oblig
from tests import oracle_reading as reading

Json = dict[str, Any]

FIELDS = ("defined", "chains", "commits", "path", "questions", "promises", "objections")
"""The fields of a state, in the order of the specification."""

COMMITTING = ("assert", "concede", "exemplify", "quote", "define", "stipulate", "suppose")
"""The forces with which a unit commits its holder to what it says. A denial and a reported
view have their own rules, and each other force commits nobody."""

SIDES = {"yes": (True, "sourced"), "no": (False, "bare")}
"""For a reported view: the commitment of the author for each side that the author takes."""


def empty() -> Json:
    """Return the state of a reader before the first unit."""
    return {field: [] for field in FIELDS}


def text_order(text: reading.Text, unit: Json) -> tuple[int, int, int, str]:
    """Return the key of the order of the text: the paragraph, the first word, the longer unit.

    The paragraphs are in the order of the text, and not in the order of
    their numbers. A unit of no paragraph of the text is after each other
    unit. The id is the last part of the key.
    """
    order = list(text.order)
    rank = order.index(unit["para"]) if unit["para"] in order else len(order)
    return (rank, unit["span"][0], -unit["span"][1], unit["id"])


def body_of(subject: Json, key: str) -> Json:
    """Return the first body of the answer of a reading to an obligation.

    The result is empty if the reading has no answer, or if the answer says
    that the question does not apply.
    """
    answer: Json | None = subject["answers"].get(key)
    return {} if answer is None or "na" in answer else answer


def props_of(unit: Json) -> list[str]:
    """Return the propositions that a unit expresses, each by its id."""
    props: list[str] = unit.get("props") or []
    return props


def expressing(subject: Json, prop: str) -> list[Json]:
    """Return the units of a reading that express a proposition."""
    return [unit for unit in subject["units"] if prop in props_of(unit)]


def path_of(subject: Json, context: str) -> list[str]:
    """Return the suppositions of a context, the innermost first.

    They are the supposition that opened the context, the supposition of the
    context of that unit, and so on.
    """
    units = {item["id"]: item for item in subject["units"]}
    found: list[str] = []
    while context != "root" and context not in found:
        found.append(context)
        context = units[context]["ctx"] if context in units else "root"
    return found


def path_at(subject: Json, unit: Json) -> list[str]:
    """Return the suppositions that are open after a unit, the innermost first.

    They are the unit itself if it supposes, and the suppositions of its
    context.
    """
    own = [unit["id"]] if unit["force"] == "suppose" else []
    return [*own, *path_of(subject, unit["ctx"])]


def is_supposed(unit: Json) -> bool:
    """Say whether what a unit says is under a supposition."""
    return bool(unit["force"] == "suppose" or unit["ctx"] != "root")


def has_example(subject: Json, prop: str) -> bool:
    """Say whether a connective of the reading gives an example of a proposition.

    The relation `instance` goes from the examples to the general claim: its
    second side is a unit that expresses the proposition.
    """
    units = [unit["id"] for unit in expressing(subject, prop)]
    return any(
        answer.get("type") == "instance" and answer["to"] in units
        for answer in subject["answers"].values()
    )


def ground_of(subject: Json, unit: Json, prop: str) -> Json:
    """Return the ground of the commitment of a unit to a proposition that it expresses.

    The ground is the first of these that is the case: a supposition, a
    definition, a step with a premise that concludes the proposition,
    background, an example, and the word of the holder.
    """
    steps: list[Json] = reading.map_of(subject)["steps"]
    arguing = [step["id"] for step in steps if step["concl"] == prop and step["prems"]]
    if is_supposed(unit):
        return {"ground": "supposed"}
    if unit["force"] in {"define", "stipulate"}:
        return {"ground": "defined"}
    if arguing:
        return {"ground": "argued", "step": arguing[0]}
    if unit["holder"] == "common":
        return {"ground": "background"}
    return {"ground": "exemplified" if has_example(subject, prop) else "bare"}


def commits_of(subject: Json, unit: Json) -> list[Json]:
    """Return the commitments that a unit makes, for each proposition that it expresses."""
    found: list[Json] = []
    for prop in props_of(unit):
        own = {"holder": unit["holder"], "prop": prop}
        last = {"unit": unit["id"]}
        if unit["force"] in COMMITTING:
            found.append(own | {"polarity": True} | ground_of(subject, unit, prop) | last)
        elif unit["force"] == "deny":
            ground = "supposed" if is_supposed(unit) else "bare"
            found.append(own | {"polarity": False, "ground": ground} | last)
        elif unit["force"] == "report":
            found.append(own | {"polarity": True} | ground_of(subject, unit, prop) | last)
            if unit.get("endorse") in SIDES:
                polarity, ground = SIDES[unit["endorse"]]
                ground = "supposed" if is_supposed(unit) else ground
                author = {"holder": "author", "prop": prop, "polarity": polarity}
                found.append(author | {"ground": ground} | last)
    return found


def attacks_from(subject: Json, unit: Json) -> list[tuple[Json, Json]]:
    """Return the attacks of the steps whose conclusion a unit expresses.

    Each item is an attack and the step that it attacks. An attack on a step
    that the map does not have is no item.
    """
    own = reading.map_of(subject)
    steps = {step["id"]: step for step in own["steps"]}
    props = props_of(unit)
    return [
        (attack, steps[attack["tgt"]])
        for step in own["steps"]
        if step["concl"] in props
        for attack in own["attacks"]
        if attack["src"] == step["id"] and attack["tgt"] in steps
    ]


def objections_of(subject: Json, unit: Json) -> list[Json]:
    """Return the objections that a unit of another holder than the author states.

    An objection is an attack of a step of the unit on a step whose
    conclusion the author expresses. It is against that conclusion, or
    against the premise that an attack that undermines names.
    """
    if unit["holder"] == "author":
        return []
    return [
        {
            "prop": (attack.get("on") if attack["how"] == "undermine" else None) or target["concl"],
            "unit": unit["id"],
        }
        for attack, target in attacks_from(subject, unit)
        if any(item["holder"] == "author" for item in expressing(subject, target["concl"]))
    ]


def replied_to(subject: Json, unit: Json) -> list[str]:
    """Return the units whose objections a unit of the author replies to.

    The author replies with an attack on the step of an objection, or with a
    concession of its conclusion.
    """
    if unit["holder"] != "author":
        return []
    props = [target["concl"] for _, target in attacks_from(subject, unit)]
    if unit["force"] == "concede":
        props += props_of(unit)
    return [item["id"] for prop in props for item in expressing(subject, prop)]


def owner_of(units: Sequence[Json], obligation: Json) -> str | None:
    """Return the unit of an obligation: the innermost unit that has its first word.

    `units` are in the order of the text, so the innermost unit is the last
    one that has the word. If no unit has the word, the unit of the
    obligation is the first unit that starts after the word in the same
    paragraph.
    """
    word = obligation["span"][0]
    own = [unit for unit in units if unit["para"] == obligation["para"]]
    inside = [unit["id"] for unit in own if unit["span"][0] <= word < unit["span"][1]]
    after = [unit["id"] for unit in own if word < unit["span"][0]]
    return inside[-1] if inside else after[0] if after else None


def opened(subject: Json, own: Sequence[Json], done: Sequence[str]) -> tuple[list[str], list[str]]:
    """Return the questions and the promises that a unit opens, each by the id of its obligation.

    `own` are the obligations of the unit, and `done` are the units before
    it. A real question is open if no earlier unit answers it. A promise is
    open if the reader found no delivery, or a delivery in a later unit. A
    rhetorical question and a promise that the text keeps in another place
    are not open.
    """
    questions: list[str] = []
    promises: list[str] = []
    for obligation in own:
        body = body_of(subject, obligation["id"])
        if obligation["kind"] == "QUEST" and body.get("type") == "open":
            if body["answer"] not in done:
                questions.append(obligation["id"])
        elif obligation["kind"] == "PROM" and body and body["delivered"] not in {"outside", *done}:
            promises.append(obligation["id"])
    return questions, promises


def closed(subject: Json, obligations: Sequence[Json], unit: Json) -> list[str]:
    """Return the questions that a unit answers and the promises that it delivers."""
    names = {"QUEST": "answer", "PROM": "delivered"}
    return [
        obligation["id"]
        for obligation in obligations
        if obligation["kind"] in names
        and body_of(subject, obligation["id"]).get(names[obligation["kind"]]) == unit["id"]
    ]


def defined_by(subject: Json, obligations: Sequence[Json], unit: Json) -> list[str]:
    """Return the terms that a unit defines: the reader names it as their definition."""
    return reading.unique(
        [
            obligation["term"]
            for obligation in obligations
            if obligation["kind"] == "TERM"
            and body_of(subject, obligation["id"]).get("type") == "defined"
            and body_of(subject, obligation["id"])["unit"] == unit["id"]
        ]
    )


def introduced_by(subject: Json, unit: Json) -> list[str]:
    """Return the chains with a mention whose first word is in a unit."""
    return [
        chain["id"]
        for chain in subject["chains"]
        if any(
            mention["para"] == unit["para"]
            and unit["span"][0] <= mention["span"][0] < unit["span"][1]
            for mention in chain["mentions"]
        )
    ]


def joined(known: Sequence[Any], new: Sequence[Any]) -> list[Any]:
    """Return a list with the new items that it does not have after its items."""
    return [*known, *(item for item in new if item not in known)]


def after(
    subject: Json,
    obligations: Sequence[Json],
    state: Json,
    unit: Json,
    started: tuple[list[str], list[str]],
) -> Json:
    """Return the state of a reader after a unit, from the state before it.

    `started` has the questions and the promises that the unit opens.
    """
    ended = closed(subject, obligations, unit)
    replied = replied_to(subject, unit)
    stated = joined(state["objections"], reading.unique(objections_of(subject, unit)))
    return {
        "defined": joined(state["defined"], defined_by(subject, obligations, unit)),
        "chains": joined(state["chains"], introduced_by(subject, unit)),
        "commits": [*state["commits"], *commits_of(subject, unit)],
        "path": path_at(subject, unit),
        "questions": [item for item in joined(state["questions"], started[0]) if item not in ended],
        "promises": [item for item in joined(state["promises"], started[1]) if item not in ended],
        "objections": [item for item in stated if item["unit"] not in replied],
    }


def trace(text: reading.Text, obligations: Sequence[Json], subject: Json) -> list[tuple[str, Json]]:
    """Return the state of a reader after each unit of a reading, in the order of the text."""
    units = sorted(subject["units"], key=lambda unit: text_order(text, unit))
    owners = {item["id"]: owner_of(units, item) for item in obligations}
    state = empty()
    found: list[tuple[str, Json]] = []
    for number, unit in enumerate(units):
        own = [item for item in obligations if owners[item["id"]] == unit["id"]]
        started = opened(subject, own, [item["id"] for item in units[:number]])
        state = after(subject, obligations, state, unit, started)
        found.append((unit["id"], state))
    return found


def difference(state: Json, other: Json) -> Json:
    """Return the items of each field of a state that the other state does not have."""
    return {field: [item for item in state[field] if item not in other[field]] for field in FIELDS}


# ---------------------------------------------------------------- a state as text

LIMIT = 30
"""The largest number of items of one list of a state that a text shows."""

NAMES = {
    "defined": "term",
    "chains": "chain",
    "commits": "commitment",
    "path": "supposition",
    "questions": "question",
    "promises": "promise",
    "objections": "objection",
}
"""The name of an item of each field, for the list of what a unit changed."""

TITLES = {
    "defined": "Defined terms",
    "chains": "Chains",
    "commits": "Commitments",
    "path": "Open suppositions",
    "questions": "Open questions",
    "promises": "Open promises",
    "objections": "Objections with no reply",
}
"""The title of the list of each field of a state."""


@dataclass(frozen=True, slots=True)
class View:
    """What the text of a state reads."""

    subject: Json
    """The reading."""
    obligations: Mapping[str, Json]
    """The obligations of the document, each by its id."""
    place_text: Callable[[reading.Place], str]
    """A place as text, with its words."""
    accepts: Sequence[str]
    """The sorts of ground that the profile accepts."""


def with_verdicts(state: Json, accepts: Sequence[str]) -> Json:
    """Return a state in which each commitment says whether the profile accepts its ground."""
    commits = [commit | {"accepted": commit["ground"] in accepts} for commit in state["commits"]]
    return state | {"commits": commits}


def prop_text(subject: Json, prop: str) -> str:
    """Return a proposition as text: its id and its gloss.

    A proposition that the map does not have has its id only.
    """
    found: Json | None = reading.map_of(subject)["props"].get(prop)
    return f'{prop} "{found["gloss"]}"' if found else prop


def commit_text(view: View, commit: Json) -> str:
    """Return a commitment as text: its unit, its holder, its proposition and its ground."""
    ground = f"argued by {commit['step']}" if commit["ground"] == "argued" else commit["ground"]
    verdict = "" if commit["ground"] in view.accepts else ", not accepted"
    denial = "" if commit["polarity"] else "not "
    said = prop_text(view.subject, commit["prop"])
    return f"{commit['unit']} {commit['holder']}: {denial}{said} ({ground}{verdict})"


def obligation_text(view: View, name: str) -> str:
    """Return a question or a promise as text: the id and the words of its obligation.

    A promise has what the text promises after them, if the reader said it.
    """
    obligation = view.obligations[name]
    gloss = str(body_of(view.subject, name).get("gloss") or "")
    return f"{name} {view.place_text(reading.place_of(obligation))}" + (
        f": {gloss}" if gloss else ""
    )


def texts_of(view: View, state: Json) -> dict[str, list[str]]:
    """Return each item of each field of a state as text."""
    chains = {chain["id"]: chain for chain in view.subject["chains"]}
    units = {unit["id"]: unit for unit in view.subject["units"]}
    return {
        "defined": list(state["defined"]),
        "chains": [f'{name} "{chains[name]["label"]}"' for name in state["chains"]],
        "commits": [commit_text(view, commit) for commit in state["commits"]],
        "path": [
            f"{name} {view.place_text(reading.place_of(units[name]))}" for name in state["path"]
        ],
        "questions": [obligation_text(view, name) for name in state["questions"]],
        "promises": [obligation_text(view, name) for name in state["promises"]],
        "objections": [
            f"to {prop_text(view.subject, item['prop'])} from {item['unit']}"
            for item in state["objections"]
        ],
    }


def listed(title: str, items: Sequence[str]) -> list[str]:
    """Return the lines of a list: its title with the number of its items, and its last items."""
    count = f"{len(items)}. The last {LIMIT}:" if len(items) > LIMIT else f"{len(items) or 'none'}."
    return [f"{title}: {count}", *(f"- {text}" for text in items[-LIMIT:])]


def change_lines(title: str, view: View, change: Json) -> list[str]:
    """Return the lines of what a unit added to a state, or of what it removed."""
    texts = texts_of(view, change)
    return listed(title, [f"{NAMES[field]} {text}" for field in FIELDS for text in texts[field]])


def state_lines(view: View, state: Json) -> list[str]:
    """Return the lines of a state: the list of each field."""
    texts = texts_of(view, state)
    return [line for field in FIELDS for line in listed(TITLES[field], texts[field])]


# ---------------------------------------------------------------- the checks of tier T3

REPAIRS: dict[str, tuple[str, ...]] = {
    "READ-TERM-UNDEF": (
        "Define the term before its first use.",
        "If the readers of the text know the term, add it to the background of the profile.",
    ),
    "READ-TERM-LATE": (
        "Move the definition before the first use of the term.",
        "Say at the first use that the definition comes later.",
    ),
    "READ-TERM-CIRC": (
        "Define one of the terms with words that the reader knows before the definition.",
    ),
    "READ-TERM-REDEF": ("Give the term one definition.", "Use a second term for the second sense."),
    "READ-REF-NONE": (
        "Name the thing before the word that refers to it.",
        "If the text names the thing after the word, give the answer the flag cataphoric.",
    ),
    "READ-PROM-UNPAID": (
        "Deliver what the text promises, or remove the promise.",
        "If another part of the work delivers it, say where.",
    ),
    "READ-BACK-MISSING": (
        "Say before these words what they point at, or remove the back reference.",
    ),
    "READ-QUEST-OPEN": (
        "Answer the question in the text.",
        "If the text does not answer the question, say so, or remove the question.",
    ),
    "READ-CLAIM-BARE": (
        "Give an argument, a source or an example for the claim.",
        "If the readers of the text accept the claim, say that the text takes it as given.",
    ),
    "READ-THESIS-NONE": ("State the thesis of the text in one sentence.",),
    "READ-ORPHAN": (
        "Say what the claim supports, or what supports it.",
        "If the argument does not need the claim, remove it.",
    ),
    "READ-INFER-UNMARKED": ('Signal the inference with a connective, such as "so" or "because".',),
    "READ-MARK-NOINFER": (
        "State the premises of the inference.",
        "If the word signals no inference here, use another word.",
    ),
    "READ-PREM-LATE": (
        "State the premise before the conclusion.",
        "Say at the conclusion that a reason comes later.",
    ),
    "READ-SUPP-OPEN": (
        (
            "State what follows from the supposition: the conditional that it supports, or the "
            "denial of the supposition."
        ),
        "If the argument does not need the supposition, remove it.",
    ),
    "READ-SUPP-LEAK": (
        "State the conditional that the supposition supports.",
        "Mark where the supposition ends.",
    ),
    "READ-OBJ-OPEN": (
        "Reply to the objection, or grant its point.",
        "If the text leaves the objection open, say so.",
    ),
    "READ-ATTR-UNCLEAR": (
        "Say if you hold the view, or reject it.",
        "Mark where the view of the other holder ends.",
    ),
    "READ-COMMIT-CLASH": (
        "Remove one of the claims that the finding names, or limit it.",
        "If two of the claims use a word in two senses, name the senses.",
        "If a form says more than its sentence says, correct the form with reading_put.",
    ),
    "READ-BACKGROUND": (
        (
            "Make sure that the readers of the text know each of these terms, or define the "
            "term before its first use."
        ),
    ),
    "ARG-SHAPE": (
        "Give each premise of the step the slot that it fills in the scheme of the step.",
        "Give a step with more than six premises as two steps or more.",
    ),
    "ARG-SLOT-OPEN": (
        "State the premise that the scheme needs.",
        "If the text states the premise, give it to the step with its slot.",
    ),
    "ARG-CQ": (
        "Answer the question in the text.",
        "If the text does not answer the question, limit the conclusion to what the step supports.",
    ),
    "ARG-THIN": (
        "Give more examples, or limit the general claim to the examples that the text gives.",
        "Show a premise that the text promises to show before the step that uses it.",
    ),
    "ARG-BARE": (
        "Give a source, an example or an argument for a premise of the argument.",
        "If the readers of the text accept the premises, say that the text takes them as given.",
    ),
    "ARG-STRICT-UNPROVED": (
        "If the conclusion is not necessary, present the step as probable.",
        (
            "If the conclusion is necessary, state each premise that it needs: a step that the "
            "checks of the logic prove is strict, and such an attack has no effect on it."
        ),
    ),
    "ARG-THESIS-OUT": (
        (
            "Support what the finding names: give a ground for the premise, reply to the attack "
            "on the step, or repair the step that is not valid."
        ),
        (
            "If the argument does not support the thesis, limit the thesis to what the argument "
            "supports."
        ),
        (
            "For a step that is not valid, call check with the tier T4: the finding LOG-GAP has "
            "the situation that refutes the step."
        ),
    ),
}
"""The repairs of each check of tier T3 (the specification, section 10.2)."""

CHECKS = tuple(REPAIRS)
"""The checks of tier T3."""


@dataclass(frozen=True, slots=True)
class Walk:
    """What the checks of the coherence of a text read: a reader goes through a reading."""

    text: reading.Text
    views: Mapping[str, oblig.Para]
    """What the obligations of each paragraph depend on: its words and its lemmas."""
    obligations: Sequence[Json]
    by_syntax: Mapping[str, str]
    """The obligations that rest on a syntax annotation: the id, and the reader."""
    annotators: Mapping[str, str]
    """The reader of the syntax annotation in force for each paragraph that has one."""
    technical: Collection[str]
    """The words with the register `technical`."""
    subject: Json
    """The reading."""
    profile: Json
    place_text: Callable[[reading.Place], str]
    steps: Sequence[tuple[Json, Json]]
    """The units in the order of the text, each with the state after it."""
    verdicts: Mapping[str, str]
    """The verdicts of the logic: `valid` or `invalid`, for the id of a step that has one."""
    clash: tuple[Sequence[tuple[str, bool]], str, Sequence[tuple[str, str]]] | None
    """The commitments of the author with a form, if the logic refutes them: each as its
    proposition and if the author takes it to be so, the certificate (`table` or `script`),
    and the frame conditions that the answer assumes for commitments with a modal form."""


def state_at(walk: Walk, place: reading.Place) -> Json:
    """Return the state of the reader at some words.

    It is the state after the last unit that starts at the first of these
    words, or before it.
    """
    order = list(walk.text.order)
    state = empty()
    for unit, after in walk.steps:
        if (order.index(place[0]), place[1]) < (order.index(unit["para"]), unit["span"][0]):
            break
        state = after
    return state


def fault(  # noqa: PLR0913 - the parts of a finding
    check: str,
    severity: str,
    place: reading.Place | None,
    message: str,
    evidence: Json,
    *,
    annotators: Collection[str] = (),
) -> reading.Fault:
    """Return a finding of a check of tier T3.

    It rests on the reading, and on the syntax annotations of the readers
    `annotators`, in the order of their names. It has the repairs of its
    check.
    """
    return reading.Fault(
        check,
        severity,
        place,
        message,
        evidence,
        REPAIRS[check][0],
        tuple(sorted(set(annotators))),
        REPAIRS[check],
    )


def defining(walk: Walk, term: str) -> list[tuple[Json, str]]:
    """Return the obligations of a term with a definition as the answer, each with its unit."""
    return [
        (item, body_of(walk.subject, item["id"])["unit"])
        for item in walk.obligations
        if item["kind"] == "TERM"
        and item["term"] == term
        and body_of(walk.subject, item["id"]).get("type") == "defined"
    ]


def definitions(walk: Walk, term: str) -> list[Json]:
    """Return the units that define a term, in the order of the text."""
    named = [name for _, name in defining(walk, term)]
    return [unit for unit, _ in walk.steps if unit["id"] in named]


def definers(walk: Walk, terms: Sequence[str], units: Sequence[Json]) -> list[str]:
    """Return the readers of the annotations that some definitions rest on.

    An obligation that only a syntax annotation raises rests on it. The
    obligations are those whose answers name one of the units `units` as the
    definition of one of the terms.
    """
    names = [unit["id"] for unit in units]
    return [
        walk.by_syntax[item["id"]]
        for term in terms
        for item, name in defining(walk, term)
        if name in names and item["id"] in walk.by_syntax
    ]


def use_faults(walk: Walk) -> list[reading.Fault]:
    """Return the findings of the first use of each term: no definition, or a later one.

    The use is the first obligation of the term with an answer that is no
    reason for no answer. A reader of the profile who knows the term needs no
    definition.
    """
    found: list[reading.Fault] = []
    seen: list[str] = []
    for item in walk.obligations:
        if item["kind"] != "TERM" or item["term"] in seen:
            continue
        if not body_of(walk.subject, item["id"]):
            continue
        term: str = item["term"]
        seen.append(term)
        place = reading.place_of(item)
        if term in walk.profile["background"] or term in state_at(walk, place)["defined"]:
            continue
        own = [walk.by_syntax[item["id"]]] if item["id"] in walk.by_syntax else []
        later = definitions(walk, term)
        if later:
            unit = later[0]
            message = (
                f'The text uses the term "{term}" here, and it defines the term later, in the '
                f"unit {unit['id']}: {walk.place_text(reading.place_of(unit))}."
            )
            evidence = {"term": term, "unit": unit["id"]}
            readers = [*own, *definers(walk, [term], [unit])]
            late = fault("READ-TERM-LATE", "warn", place, message, evidence, annotators=readers)
            found.append(late)
        else:
            message = (
                f'The text uses the term "{term}" and does not define it, and the term is not '
                f"in the background of the profile {walk.profile['name']}."
            )
            evidence = {"term": term}
            found.append(
                fault("READ-TERM-UNDEF", "error", place, message, evidence, annotators=own)
            )
    return found


def terms_in(walk: Walk, unit: Json) -> list[str]:
    """Return the technical terms in the words of a unit.

    In a paragraph with a syntax annotation in force, the lemma of a word
    names its term before its form does.
    """
    view = walk.views[unit["para"]]
    found: list[str] = []
    for number in range(*unit["span"]):
        lemma = view.lemmas[number] if view.lemmas is not None else None
        form = view.keys[number]
        if lemma in walk.technical:
            found.append(str(lemma))
        elif form in walk.technical:
            found.append(form)
    return found


def defined_terms(walk: Walk) -> dict[str, list[str]]:
    """Return the terms that the text defines, each with the terms that its definitions use.

    The terms are in the order of their first definitions. A definition uses
    a term if the words of its unit have the term. The term itself does not
    count, and a term with no definition in the text does not count.
    """
    terms = reading.unique([item["term"] for item in walk.obligations if item["kind"] == "TERM"])
    firsts = {term: definitions(walk, term)[0]["id"] for term in terms if definitions(walk, term)}
    ordered = [term for unit, _ in walk.steps for term in firsts if firsts[term] == unit["id"]]
    return {
        term: [
            used
            for used in reading.unique(
                [name for unit in definitions(walk, term) for name in terms_in(walk, unit)]
            )
            if used != term and used in firsts
        ]
        for term in ordered
    }


def reached(uses: Mapping[str, Sequence[str]], term: str) -> list[str]:
    """Return the terms that a term leads to along the uses of the definitions."""
    found = list(uses[term])
    for name in found:
        found += [other for other in uses[name] if other not in found]
    return found


def and_list(names: Sequence[str]) -> str:
    """Return some names for a message: `a and b`, or `a, b and c`."""
    return names[0] if len(names) == 1 else f"{', '.join(names[:-1])} and {names[-1]}"


def named(terms: Sequence[str]) -> str:
    """Return some terms for a message: `"a" and "b"`, or `"a", "b" and "c"`."""
    return and_list([f'"{term}"' for term in terms])


def circle_faults(walk: Walk) -> list[reading.Fault]:
    """Return one finding for each set of terms whose definitions lead to each other.

    The finding is at the first definition of the first term of the set. It
    rests on the annotations that give the definitions, and on those of the
    paragraphs of the definitions: the check reads the lemmas of their words.
    """
    uses = defined_terms(walk)
    found: list[reading.Fault] = []
    for term in uses:
        circle = [
            other for other in uses if other in reached(uses, term) and term in reached(uses, other)
        ]
        if not circle or circle[0] != term:
            continue
        units = [unit for name in circle for unit in definitions(walk, name)]
        readers = definers(walk, circle, units)
        readers += [
            walk.annotators[unit["para"]] for unit in units if unit["para"] in walk.annotators
        ]
        message = (
            f"The definitions of the terms {named(circle)} form a circle: the definition of "
            "each term uses another term of the circle."
        )
        place = reading.place_of(definitions(walk, term)[0])
        evidence = {"terms": circle}
        found.append(fault("READ-TERM-CIRC", "error", place, message, evidence, annotators=readers))
    return found


def gloss_of(walk: Walk, unit: Json) -> list[str]:
    """Return the gloss of the definition of a unit.

    It is the glosses of the propositions that the unit expresses, or the
    keys of its words if it expresses no proposition of the map.
    """
    props: Json = reading.map_of(walk.subject)["props"]
    glosses = [props[name]["gloss"] for name in props_of(unit) if name in props]
    return glosses or list(walk.views[unit["para"]].keys[slice(*unit["span"])])


def redef_faults(walk: Walk) -> list[reading.Fault]:
    """Return a finding for each unit that defines a term again with another gloss."""
    found: list[reading.Fault] = []
    for term in defined_terms(walk):
        first, *rest = definitions(walk, term)
        for unit in rest:
            if gloss_of(walk, unit) == gloss_of(walk, first):
                continue
            message = (
                f'The unit {unit["id"]} defines the term "{term}" again, and its definition is '
                f"not that of the unit {first['id']}: "
                f"{walk.place_text(reading.place_of(first))}."
            )
            evidence = {"term": term, "first": first["id"], "second": unit["id"]}
            readers = definers(walk, [term], [first, unit])
            place = reading.place_of(unit)
            found.append(
                fault("READ-TERM-REDEF", "warn", place, message, evidence, annotators=readers)
            )
    return found


def reference_faults(walk: Walk) -> list[reading.Fault]:
    """Return a finding for each reference to a chain with no mention before the word.

    A cataphoric reference needs a mention after the word. The word of a
    reference is a mention of its chain, and it is not before itself.
    """
    order = list(walk.text.order)
    chains = {chain["id"]: chain for chain in walk.subject["chains"]}
    found: list[reading.Fault] = []
    for item in walk.obligations:
        body = body_of(walk.subject, item["id"])
        if item["kind"] != "REF" or body.get("type") != "chain":
            continue
        chain: Json = chains.get(body["chain"], {"mentions": []})
        word = (order.index(item["para"]), item["span"][0])
        starts = [(order.index(place["para"]), place["span"][0]) for place in chain["mentions"]]
        later = bool(body.get("cataphoric"))
        if any(start > word if later else start < word for start in starts):
            continue
        label = f' "{chain["label"]}"' if "label" in chain else ""
        message = (
            f"The answer to {item['id']} says that this word refers to the chain "
            f"{body['chain']}{label}, and the chain has no mention "
            f"{'after' if later else 'before'} the word."
        )
        evidence = {"obligation": item["id"], "chain": body["chain"]}
        own = [walk.by_syntax[item["id"]]] if item["id"] in walk.by_syntax else []
        place = reading.place_of(item)
        found.append(fault("READ-REF-NONE", "error", place, message, evidence, annotators=own))
    return found


def unanswered(item: Json, body: Json) -> tuple[str, str, str] | None:
    """Return the finding of an answer that names nothing where the text needs a unit.

    The result has the check, the severity and the message: a real question
    with no answer, a promise with no delivery, or a back reference with no
    target.
    """
    if item["kind"] == "QUEST" and body.get("type") == "open" and body["answer"] is None:
        return "READ-QUEST-OPEN", "warn", "The text asks a question here, and no unit answers it."
    if item["kind"] == "PROM" and body and body["delivered"] is None:
        gloss = f": {body['gloss']}." if body["gloss"] else "."
        return (
            "READ-PROM-UNPAID",
            "warn",
            f"No unit delivers what the text promises here{gloss}",
        )
    if item["kind"] == "BACK" and body and body["target"] is None:
        return (
            "READ-BACK-MISSING",
            "error",
            "The words point back, and the reader found nothing before them that they point at.",
        )
    return None


def open_faults(walk: Walk) -> list[reading.Fault]:
    """Return the findings of the questions, the promises and the back references."""
    found: list[reading.Fault] = []
    for item in walk.obligations:
        verdict = unanswered(item, body_of(walk.subject, item["id"]))
        if verdict is None:
            continue
        check, severity, message = verdict
        own = [walk.by_syntax[item["id"]]] if item["id"] in walk.by_syntax else []
        place = reading.place_of(item)
        evidence = {"obligation": item["id"]}
        found.append(fault(check, severity, place, message, evidence, annotators=own))
    return found


def thesis_props(subject: Json) -> list[str]:
    """Return the propositions of the thesis of a reading.

    They are the thesis of the map, and the propositions that the thesis unit
    of the gist expresses.
    """
    units = {unit["id"]: unit for unit in subject["units"]}
    gist: Json = subject.get("gist") or {}
    named: str | None = gist.get("thesis")
    thesis: str | None = reading.map_of(subject).get("thesis")
    return [*([thesis] if thesis else []), *(props_of(units[named]) if named in units else [])]


def bare_claims(walk: Walk) -> list[tuple[str, Json]]:
    """Return the claims of the author with no ground, each with the first unit that asserts it.

    A claim is a proposition that a unit of the author with the force
    `assert` expresses on the word of the author. It has no ground if no
    commitment of the author to it has another ground than this word or a
    supposition.
    """
    last = walk.steps[-1][1] if walk.steps else empty()
    units = {unit["id"]: unit for unit, _ in walk.steps}
    own = [item for item in last["commits"] if item["holder"] == "author" and item["polarity"]]
    found: list[tuple[str, Json]] = []
    for commit in own:
        prop: str = commit["prop"]
        unit = units[commit["unit"]]
        grounds = {other["ground"] for other in own if other["prop"] == prop}
        if (
            commit["ground"] == "bare"
            and unit["force"] == "assert"
            and grounds <= {"bare", "supposed"}
            and prop not in [name for name, _ in found]
        ):
            found.append((prop, unit))
    return found


def claim_faults(walk: Walk) -> list[reading.Fault]:
    """Return the findings of the claims: no ground, no role in the map, and no thesis.

    A claim with no ground is a finding for a profile that does not accept
    the word of the author: a warning for the thesis and for a premise of a
    step, and a note for each other claim. A claim with no ground that is in
    no step and is not the thesis is an orphan. A reading with a gist or a
    map that names no thesis has a finding about the document as a whole.
    """
    subject = walk.subject
    own = reading.map_of(subject)
    thesis = thesis_props(subject)
    found: list[reading.Fault] = []
    bare = bare_claims(walk) if "bare" not in walk.profile["accepts"] else []
    for prop, unit in bare:
        premise_of = [step["id"] for step in own["steps"] if prop in step["prems"]]
        role = (
            " The claim is the thesis."
            if prop in thesis
            else f" The claim is a premise of the step {premise_of[0]}."
            if premise_of
            else ""
        )
        message = (
            f"The author asserts {prop_text(subject, prop)} and gives no ground for it, and "
            f"the profile {walk.profile['name']} does not accept a claim on the word of the "
            f"author.{role}"
        )
        place = reading.place_of(unit)
        severity = "warn" if role else "note"
        found.append(fault("READ-CLAIM-BARE", severity, place, message, {"prop": prop}))
    for prop, unit in bare_claims(walk):
        in_step = any(prop == step["concl"] or prop in step["prems"] for step in own["steps"])
        if in_step or prop in thesis:
            continue
        message = (
            f"The claim {prop_text(subject, prop)} supports nothing in the map, nothing "
            "supports it, and it is not the thesis."
        )
        place = reading.place_of(unit)
        found.append(fault("READ-ORPHAN", "note", place, message, {"prop": prop}))
    gist: Json = subject.get("gist") or {}
    has_layer = subject.get("gist") is not None or own != reading.EMPTY_MAP
    if has_layer and not gist.get("thesis") and not own.get("thesis"):
        message = (
            "The reader named no thesis of the text: the gist and the map of the reading have none."
        )
        found.append(fault("READ-THESIS-NONE", "warn", None, message, {}))
    return found


def stating(walk: Walk, prop: str) -> list[Json]:
    """Return the units that express a proposition, in the order of the text."""
    return [unit for unit, _ in walk.steps if prop in props_of(unit)]


def drawn_at(walk: Walk, step: Json) -> Json | None:
    """Return the unit at which a step draws its conclusion.

    For a step with a marker, it is the conclusion unit of the answer to the
    marker. For a step with no marker, it is the last unit that expresses the
    conclusion. A marker that is no obligation of the document signals
    nothing.
    """
    units = {unit["id"]: unit for unit in walk.subject["units"]}
    known = [item["id"] for item in walk.obligations]
    body = body_of(walk.subject, step["marker"]) if step["marker"] in known else {}
    if body.get("type") == "inference" and body["to"] in units:
        found: Json = units[body["to"]]
        return found
    said = stating(walk, step["concl"])
    return said[-1] if said else None


def is_after_sentence(walk: Walk, unit: Json, drawn: Json) -> bool:
    """Say whether a unit starts after the sentence of the unit `drawn`.

    A unit in no sentence of its paragraph is its own sentence.
    """
    order = list(walk.text.order)
    word = drawn["span"][0]
    stops = [
        sentence.stop
        for sentence in walk.views[drawn["para"]].sentences
        if sentence.start <= word < sentence.stop
    ]
    end = (order.index(drawn["para"]), stops[0] if stops else drawn["span"][1])
    return (order.index(unit["para"]), unit["span"][0]) >= end


def inference_faults(walk: Walk) -> list[reading.Fault]:
    """Return the findings of the inferences.

    A step with a premise and no marker is a note at the unit that draws its
    conclusion, or at the first unit of one of its premises, or about the
    document as a whole. A connective that the reader takes as the sign of an
    inference with no premise is a warning. A premise whose first unit starts
    after the sentence that draws the conclusion of its step is a note.
    """
    steps: list[Json] = reading.map_of(walk.subject)["steps"]
    found: list[reading.Fault] = []
    for step in steps:
        if step["marker"] is not None or not step["prems"]:
            continue
        message = (
            f"The text does not signal {compare.step_summary(walk.subject, step)}: the step "
            "has no marker."
        )
        place = step_place(walk, step)
        found.append(fault("READ-INFER-UNMARKED", "note", place, message, {"step": step["id"]}))
    for item in walk.obligations:
        body = body_of(walk.subject, item["id"])
        if item["kind"] != "CONN" or body.get("type") != "inference" or body["from"]:
            continue
        message = (
            f"The connective signals an inference to the unit {body['to']}, and the reader "
            "found no premise of it in the text."
        )
        own = [walk.by_syntax[item["id"]]] if item["id"] in walk.by_syntax else []
        place = reading.place_of(item)
        evidence = {"obligation": item["id"]}
        found.append(fault("READ-MARK-NOINFER", "warn", place, message, evidence, annotators=own))
    for step in steps:
        drawn = drawn_at(walk, step)
        marker = step["marker"]
        own = [walk.by_syntax[marker]] if marker in walk.by_syntax else []
        for prop in reading.unique(step["prems"]):
            said = stating(walk, prop)
            if drawn is None or not said or not is_after_sentence(walk, said[0], drawn):
                continue
            message = (
                f"The premise {prop_text(walk.subject, prop)} of the step {step['id']} is first "
                f"in the text here, after the unit {drawn['id']} that draws the conclusion of "
                f"the step: {walk.place_text(reading.place_of(drawn))}."
            )
            place = reading.place_of(said[0])
            evidence = {"step": step["id"], "prop": prop}
            found.append(fault("READ-PREM-LATE", "note", place, message, evidence, annotators=own))
    return found


def inside_of(walk: Walk, supposition: Json) -> list[str]:
    """Return the propositions that the text has inside a supposition.

    They are the propositions of the unit of the supposition and of the units
    in its context, and the conclusions of the steps in its context.
    """
    name = supposition["id"]
    steps: list[Json] = reading.map_of(walk.subject)["steps"]
    props = [
        prop
        for unit, _ in walk.steps
        if name in path_at(walk.subject, unit)
        for prop in props_of(unit)
    ]
    props += [step["concl"] for step in steps if name in path_of(walk.subject, step["ctx"])]
    unique: list[str] = reading.unique(props)
    return unique


def leak_faults(walk: Walk, supposition: Json) -> list[reading.Fault]:
    """Return the findings of the propositions that leave a supposition.

    The author asserts such a proposition outside the supposition and after
    it, and the text has the proposition only inside the supposition: no step
    with a premise concludes it outside, and it has no example.
    """
    name = supposition["id"]
    steps: list[Json] = reading.map_of(walk.subject)["steps"]
    outside = [
        unit
        for unit, _ in walk.steps
        if unit["force"] == "assert"
        and unit["holder"] == "author"
        and name not in path_at(walk.subject, unit)
        and text_order(walk.text, unit) > text_order(walk.text, supposition)
    ]
    found: list[reading.Fault] = []
    for prop in inside_of(walk, supposition):
        argued = any(
            step["concl"] == prop
            and step["prems"]
            and name not in path_of(walk.subject, step["ctx"])
            for step in steps
        )
        said = [unit for unit in outside if prop in props_of(unit)]
        if argued or has_example(walk.subject, prop) or not said:
            continue
        message = (
            f"The author asserts {prop_text(walk.subject, prop)} here, outside the supposition "
            f"of the unit {name}, and the text has it only inside that supposition: "
            f"{walk.place_text(reading.place_of(supposition))}."
        )
        place = reading.place_of(said[0])
        evidence = {"unit": name, "prop": prop}
        found.append(fault("READ-SUPP-LEAK", "error", place, message, evidence))
    return found


def supposition_faults(walk: Walk) -> list[reading.Fault]:
    """Return the findings of the suppositions.

    A supposition is open if it is open at the end of the text, or if the
    text has propositions inside it and no step outside it has one of them as
    a premise. A proposition that the author asserts outside its supposition
    is a second fault.
    """
    steps: list[Json] = reading.map_of(walk.subject)["steps"]
    last = walk.steps[-1][1] if walk.steps else empty()
    suppositions = [unit for unit, _ in walk.steps if unit["force"] == "suppose"]
    found: list[reading.Fault] = []
    for supposition in suppositions:
        name = supposition["id"]
        inside = inside_of(walk, supposition)
        used = any(
            name not in path_of(walk.subject, step["ctx"]) and set(step["prems"]) & set(inside)
            for step in steps
        )
        if name in last["path"]:
            reason = "the supposition is open at the end of the text"
        elif inside and not used:
            reason = "no step outside the supposition draws a conclusion from it"
        else:
            continue
        place = reading.place_of(supposition)
        message = f"The text supposes this, and {reason}."
        found.append(fault("READ-SUPP-OPEN", "warn", place, message, {"unit": name}))
    for supposition in suppositions:
        found += leak_faults(walk, supposition)
    return found


def author_commits(state: Json) -> list[Json]:
    """Return the commitments of the author in a state, outside each supposition."""
    return [
        item
        for item in state["commits"]
        if item["holder"] == "author" and item["ground"] != "supposed"
    ]


def refuted_fault(walk: Walk, own: Sequence[Json]) -> list[reading.Fault]:
    """Return the finding for commitments of the author that the logic refutes, if it does.

    No situation makes the form of each of these commitments true. The
    finding is at the last unit that makes one of them.
    """
    if walk.clash is None:
        return []
    claims, how, frames = walk.clash
    made = {item["unit"] for item in own if (item["prop"], item["polarity"]) in claims}
    last = [unit for unit, _ in walk.steps if unit["id"] in made]
    asserted = [prop for prop, polarity in claims if polarity]
    denied = [prop for prop, polarity in claims if not polarity]
    said = [
        f"{verb} {and_list([prop_text(walk.subject, prop) for prop in props])}"
        for verb, props in (("asserts", asserted), ("denies", denied))
        if props
    ]
    message = (
        "The forms of the commitments of the author are inconsistent: no situation makes each "
        f"of them true. The author {', and '.join(said)}."
    )
    evidence: Json = {"props": asserted, "denied": denied, "by": how}
    if frames:
        each = [f"{frame} for the modality {name}" for name, frame in frames]
        message += (
            f" The answer assumes the frame condition {each[0]}."
            if len(each) == 1
            else f" The answer assumes these frame conditions: {and_list(each)}."
        )
        evidence["frames"] = [f"{name} {frame}" for name, frame in frames]
    place = reading.place_of(last[-1]) if last else None
    return [fault("READ-COMMIT-CLASH", "error", place, message, evidence)]


def clash_faults(walk: Walk) -> list[reading.Fault]:
    """Return a finding for each proposition that the author asserts and denies.

    A commitment under a supposition is no commitment outright. The finding
    is at the later one of the first unit that asserts the proposition and
    the first unit that denies it. A reading with no such proposition has one
    finding if the logic refutes the commitments of the author with a form.
    """
    own = author_commits(walk.steps[-1][1] if walk.steps else empty())
    units = [unit for unit, _ in walk.steps]
    found: list[reading.Fault] = []
    for prop in reading.unique([item["prop"] for item in own if item["polarity"]]):
        asserts = [item["unit"] for item in own if item["prop"] == prop and item["polarity"]]
        denies = [item["unit"] for item in own if item["prop"] == prop and not item["polarity"]]
        if not denies:
            continue
        later = [unit for unit in units if unit["id"] in {asserts[0], denies[0]}][-1]
        message = (
            f"The author is committed to {prop_text(walk.subject, prop)} and to its denial: "
            f"the unit {asserts[0]} asserts it, and the unit {denies[0]} denies it."
        )
        evidence = {"prop": prop, "asserts": asserts[0], "denies": denies[0]}
        place = reading.place_of(later)
        found.append(fault("READ-COMMIT-CLASH", "error", place, message, evidence))
    return found or refuted_fault(walk, own)


def dialectic_faults(walk: Walk) -> list[reading.Fault]:
    """Return the findings of the dialectic.

    An objection that is open at the end of the text is a warning at the unit
    that states it. A unit that gives the view of another holder, where the
    reader cannot tell if the author holds the view, is a warning. A
    proposition that the author asserts and denies is an error.
    """
    last = walk.steps[-1][1] if walk.steps else empty()
    units = {unit["id"]: unit for unit, _ in walk.steps}
    found: list[reading.Fault] = []
    for item in last["objections"]:
        message = (
            f"The unit {item['unit']} states an objection to "
            f"{prop_text(walk.subject, item['prop'])}, and the author gives no reply to it."
        )
        place = reading.place_of(units[item["unit"]])
        evidence = {"unit": item["unit"], "prop": item["prop"]}
        found.append(fault("READ-OBJ-OPEN", "warn", place, message, evidence))
    for unit, _ in walk.steps:
        if unit["force"] != "report" or unit.get("endorse") != "unclear":
            continue
        message = (
            f"The text gives a view of {unit['holder']} here, and the reader cannot tell if "
            "the author holds this view."
        )
        place = reading.place_of(unit)
        found.append(fault("READ-ATTR-UNCLEAR", "warn", place, message, {"unit": unit["id"]}))
    return [*found, *clash_faults(walk)]


SCHEMES: dict[str, tuple[tuple[str, ...], tuple[str, ...]]] = {
    "deduction": (("premise", "general", "instance", "condition", "definition"), ()),
    "definition": (("definition", "premise"), ("definition",)),
    "example": (("case", "result", "cause", "principle", "general"), ("case",)),
    "practical": (
        ("goal", "problem", "means", "feasible", "who", "limit", "needs"),
        ("goal", "means"),
    ),
    "abduction": (
        ("observed", "explanation", "rival", "principle", "general"),
        ("observed", "rival"),
    ),
    "track-record": (("past-work", "self-assessment", "similarity"), ("past-work",)),
    "expert": (("expert", "said", "access"), ("expert", "said")),
    "cause": (("cause", "effect", "condition", "limit", "general"), ("cause",)),
    "analogy": (("source", "target", "similarity"), ("source", "target", "similarity")),
    "requirement": (("needs", "provides", "limit", "general"), ("needs", "provides")),
    "counterexample": (("case", "general"), ("case", "general")),
    "perception": (("perceived", "access", "condition"), ("perceived",)),
    "testimony": (("said", "witness", "access"), ("said",)),
    "sign": (("sign", "general"), ("sign",)),
    "rule": (("condition", "general"), ("condition",)),
}
"""The schemes of argument (the specification, section 11.2): for the name of a scheme, the
slots that a premise can fill, and the slots that a premise must fill."""

MAX_PREMISES = 6
"""The largest number of premises of one step."""


def step_place(walk: Walk, step: Json) -> reading.Place | None:
    """Return the words of a step.

    They are those of the unit that draws its conclusion or, if no unit does,
    of the first unit that expresses one of its premises.
    """
    said = [unit for unit, _ in walk.steps if set(step["prems"]) & set(props_of(unit))]
    unit = drawn_at(walk, step) or (said[0] if said else None)
    return reading.place_of(unit) if unit else None


def is_opposed(walk: Walk, step: Json) -> bool:
    """Say whether a step is a position of an opponent.

    A unit of another holder than the author expresses its conclusion, and no
    unit of the author does.
    """
    holders = [unit["holder"] for unit in stating(walk, step["concl"])]
    return bool(holders) and "author" not in holders


def scheme_faults(walk: Walk) -> list[reading.Fault]:
    """Return the findings of the schemes of the steps.

    The form of a step is not correct if a premise has no slot of the scheme
    of the step, if a premise has a slot that the scheme does not have, or if
    the step has more than six premises. A step of the author with a scheme
    has an open slot if no premise fills a slot that the scheme needs.
    """
    steps: list[Json] = reading.map_of(walk.subject)["steps"]
    shape: list[reading.Fault] = []
    slot: list[reading.Fault] = []
    for step in steps:
        name: str | None = step.get("scheme")
        slots: dict[str, str] = step.get("slots") or {}
        own = marker_readers(walk, step)
        faults: list[str] = []
        for prop in reading.unique(step["prems"]) if name else []:
            if prop not in slots:
                faults.append(f"the premise {prop} has no slot of the scheme {name}")
            elif slots[prop] not in SCHEMES[str(name)][0]:
                faults.append(
                    f"the premise {prop} has the slot {slots[prop]}, and the scheme {name} "
                    "has no such slot"
                )
        if len(step["prems"]) > MAX_PREMISES:
            faults.append(
                f"the step has {len(step['prems'])} premises, and a step has {MAX_PREMISES} at most"
            )
        place = step_place(walk, step)
        if faults:
            message = f"The form of the step {step['id']} is not correct: {'; '.join(faults)}."
            evidence = {"step": step["id"]}
            shape.append(fault("ARG-SHAPE", "warn", place, message, evidence, annotators=own))
        filled = [slots[prop] for prop in step["prems"] if prop in slots]
        missing = [item for item in SCHEMES[name][1] if item not in filled] if name else []
        if missing and not is_opposed(walk, step):
            many = "slot" if len(missing) == 1 else "slots"
            message = (
                f"The step {step['id']} has the scheme {name}, and no premise fills the {many} "
                f"{and_list(missing)}: the argument needs a premise that the text does not state."
            )
            evidence = {"step": step["id"], "slots": missing}
            slot.append(fault("ARG-SLOT-OPEN", "warn", place, message, evidence, annotators=own))
    return [*shape, *slot]


def marker_readers(walk: Walk, step: Json) -> list[str]:
    """Return the reader of the syntax annotation that the marker of a step rests on, if any."""
    marker = step["marker"]
    return [walk.by_syntax[marker]] if marker in walk.by_syntax else []


def arguers(subject: Json, prop: str) -> list[Json]:
    """Return the steps that argue for a proposition: the steps with a premise that conclude it."""
    steps: list[Json] = reading.map_of(subject)["steps"]
    return [step for step in steps if step["concl"] == prop and step["prems"]]


def raised_by(step: Json) -> list[int]:
    """Return the critical questions that a reader raises about a step, each one time.

    A number that is no number of a question of the scheme of the step names
    nothing.
    """
    count = len(reading.QUESTIONS[step["scheme"]]) if "scheme" in step else 0
    return [number for number in reading.unique(step.get("raised", [])) if 1 <= number <= count]


def is_strict(step: Json, verdicts: Mapping[str, str]) -> bool:
    """Say whether a step is strict: the text presents it as necessary, and it is valid."""
    return bool(step["mode"] == "deductive" and verdicts.get(step["id"]) == "valid")


def labels_of(subject: Json, verdicts: Mapping[str, str], *, questions: bool) -> dict[str, str]:
    """Return the label of each step of the map of a reading, in the order of the steps.

    The labelling is the grounded one. A step is `in` if each step that
    attacks it is `out`, and if each of its premises that the map argues for
    has an argument that is `in`. A step is `out` if a step that attacks it is
    `in`, or if each argument for one of its premises is `out`. Each other
    step is `undecided`. With `questions`, a critical question that the
    reader raises is an attacker with no attacker: its step is `out`.

    `verdicts` has the verdicts of the logic. A step that is not valid is
    `out` from the start. An attack on the conclusion or on the inference of
    a strict step has no effect, and a critical question that brings such an
    attack has none.
    """
    own = reading.map_of(subject)
    steps: list[Json] = own["steps"]
    names = [step["id"] for step in steps]
    strict = {step["id"] for step in steps if is_strict(step, verdicts)}
    attackers = {
        name: [
            item["src"]
            for item in own["attacks"]
            if item["tgt"] == name and item["src"] in names
            if item["how"] == "undermine" or name not in strict
        ]
        for name in names
    }
    asked = {
        step["id"]
        for step in steps
        if questions
        and any(
            reading.QUESTIONS[step["scheme"]][number - 1][1] == "undermine"
            or step["id"] not in strict
            for number in raised_by(step)
        )
    }
    needed = {
        step["id"]: [
            [found["id"] for found in arguers(subject, prop)]
            for prop in reading.unique(step["prems"])
            if arguers(subject, prop)
        ]
        for step in steps
    }
    labels = {name: "out" if verdicts.get(name) == "invalid" else "undecided" for name in names}
    changed = True
    while changed:
        changed = False
        for name in names:
            if labels[name] != "undecided":
                continue
            against = [labels[other] for other in attackers[name]]
            support = [[labels[other] for other in group] for group in needed[name]]
            stands = name not in asked and all(label == "out" for label in against)
            if stands and all("in" in group for group in support):
                labels[name] = "in"
            elif (
                name in asked or "in" in against or any(set(group) == {"out"} for group in support)
            ):
                labels[name] = "out"
            changed = changed or labels[name] != "undecided"
    return labels


def leaves_of(subject: Json, step: Json) -> set[str]:
    """Return the leaves under a step.

    A leaf is a proposition that the step rests on and that no step argues
    for: a premise of the step, or a premise of a step that argues for a
    proposition that the step rests on.
    """
    seen: set[str] = set()

    def visit(props: Sequence[str]) -> None:
        for prop in props:
            if prop not in seen:
                seen.add(prop)
                for found in arguers(subject, prop):
                    visit(found["prems"])

    visit(step["prems"])
    return {prop for prop in seen if not arguers(subject, prop)}


def is_weighed(walk: Walk, step: Json) -> bool:
    """Say whether the checks of the support read a step.

    They read a step of the author with a premise that the text presents as
    defeasible.
    """
    return step["mode"] == "defeasible" and bool(step["prems"]) and not is_opposed(walk, step)


def question_faults(walk: Walk) -> list[reading.Fault]:
    """Return the findings of `ARG-CQ`: a critical question about a step of the author."""
    found: list[reading.Fault] = []
    for step in reading.map_of(walk.subject)["steps"]:
        if is_opposed(walk, step):
            continue
        for number in raised_by(step):
            question, _ = reading.QUESTIONS[step["scheme"]][number - 1]
            message = (
                f"The reader raises a critical question about the step {step['id']}, which has "
                f"the scheme {step['scheme']}, and the text does not answer it: {question}"
            )
            evidence = {"step": step["id"], "question": number}
            readers = marker_readers(walk, step)
            place = step_place(walk, step)
            found.append(fault("ARG-CQ", "warn", place, message, evidence, annotators=readers))
    return found


def thin_faults(walk: Walk) -> list[reading.Fault]:
    """Return the findings of `ARG-THIN`: a step with thin support.

    The step goes from one example or from two examples to a general claim,
    or the text only promises to show one of its premises: no step argues for
    the premise, and each unit that expresses it is a promise.
    """
    found: list[reading.Fault] = []
    for step in reading.map_of(walk.subject)["steps"]:
        if not is_weighed(walk, step):
            continue
        prems: list[str] = reading.unique(step["prems"])
        slots: dict[str, str] = step.get("slots") or {}
        cases = sum(1 for prop in prems if slots.get(prop) == "case")
        reasons: list[str] = []
        if step.get("scheme") == "example" and cases in {1, 2}:
            examples = "1 example" if cases == 1 else f"{cases} examples"
            reasons.append(f"it goes from {examples} to a general claim")
        for prop in prems:
            forces = {unit["force"] for unit in stating(walk, prop)}
            if forces == {"promise"} and not arguers(walk.subject, prop):
                reasons.append(f"the text only promises to show its premise {prop}")
        if reasons:
            message = f"The step {step['id']} has thin support: {'; '.join(reasons)}."
            readers = marker_readers(walk, step)
            place = step_place(walk, step)
            found.append(
                fault("ARG-THIN", "warn", place, message, {"step": step["id"]}, annotators=readers)
            )
    return found


def word_faults(walk: Walk) -> list[reading.Fault]:
    """Return the findings of `ARG-BARE`: an argument on the word of the author only.

    A leaf is the word of the author if only the author holds it, each time
    on the ground `bare`, and no unit gives it as an example; a leaf that no
    unit expresses is such a leaf too. A step rests on this word only if each
    leaf under it is such a leaf.
    The finding is for the last step of an argument: a step whose conclusion
    is no premise of another such step.
    """
    last: Json = walk.steps[-1][1] if walk.steps else empty()

    def is_word(prop: str) -> bool:
        if any(unit["force"] == "exemplify" for unit in stating(walk, prop)):
            return False
        return all(
            commit["holder"] == "author" and commit["ground"] == "bare"
            for commit in last["commits"]
            if commit["polarity"] and commit["prop"] == prop
        )

    bare = [
        step
        for step in reading.map_of(walk.subject)["steps"]
        if is_weighed(walk, step) and all(is_word(prop) for prop in leaves_of(walk.subject, step))
    ]
    used = {prop for step in bare for prop in step["prems"]}
    found: list[reading.Fault] = []
    for step in bare:
        if step["concl"] in used:
            continue
        message = (
            f"The step {step['id']} rests on the word of the author only: no premise under it "
            "has a source, an example or a definition, and none is an example, common knowledge "
            "or a supposition."
        )
        readers = marker_readers(walk, step)
        place = step_place(walk, step)
        found.append(
            fault("ARG-BARE", "note", place, message, {"step": step["id"]}, annotators=readers)
        )
    return found


def strict_faults(walk: Walk) -> list[reading.Fault]:
    """Return the findings of `ARG-STRICT-UNPROVED`.

    The text presents a step as necessary, and the step has no verdict of the
    logic. So an attack on the conclusion or on the inference of the step has
    an effect on it: an attack of the map that rebuts or undercuts, and a
    critical question of the reader that brings such an attack. A step with a
    verdict has no finding: a valid step is strict, and a step that is not
    valid has the findings of the logic.
    """
    own = reading.map_of(walk.subject)
    names = {step["id"] for step in own["steps"]}
    found: list[reading.Fault] = []
    for step in own["steps"]:
        if step["mode"] != "deductive" or step["id"] in walk.verdicts:
            continue
        effects = [
            f"the attack {attack['id']}"
            for attack in own["attacks"]
            if attack["tgt"] == step["id"] and attack["how"] != "undermine"
            if attack["src"] in names
        ]
        effects += [
            f"the critical question {number} of the reader"
            for number in raised_by(step)
            if reading.QUESTIONS[step["scheme"]][number - 1][1] != "undermine"
        ]
        if not effects:
            continue
        message = (
            f"The text presents the step {step['id']} as necessary, and the step has no "
            "certificate of its validity. The labelling takes it as defeasible, so "
            f"{and_list(effects)} {'has' if len(effects) == 1 else 'have'} an effect on it."
        )
        readers = marker_readers(walk, step)
        place = step_place(walk, step)
        evidence = {"step": step["id"]}
        found.append(
            fault("ARG-STRICT-UNPROVED", "note", place, message, evidence, annotators=readers)
        )
    return found


GROUND_TEXT = {
    "background": "what people in general hold",
    "defined": "a definition",
    "sourced": "a source",
    "exemplified": "an example",
    "bare": "the word of the author",
    "supposed": "a supposition",
}
"""The sort of the ground of a proposition with no argument, in a message."""


def grounds_of(walk: Walk, prop: str) -> list[str]:
    """Return the sorts of ground that the text gives for a proposition, each one time.

    They are the grounds of the commitments to it of the author and of people
    in general, at the end of the text.
    """
    last: Json = walk.steps[-1][1] if walk.steps else empty()
    return reading.unique(
        [
            commit["ground"]
            for commit in last["commits"]
            if commit["prop"] == prop and commit["polarity"]
            if commit["holder"] in {"author", "common"}
        ]
    )


def is_accepted(walk: Walk, prop: str) -> bool:
    """Say whether the profile accepts a ground that the text gives for a proposition."""
    return any(ground in walk.profile["accepts"] for ground in grounds_of(walk, prop))


def established(walk: Walk, labels: Mapping[str, str]) -> set[str]:
    """Return the propositions of the steps that the text establishes under some labels.

    A premise with no argument holds if the text has it inside a supposition,
    or if the profile accepts one of its grounds. A proposition with an
    argument is established if a step that argues for it is `in`, with each
    premise established. The result is the smallest such set.
    """
    steps: list[Json] = reading.map_of(walk.subject)["steps"]

    def is_granted(prop: str) -> bool:
        return any(
            unit["force"] == "suppose" or unit["ctx"] != "root" for unit in stating(walk, prop)
        )

    known = {
        prop
        for step in steps
        for prop in step["prems"]
        if not arguers(walk.subject, prop) and (is_granted(prop) or is_accepted(walk, prop))
    }
    grew = True
    while grew:
        grew = False
        for step in steps:
            ready = step["prems"] and all(prop in known for prop in step["prems"])
            if ready and labels[step["id"]] == "in" and step["concl"] not in known:
                known.add(step["concl"])
                grew = True
    return known


def has_thesis(walk: Walk, labels: Mapping[str, str], known: Collection[str], prop: str) -> bool:
    """Say whether the text establishes a proposition as its thesis.

    A thesis with no argument needs a ground that the profile accepts: a
    supposition is none. A thesis with an argument needs a step in the root
    context that is `in`, with each premise established.
    """
    steps = arguers(walk.subject, prop)
    if not steps:
        return is_accepted(walk, prop)
    return any(
        step["ctx"] == "root"
        and labels[step["id"]] == "in"
        and all(premise in known for premise in step["prems"])
        for step in steps
    )


def next_below(
    walk: Walk,
    labels: Mapping[str, str],
    known: Collection[str],
    seen: Sequence[str],
    steps: Sequence[Json],
) -> str | None:
    """Return the next proposition on the way to the fault of some steps, if there is one.

    The steps do not establish their conclusion. If one of them is `in`, the
    fault is below a premise of such a step that is not established. If none
    is `in`, it is below a premise with arguments of which none is `in`. The
    way does not go to a proposition of `seen`.
    """
    live = [step for step in steps if labels[step["id"]] == "in"]
    for step in live or steps:
        for prop in step["prems"]:
            if prop in seen:
                continue
            found = arguers(walk.subject, prop)
            fallen = bool(found) and not any(labels[item["id"]] == "in" for item in found)
            if (prop not in known) if live else fallen:
                return str(prop)
    return None


def thesis_reason(walk: Walk, labels: Mapping[str, str], known: Collection[str], prop: str) -> str:
    """Return why the text does not establish a thesis, as the end of a sentence.

    The reason names the propositions that the thesis rests on, down to the
    first one with a fault of its own, and that fault: a ground that the
    profile does not accept, no ground, steps that are not `in`, or a circle.
    """
    steps = arguers(walk.subject, prop)
    if steps and not any(step["ctx"] == "root" for step in steps):
        return "the text argues for it only under a supposition"
    current = [step for step in steps if step["ctx"] == "root"]
    chain: list[str] = []
    while current:
        following = next_below(walk, labels, known, [prop, *chain], current)
        if following is None:
            break
        chain.append(following)
        current = arguers(walk.subject, following)
    last = chain[-1] if chain else "it"
    if not current:
        grounds = [GROUND_TEXT[ground] for ground in grounds_of(walk, chain[-1] if chain else prop)]
        ground = f"the ground of {last}" if chain else "its ground"
        reason = (
            f"the profile {walk.profile['name']} does not accept {ground}: {and_list(grounds)}"
            if grounds
            else f"the author does not assert {last}"
        )
    elif any(labels[step["id"]] == "in" for step in current):
        reason = f"the argument for {last} is a circle"
    elif len(current) == 1:
        only = current[0]["id"]
        why = ": the step is not valid" if walk.verdicts.get(only) == "invalid" else ""
        reason = f"the only step that concludes {last}, {only}, is {labels[only]}{why}"
    else:
        said = ", ".join(
            f"{step['id']} is {labels[step['id']]}"
            + (" (not valid)" if walk.verdicts.get(step["id"]) == "invalid" else "")
            for step in current
        )
        reason = f"no step that concludes {last} is in: {said}"
    if not chain:
        return reason
    rests = ", which rests on ".join(prop_text(walk.subject, item) for item in chain)
    return f"it rests on {rests}, and {reason}"


def out_faults(walk: Walk) -> list[reading.Fault]:
    """Return the findings of `ARG-THESIS-OUT`: a thesis that the text does not establish.

    The thesis is `out`, an error, if it is not established under the attacks
    of the map, and not established if each undecided step is taken as `in`.
    It is `undecided`, a warning, if the second is the case. It is
    `questioned`, a warning, if only the critical questions of the reader take
    it out. The reason of the result `out` is one that no undecided step can
    change. The finding is at the first unit of the author that expresses the
    thesis.
    """
    subject = walk.subject
    first = labels_of(subject, walk.verdicts, questions=False)
    second = labels_of(subject, walk.verdicts, questions=True)
    lenient = {step: "out" if label == "out" else "in" for step, label in first.items()}
    known, questioned = established(walk, first), established(walk, second)
    found: list[reading.Fault] = []
    for prop in reading.unique(thesis_props(subject)):
        units = [unit for unit in stating(walk, prop) if unit["holder"] == "author"]
        place = reading.place_of(units[0]) if units else None
        stated = f"the thesis {prop_text(subject, prop)} is not established"
        if not has_thesis(walk, first, known, prop):
            possible = established(walk, lenient)
            is_open = has_thesis(walk, lenient, possible, prop)
            reason = (
                thesis_reason(walk, first, known, prop)
                if is_open
                else thesis_reason(walk, lenient, possible, prop)
            )
            evidence = {"prop": prop, "status": "undecided" if is_open else "out"}
            message = f"T{stated[1:]}: {reason}."
            severity = "warn" if is_open else "error"
            found.append(fault("ARG-THESIS-OUT", severity, place, message, evidence))
        elif not has_thesis(walk, second, questioned, prop):
            reason = thesis_reason(walk, second, questioned, prop)
            evidence = {"prop": prop, "status": "questioned"}
            message = f"With the critical questions that the reader raises, {stated}: {reason}."
            found.append(fault("ARG-THESIS-OUT", "warn", place, message, evidence))
    return found


def text_faults(walk: Walk) -> list[reading.Fault]:
    """Return the findings of the checks that give a fault of the text."""
    return [
        *use_faults(walk),
        *circle_faults(walk),
        *redef_faults(walk),
        *reference_faults(walk),
        *open_faults(walk),
        *claim_faults(walk),
        *inference_faults(walk),
        *supposition_faults(walk),
        *dialectic_faults(walk),
        *scheme_faults(walk),
        *question_faults(walk),
        *thin_faults(walk),
        *word_faults(walk),
        *strict_faults(walk),
        *out_faults(walk),
    ]


def background_faults(walk: Walk) -> list[reading.Fault]:
    """Return the note about the background terms of the profile that the text needs.

    The text needs a background term if the checks give a finding more for a
    reader who does not know the term. Only a term that the document uses can
    be such a term. The terms are in the order of their first uses.
    """
    base = text_faults(walk)
    background: list[str] = walk.profile["background"]
    used = reading.unique(
        [
            item["term"]
            for item in walk.obligations
            if item["kind"] == "TERM" and item["term"] in background
        ]
    )
    needed: list[str] = []
    for term in used:
        fewer = walk.profile | {"background": [name for name in background if name != term]}
        if any(found not in base for found in text_faults(replace(walk, profile=fewer))):
            needed.append(term)
    if not needed:
        return []
    terms = "this background term" if len(needed) == 1 else "these background terms"
    message = (
        f"The text needs {terms} of the profile {walk.profile['name']}: {named(needed)}. A "
        "reader who does not know such a term has a finding at its first use."
    )
    return [fault("READ-BACKGROUND", "note", None, message, {"terms": needed})]


def walk_faults(walk: Walk) -> list[reading.Fault]:
    """Return the findings of each check of tier T3: the faults, and the background probe."""
    return [*text_faults(walk), *background_faults(walk)]


def blocked(text: reading.Text, obligations: Sequence[Json], subject: Json) -> list[Json]:
    """Return the paragraphs that tier T3 does not read for a reading.

    A paragraph that the reading reads is blocked if one of its obligations
    has no answer. Each item has the paragraph and the number of these
    obligations, in the order of the text.
    """
    scope = reading.scope_of(subject)
    counts = {
        para: sum(
            1
            for item in obligations
            if item["para"] == para and reading.state_of(subject, item) == "open"
        )
        for para in text.order
        if para in scope
    }
    return [{"para": para, "open": count} for para, count in counts.items() if count]
