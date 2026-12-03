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

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any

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


def path_at(subject: Json, unit: Json) -> list[str]:
    """Return the suppositions that are open after a unit, the innermost first.

    They are the unit itself if it supposes, the supposition of its context,
    the supposition of the context of that unit, and so on.
    """
    units = {item["id"]: item for item in subject["units"]}
    found = [unit["id"]] if unit["force"] == "suppose" else []
    context = unit["ctx"]
    while context != "root" and context not in found:
        found.append(context)
        context = units[context]["ctx"] if context in units else "root"
    return found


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
    one that has the word.
    """
    word = obligation["span"][0]
    inside = [
        unit["id"]
        for unit in units
        if unit["para"] == obligation["para"] and unit["span"][0] <= word < unit["span"][1]
    ]
    return inside[-1] if inside else None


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
    stated = [*state["objections"], *objections_of(subject, unit)]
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
