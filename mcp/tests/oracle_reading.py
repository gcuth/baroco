"""The reading of a text, derived a second time in plain Python.

The model works on the JSON form of a reading. It does not read a source: the
caller gives the paragraphs of the document in the order of the text, the
number of words of each, and the obligations of the document. So the model
has the rules of the specification, sections 7.4, 8.3 and 6.5, and no rule
about tokens, sentences or triggers.

The rules: the merge of the sections of a call into a stored reading by id;
the checks of the form of a reading (`READ-WF-*`); units that overlap
(`READ-COVER`); the discharge of the obligations (`OBL-ANTE`, `OBL-ORDER`,
`OBL-SENSE`, `OBL-UNKNOWN`, and the state of each obligation); and the part
of a stored reading that is current for a text; and the findings of a stored
reading for a report (tier T2), which ask for the paragraphs that the reading
reads only.
"""

from collections.abc import Callable, Collection, Mapping, Sequence
from dataclasses import dataclass
from typing import Any

from tests import oracle_logic as logic
from tests import oracle_oblig as oblig
from tests import oracle_syntax as syntax

Json = dict[str, Any]

Place = tuple[str, int, int]
"""A place: a paragraph, the number of the first word and the number after the last word."""

PACKET = ("text", "words", "syntax")
"""What a blind packet holds, as the field `saw` of a reader record names it."""


@dataclass(frozen=True, slots=True)
class Fault:
    """A finding about a reading, before it has its record."""

    check: str
    severity: str
    place: Place | None
    message: str
    evidence: Json
    repair: str
    readers: tuple[str, ...] = ()
    """The readers on whose layers the finding rests, after the reader of the reading."""
    repairs: tuple[str, ...] = ()
    """The repairs of a finding that has more than one. They take the place of `repair`."""


@dataclass(frozen=True, slots=True)
class Text:
    """What the checks of a reading read of a document."""

    order: Sequence[str]
    """The ids of the paragraphs, in the order of the text."""
    sizes: Mapping[str, int]
    """The number of words of each paragraph. A punctuation mark is a word here."""


# ---------------------------------------------------------------- the parts of a reading


def place_of(item: Json) -> Place:
    """Return the place that an object with a paragraph and a span gives."""
    return (item["para"], item["span"][0], item["span"][1])


def key_parts(key: str) -> tuple[str, str, int]:
    """Return the paragraph, the kind and the first word of the id of an obligation."""
    _, para, kind, word = key.split(":")
    return para, kind, int(word)


def bodies(answer: Json) -> list[Json]:
    """Return each body of an answer: its own body, and the body of each alternative."""
    return [] if "na" in answer else [answer, *(answer.get("alts") or [])]


def sides(body: Json) -> list[Any]:
    """Return the sides of a relation that is no inference: those in `from`, and then `to`."""
    return [*body["from"], body["to"]]


ONE_UNIT = {"BACK": "target", "NEGC": "claim", "EX": "general", "CITE": "claim"}
"""The kinds whose answer names one unit at most, each with the field of the unit."""


def body_units(kind: str, body: Json) -> list[str]:
    """Return the ids of the units that a body of an answer to a kind names."""
    named: list[Any] = []
    if kind == "CONN" and body["type"] == "inference":
        named = [*body["from"], body["to"]]
    elif kind == "CONN" and body["type"] != "none":
        named = sides(body)
    elif kind == "STANCE":
        named = list(body["support"])
    elif kind == "QUEST":
        named = [body["answer"] if body["type"] == "open" else body["asserts"]]
    elif kind == "PROM" and body["delivered"] != "outside":
        named = [body["delivered"]]
    elif kind in ONE_UNIT:
        named = [body[ONE_UNIT[kind]]]
    elif kind == "TERM" and body["type"] == "defined":
        named = [body["unit"]]
    return [name for name in named if isinstance(name, str)]


def body_chains(kind: str, body: Json) -> list[str]:
    """Return the ids of the chains that a body of an answer to a kind names."""
    return [body["chain"]] if kind == "REF" and body["type"] == "chain" else []


def body_places(kind: str, body: Json) -> list[Place]:
    """Return the places that a body of an answer to a kind names."""
    if kind == "REF":
        named = {"bound": "ante", "discourse": "range"}.get(body["type"])
        return [place_of(body[named])] if named else []
    if kind == "CONN" and body["type"] not in {"inference", "none"}:
        return [place_of(side) for side in sides(body) if not isinstance(side, str)]
    if kind == "ATTR":
        return [place_of(body["extent"])]
    if kind == "DEF":
        return [place_of(body["anchor"])] if body["type"] == "bridging" else []
    if kind == "CMP":
        return [] if isinstance(body["standard"], str) else [place_of(body["standard"])]
    target: Json | str | None = body["target"] if kind == "BACK" else None
    return [] if target is None or isinstance(target, str) else [place_of(target)]


def unique(items: Sequence[Any]) -> list[Any]:
    """Return the items with each item once, in the order of the first places."""
    found: list[Any] = []
    for item in items:
        if item not in found:
            found.append(item)
    return found


def para_number(para: str) -> int:
    """Return the number of a paragraph id."""
    return int(para[1:])


# ---------------------------------------------------------------- the merge


def normal_body(body: Json, *, alternative: bool) -> Json:
    """Return the body of an answer as the executable writes it.

    The flag `cataphoric` is there only if it is true. An alternative has its
    reason only if the reason has text. The domain of a quantifier, the scale
    of a range and the gloss of the standard of a comparison have no space at
    their two ends.
    """
    kept = {
        name: value for name, value in body.items() if name not in {"alts", "cataphoric", "why"}
    }
    if body.get("cataphoric") is True:
        kept["cataphoric"] = True
    if "domain" in kept:
        kept["domain"] = str(kept["domain"]).strip(" ")
    for name in ("scale", "standard"):
        if isinstance(kept.get(name), str):
            kept[name] = kept[name].strip(" ")
    if alternative and body.get("why"):
        kept["why"] = body["why"]
    return kept


def normal_answer(answer: Json) -> Json:
    """Return an answer as the executable writes it: with its alternatives only if it has one."""
    if "na" in answer:
        return dict(answer)
    given: list[Json] = answer.get("alts") or []
    alts = [normal_body(item, alternative=True) for item in given]
    return normal_body(answer, alternative=False) | ({"alts": alts} if alts else {})


def normal_unit(unit: Json) -> Json:
    """Return a unit as the executable writes it.

    A unit has no endorsement that is `null`, and no empty list of
    propositions.
    """
    return {
        name: value
        for name, value in unit.items()
        if value is not None and (name, value) != ("props", [])
    }


EMPTY_MAP: Json = {"props": {}, "steps": [], "attacks": []}
"""A map with no item and no thesis: a reading with such a map has no layer L5."""

EMPTY_FORMS: Json = {"sig": {"preds": {}, "consts": {}}, "props": {}}
"""Layer L6 with no symbol and no form: a reading with this layer has no field `forms`."""


ABSENT: tuple[tuple[str, object], ...] = (
    ("on", None),
    ("scheme", None),
    ("slots", None),
    ("slots", {}),
    ("raised", None),
    ("raised", []),
)
"""The fields of a step or of an attack that mean "absent": the record has none of them."""

SLOT_REPAIR = "Give the proposition as a premise of the step, or remove its slot."

QUESTIONS: dict[str, tuple[tuple[str, str], ...]] = {
    "deduction": (),
    "definition": (),
    "example": (
        ("Is the example true?", "undermine"),
        ("Is the example typical of the things that the general claim is about?", "undercut"),
        ("Are there enough examples?", "undercut"),
        ("Are there counterexamples?", "rebut"),
        ("Did special circumstances make the example work?", "undercut"),
    ),
    "practical": (
        ("Is the action possible?", "undermine"),
        ("Do other actions reach the goal?", "undercut"),
        ("Is this action the best of them?", "undercut"),
        ("Does the goal conflict with other goals?", "rebut"),
        ("What are the side effects and the costs of the action?", "rebut"),
    ),
    "abduction": (
        ("Does the explanation account for what was observed?", "undercut"),
        ("Is another explanation better, or as good?", "rebut"),
        ("How thorough was the search for other explanations?", "undercut"),
        ("Is it better to wait for more evidence?", "undercut"),
    ),
    "track-record": (
        ("Is the past work relevant to the new task?", "undercut"),
        ("Can somebody else verify the record?", "undermine"),
        ("Does the new task need something that the record does not show?", "undercut"),
    ),
    "expert": (
        ("Is the source an expert?", "undermine"),
        ("Is the source an expert in the field of the claim?", "undercut"),
        ("What exactly did the source say?", "undermine"),
        ("Is the source reliable and without bias?", "undercut"),
        ("Do other experts agree?", "rebut"),
        ("Does what the source said rest on evidence?", "undercut"),
    ),
    "cause": (
        ("How strong is the causal link?", "undercut"),
        ("Is the evidence for the causal link good enough?", "undermine"),
        ("Can other factors interfere?", "undercut"),
    ),
    "analogy": (
        ("Are the two cases alike in the respects that matter?", "undercut"),
        ("Is there a relevant difference between the two cases?", "undercut"),
        ("Is there another analogy with the opposite conclusion?", "rebut"),
    ),
    "requirement": (
        ("Is the list of the needs complete?", "undercut"),
        ("Is each thing that is provided shown?", "undermine"),
        ("Do others provide the same?", "rebut"),
    ),
    "counterexample": (
        ("Is the counterexample real?", "undermine"),
        ("Is the counterexample in the scope of the general claim?", "undercut"),
        ("Can a small change of the general claim leave the counterexample out?", "rebut"),
    ),
    "perception": (
        ("Was the perceiver in a position to perceive it?", "undermine"),
        ("Can the perception be a mistake?", "undercut"),
    ),
    "testimony": (
        ("Was the witness in a position to know?", "undermine"),
        ("Is the witness honest, with no reason to deceive?", "undercut"),
        ("Does the testimony agree with the other evidence?", "rebut"),
    ),
    "sign": (
        ("Is the sign reliable for this conclusion?", "undercut"),
        ("Does the sign have another cause?", "rebut"),
    ),
    "rule": (),
}
"""The critical questions of each scheme (the specification, section 11.2): each question,
and the way of the attack that it brings. A reading names a question by its number, and the
first question of a scheme has the number 1."""


def map_of(reading: Json) -> Json:
    """Return the map of a reading, with each section: a reading with no map has an empty one."""
    return EMPTY_MAP | (reading.get("map") or {})


def merged_map(old: Json, sent: Json, remove: Sequence[str]) -> Json:
    """Return a stored map with the map of a call.

    A proposition, a step or an attack of the call takes the place of the
    stored item with its id, and the ids in `remove` name stored items that
    go. The thesis of the call takes the place of the stored thesis. A
    proposition of the call has its gloss with no space at its two ends, and
    the kind `claim` if the call gives no kind. The items are then in the
    order of their ids.
    """
    sent_props: dict[str, Json] = sent.get("props") or {}
    old_props: dict[str, Json] = old["props"]
    new_props: dict[str, Json] = {
        name: {"gloss": str(prop["gloss"]).strip(" "), "kind": prop.get("kind") or "claim"}
        for name, prop in sent_props.items()
    }
    props = {
        name: prop
        for name, prop in old_props.items()
        if name not in remove and name not in new_props
    } | new_props
    found: Json = {"props": {name: props[name] for name in sorted(props)}}
    for section in ("steps", "attacks"):
        given: list[Json] = sent.get(section) or []
        new: list[Json] = [
            {name: value for name, value in item.items() if (name, value) not in ABSENT}
            for item in given
        ]
        ids = [item["id"] for item in new]
        kept = [item for item in old[section] if item["id"] not in remove and item["id"] not in ids]
        found[section] = sorted(kept + new, key=lambda item: item["id"])
    thesis = sent.get("thesis") or old.get("thesis")
    return found | ({"thesis": thesis} if thesis else {})


def normal_form(form: Json) -> Json:
    """Return the form of a proposition as a record stores it.

    A text has no space at its two ends. A proposition with no form has its
    reason. A form with no alternative, no liberty or no entry of its lexical
    map has no field for it, and an alternative with no reason has no field
    `why`.
    """
    if form["form"] is None:
        return {"form": None, "reason": str(form["reason"]).strip()}
    given_alts: list[Json] = form.get("alts") or []
    given_liberties: list[Json | str] = form.get("liberties") or []
    given_lex: list[Json] = form.get("lex") or []
    alts: list[Json] = [
        {"form": str(alt["form"]).strip(), "status": alt["status"]}
        | ({"why": alt["why"]} if alt.get("why") else {})
        for alt in given_alts
    ]
    liberties: list[Json | str] = [
        item if isinstance(item, str) else {"other": str(item["other"]).strip()}
        for item in given_liberties
    ]
    lex: list[Json] = [
        {"sym": entry["sym"], "implicit": True}
        if entry.get("implicit")
        else {"sym": entry["sym"], "para": entry["para"], "span": entry["span"]}
        for entry in given_lex
    ]
    result: Json = {"form": str(form["form"]).strip()}
    if alts:
        result["alts"] = alts
    if liberties:
        result["liberties"] = liberties
    if lex:
        result["lex"] = lex
    return result


def forms_of(reading: Json) -> Json:
    """Return layer L6 of a reading, with each section: a reading with no layer has none."""
    forms: Json = reading.get("forms") or EMPTY_FORMS
    return forms


def merged_forms(old: Json, sent: Json, gone: Collection[str], steps: Collection[str]) -> Json:
    """Return a stored layer L6 with the layer of a call.

    A symbol of the call takes the place of the stored symbol with its name,
    a form of the call takes the place of the stored form of its proposition,
    and the bridge premises of a step of the call take the place of the stored
    ones of this step. A stored form goes if its proposition is in `gone`, and
    stored bridge premises go if their step is in `steps`. A step with no
    bridge premise has no line. The symbols, the forms and the bridge premises
    are in the order of their names. A layer with no bridge premise has no
    field for them, and a signature with no modality has no field for them.
    """
    signature: Json = sent.get("sig") or {}
    sent_preds: Json = signature.get("preds") or {}
    sent_consts: Json = signature.get("consts") or {}
    sent_props: Json = sent.get("props") or {}
    old_props: Json = old["props"]
    preds: Json = old["sig"]["preds"] | {
        name: {"arity": pred["arity"], "say": str(pred["say"]).strip()}
        for name, pred in sent_preds.items()
    }
    consts: Json = old["sig"]["consts"] | {
        name: {"say": str(const["say"]).strip()} for name, const in sent_consts.items()
    }
    props: Json = {name: form for name, form in old_props.items() if name not in gone} | {
        name: normal_form(form) for name, form in sent_props.items()
    }
    old_bridges: Json = old.get("bridges") or {}
    sent_bridges: Json = sent.get("bridges") or {}
    bridges: Json = {name: texts for name, texts in old_bridges.items() if name not in steps} | {
        name: [str(text).strip() for text in texts] for name, texts in sent_bridges.items()
    }
    kept = {name: texts for name, texts in sorted(bridges.items()) if texts}
    sent_modals: Json = signature.get("modals") or {}
    old_modals: Json = old["sig"].get("modals") or {}
    modals: Json = old_modals | {
        name: {
            "frame": modality["frame"],
            "box": str(modality["box"]).strip(),
            "dia": str(modality["dia"]).strip(),
        }
        for name, modality in sent_modals.items()
    }
    declared = {"preds": dict(sorted(preds.items())), "consts": dict(sorted(consts.items()))}
    return {
        "sig": declared | ({"modals": dict(sorted(modals.items()))} if modals else {}),
        "props": dict(sorted(props.items())),
    } | ({"bridges": kept} if kept else {})


def unit_order(unit: Json) -> tuple[int, int, int, str]:
    """Return the key of the order of the units: paragraph, first word, the longer unit, id."""
    return (para_number(unit["para"]), unit["span"][0], -unit["span"][1], unit["id"])


def answer_order(key: str) -> tuple[int, int, int]:
    """Return the key of the order of the answers: the order of the obligations."""
    para, kind, word = key_parts(key)
    return (para_number(para), word, oblig.KINDS.index(kind))


def merged(stored: Json | None, sent: Json, remove: Sequence[str] = ()) -> Json:
    """Return the stored reading with the sections of a call.

    `sent` has the record of the reader and the sections of the call. An item
    of the call takes the place of the stored item with its id, and the ids in
    `remove` name stored items that go. The chains are then in the order of
    their ids, the units in the order of their words, and the answers in the
    order of the obligations. A reading with a map that is not empty has the
    field `map`, and a reading with a symbol or a form of layer L6 has the
    field `forms`. The stored form of a proposition goes with the proposition:
    with an id of `remove` that the call does not send as a proposition.
    """
    old: Json = stored or {"chains": [], "units": [], "answers": {}}
    chains: list[Json] = sent.get("chains") or []
    sent_units: list[Json] = sent.get("units") or []
    sent_answers: dict[str, Json] = sent.get("answers") or {}
    units = [normal_unit(unit) for unit in sent_units]
    answers = {key: normal_answer(answer) for key, answer in sent_answers.items()}

    def stays(name: str, new: Sequence[str]) -> bool:
        return name not in remove and name not in new

    chain_ids = [chain["id"] for chain in chains]
    unit_ids = [unit["id"] for unit in units]
    all_chains = [chain for chain in old["chains"] if stays(chain["id"], chain_ids)] + chains
    all_units = [unit for unit in old["units"] if stays(unit["id"], unit_ids)] + units
    old_answers: dict[str, Json] = old["answers"]
    all_answers = {
        key: answer for key, answer in old_answers.items() if stays(key, list(answers))
    } | answers
    gist = sent.get("gist") or old.get("gist")
    own = merged_map(map_of(old), sent.get("map") or {}, remove)
    sent_map: Json = sent.get("map") or {}
    sent_props: Json = sent_map.get("props") or {}
    sent_forms: Json = sent.get("forms") or {}
    given_steps: list[Json] = sent_map.get("steps") or []
    sent_steps = [step["id"] for step in given_steps]
    forms = merged_forms(
        forms_of(old),
        sent_forms,
        [name for name in remove if name not in sent_props],
        [name for name in remove if name not in sent_steps],
    )
    reviews = merged_reviews(old.get("reviews") or {}, sent.get("reviews") or {})
    return (
        {
            "reader": sent["reader"],
            "chains": sorted(all_chains, key=lambda chain: chain["id"]),
            "units": sorted(all_units, key=unit_order),
            "answers": {key: all_answers[key] for key in sorted(all_answers, key=answer_order)},
        }
        | ({"map": own} if own != EMPTY_MAP else {})
        | ({"forms": forms} if forms != EMPTY_FORMS else {})
        | ({"gist": gist} if gist else {})
        | ({"reviews": reviews} if reviews else {})
    )


def merged_reviews(old: Json, sent: Json) -> Json:
    """Return the stored reviews of a reading with the reviews of a call.

    The reviews are by the reader whose form they are about, and then by the
    proposition, in the order of the names. A review of the call takes the
    place of the stored review of the same form. The words that the reviewer
    read and the note have no space at their ends, and a review with no note
    has no field for it.
    """
    found: Json = {}
    for reader in sorted({*old, *sent}):
        ours: Json = old.get(reader) or {}
        theirs: Json = sent.get(reader) or {}
        both = ours | {
            prop: {"say": str(review["say"]).strip(), "answer": review["answer"]}
            | ({"note": note} if (note := str(review.get("note") or "").strip()) else {})
            for prop, review in theirs.items()
        }
        if both:
            found[reader] = {prop: both[prop] for prop in sorted(both)}
    return found


# ---------------------------------------------------------------- the form of a reading


def is_inside(text: Text, place: Place) -> bool:
    """Say whether a place has a word and is a place of a paragraph of the document."""
    para, start, stop = place
    return start < stop and para in text.sizes and stop <= text.sizes[para]


def shown(text: Text, place: Place) -> Place | None:
    """Return a place, if it is a place of the document."""
    return place if is_inside(text, place) else None


def starts_before(text: Text, first: Place, second: Place) -> bool:
    """Say whether a place starts before another place in the order of the text."""
    if first[0] not in text.order or second[0] not in text.order:
        return False
    a, b = text.order.index(first[0]), text.order.index(second[0])
    return a < b or (a == b and first[1] < second[1])


def first_word(key: str) -> Place:
    """Return the first word of the obligation of an id, as a place."""
    para, _, word = key_parts(key)
    return (para, word, word + 1)


def id_faults(text: Text, reading: Json) -> list[Fault]:
    """Return the faults of `READ-WF-ID`: an id that names more than one thing of a reading.

    The things are the chains, the units, and the items of the map: its
    propositions, its steps and its attacks.
    """
    own = map_of(reading)
    ids = [chain["id"] for chain in reading["chains"]] + [unit["id"] for unit in reading["units"]]
    ids += [*own["props"], *(step["id"] for step in own["steps"])]
    ids += [attack["id"] for attack in own["attacks"]]
    found: list[Fault] = []
    for name in unique([item for item in ids if ids.count(item) > 1]):
        places = [shown(text, place_of(unit)) for unit in reading["units"] if unit["id"] == name]
        found.append(
            Fault(
                "READ-WF-ID",
                "error",
                next((place for place in places if place), None),
                f'The id "{name}" names {ids.count(name)} things of the reading. An id names '
                "one chain, one unit or one item of the map.",
                {"id": name, "count": ids.count(name)},
                "Give each chain, each unit and each item of the map an id of its own.",
            )
        )
    return found


UNIT_REPAIR = "Give the unit in the field units, or correct the id."
CHAIN_REPAIR = "Give the chain in the field chains, or correct the id."
PROP_REPAIR = "Give the proposition in the field map.props, or correct the id."
STEP_REPAIR = "Give the step in the field map.steps, or correct the id."
MARKER_REPAIR = (
    "Give an answer of the type inference to the obligation, or give the step the marker null."
)


def step_place(text: Text, step: Json) -> Place | None:
    """Return the words of a step: the first word of its marker, if the text signals the step."""
    return shown(text, first_word(step["marker"])) if step["marker"] else None


def is_inference(reading: Json, key: str) -> bool:
    """Say whether a reading answers an obligation with an inference."""
    answer = reading["answers"].get(key)
    return answer is not None and answer.get("type") == "inference"


def map_faults(text: Text, reading: Json) -> list[Fault]:
    """Return the faults of `READ-WF-RESOLVE` for the map of a reading.

    A unit, a step, an attack and the thesis name propositions and steps that
    the map has. The context of a step is a unit of the reading. The marker
    of a step is an obligation that the reading answers with an inference. A
    slot of a step is the slot of one of its premises.
    """
    own = map_of(reading)
    props, steps = set(own["props"]), {step["id"] for step in own["steps"]}
    units = {unit["id"] for unit in reading["units"]}

    def no_prop(subject: str, named: tuple[str, str], place: Place | None, name: str) -> Fault:
        return Fault(
            "READ-WF-RESOLVE",
            "error",
            place,
            f'{subject} names the proposition "{name}", and the reading has no such proposition.',
            {named[0]: named[1], "id": name},
            PROP_REPAIR,
        )

    found = [
        no_prop(f'The unit "{unit["id"]}"', ("unit", unit["id"]), shown(text, place_of(unit)), name)
        for unit in reading["units"]
        for name in unique(unit.get("props", []))
        if name not in props
    ]
    for step in own["steps"]:
        place, name = step_place(text, step), step["id"]
        subject = f'The step "{name}"'
        found += [
            no_prop(subject, ("step", name), place, prop)
            for prop in unique([*step["prems"], step["concl"]])
            if prop not in props
        ]
        ctx = step["ctx"]
        if ctx != "root" and ctx not in units:
            message = f'{subject} has the context "{ctx}", and the reading has no unit "{ctx}".'
            evidence = {"step": name, "id": ctx}
            found.append(Fault("READ-WF-RESOLVE", "error", place, message, evidence, UNIT_REPAIR))
        marker = step["marker"]
        if marker and not is_inference(reading, marker):
            message = (
                f"{subject} has the marker {marker}, and the reading has no answer of the type "
                "inference to this obligation."
            )
            evidence = {"step": name, "obligation": marker}
            found.append(Fault("READ-WF-RESOLVE", "error", place, message, evidence, MARKER_REPAIR))
        for prop in sorted(step.get("slots", {})):
            if prop in step["prems"]:
                continue
            message = (
                f'{subject} gives a slot to the proposition "{prop}", which is no premise of '
                "the step."
            )
            evidence = {"step": name, "id": prop}
            found.append(Fault("READ-WF-RESOLVE", "error", place, message, evidence, SLOT_REPAIR))
    for attack in own["attacks"]:
        subject = f'The attack "{attack["id"]}"'
        found += [
            Fault(
                "READ-WF-RESOLVE",
                "error",
                None,
                f'{subject} names the step "{name}", and the reading has no such step.',
                {"attack": attack["id"], "id": name},
                STEP_REPAIR,
            )
            for name in unique([attack["src"], attack["tgt"]])
            if name not in steps
        ]
        if "on" in attack and attack["on"] not in props:
            found.append(no_prop(subject, ("attack", attack["id"]), None, attack["on"]))
    thesis = own.get("thesis")
    if thesis and thesis not in props:
        message = f'The map names the thesis "{thesis}", and the reading has no such proposition.'
        found.append(
            Fault("READ-WF-RESOLVE", "error", None, message, {"thesis": thesis}, PROP_REPAIR)
        )
    return found


def resolve_faults(text: Text, reading: Json) -> list[Fault]:
    """Return the faults of `READ-WF-RESOLVE`: a name of a unit or of a chain that names nothing."""
    units = {unit["id"] for unit in reading["units"]}
    chains = {chain["id"] for chain in reading["chains"]}
    found = [
        Fault(
            "READ-WF-RESOLVE",
            "error",
            shown(text, place_of(unit)),
            f'The unit "{unit["id"]}" has the context "{unit["ctx"]}", and the reading has no '
            f'unit "{unit["ctx"]}".',
            {"unit": unit["id"], "id": unit["ctx"]},
            UNIT_REPAIR,
        )
        for unit in reading["units"]
        if unit["ctx"] != "root" and unit["ctx"] not in units
    ]
    for key, answer in reading["answers"].items():
        kind = key_parts(key)[1]
        named_units = unique([name for body in bodies(answer) for name in body_units(kind, body)])
        named_chains = unique([name for body in bodies(answer) for name in body_chains(kind, body)])
        missing = [("unit", name, UNIT_REPAIR) for name in named_units if name not in units]
        missing += [("chain", name, CHAIN_REPAIR) for name in named_chains if name not in chains]
        found += [
            Fault(
                "READ-WF-RESOLVE",
                "error",
                shown(text, first_word(key)),
                f'The answer to {key} names the {what} "{name}", and the reading has no such '
                f"{what}.",
                {"obligation": key, "id": name},
                repair,
            )
            for what, name, repair in missing
        ]
    gist = reading.get("gist")
    if gist:
        named = unique([gist["thesis"], *gist["supports"], *gist["unargued"]])
        found += [
            Fault(
                "READ-WF-RESOLVE",
                "error",
                None,
                f'The gist names the unit "{name}", and the reading has no such unit.',
                {"gist": name},
                UNIT_REPAIR,
            )
            for name in named
            if name is not None and name not in units
        ]
    return found + map_faults(text, reading) + question_faults(text, reading)


def span_fault(text: Text, subject: str, named: tuple[str, str], place: Place) -> Fault | None:
    """Return the fault of `READ-WF-SPAN` for a place of a thing, if it is no place of the text."""
    para, start, stop = place
    span = f"[{start}, {stop})"
    if start >= stop:
        problem = f"the span {span}, which has no word."
    elif para not in text.sizes:
        problem = f"the words {span} of {para}, and the document has no such paragraph."
    elif stop > text.sizes[para]:
        size = text.sizes[para]
        problem = (
            f"the words {span} of {para}, and the paragraph has {size} "
            f"word{'' if size == 1 else 's'}."
        )
    else:
        return None
    return Fault(
        "READ-WF-SPAN",
        "error",
        None,
        f"{subject} has {problem}",
        {named[0]: named[1], "para": para, "start": start, "stop": stop},
        "Call words for the numbers of the words of the paragraph, and correct the span.",
    )


def span_faults(text: Text, reading: Json) -> list[Fault]:
    """Return the faults of `READ-WF-SPAN`: words that are no words of a paragraph of the text."""
    found: list[Fault | None] = []
    for chain in reading["chains"]:
        subject, named = f'The chain "{chain["id"]}"', ("chain", chain["id"])
        places = unique([place_of(item) for item in chain["mentions"]])
        found += [span_fault(text, subject, named, place) for place in places]
    for unit in reading["units"]:
        subject = f'The unit "{unit["id"]}"'
        found.append(span_fault(text, subject, ("unit", unit["id"]), place_of(unit)))
    for key, answer in reading["answers"].items():
        kind = key_parts(key)[1]
        places = unique([place for body in bodies(answer) for place in body_places(kind, body)])
        found += [
            span_fault(text, f"The answer to {key}", ("obligation", key), place) for place in places
        ]
    return [fault for fault in found if fault]


def ctx_faults(text: Text, reading: Json) -> list[Fault]:
    """Return the faults of `READ-WF-CTX`: a context that no supposition before the unit opens."""
    found: list[Fault] = []
    for unit in reading["units"]:
        openers = [other for other in reading["units"] if other["id"] == unit["ctx"]]
        if unit["ctx"] == "root" or not openers:
            continue
        opener = openers[0]
        start = f'The unit "{unit["id"]}" has the context "{opener["id"]}", and the unit '
        start += f'"{opener["id"]}" '
        if opener["force"] != "suppose":
            problem = (
                f'has the force "{opener["force"]}". Only a unit with the force "suppose" opens '
                "a context."
            )
        elif starts_before(text, place_of(opener), place_of(unit)):
            continue
        else:
            problem = (
                "does not start before it. A supposition opens a context for the units after it."
            )
        found.append(
            Fault(
                "READ-WF-CTX",
                "error",
                shown(text, place_of(unit)),
                start + problem,
                {"unit": unit["id"], "ctx": opener["id"]},
                "Give the context root, or the id of the supposition that is open.",
            )
        )
    for step in map_of(reading)["steps"]:
        openers = [other for other in reading["units"] if other["id"] == step["ctx"]]
        if step["ctx"] == "root" or not openers or openers[0]["force"] == "suppose":
            continue
        found.append(
            Fault(
                "READ-WF-CTX",
                "error",
                step_place(text, step),
                f'The step "{step["id"]}" has the context "{step["ctx"]}", and the unit '
                f'"{step["ctx"]}" has the force "{openers[0]["force"]}". Only a unit with the '
                'force "suppose" opens a context.',
                {"step": step["id"], "ctx": step["ctx"]},
                "Give the context root, or the id of the supposition that is open.",
            )
        )
    return found


def review_faults(reading: Json) -> list[Fault]:
    """Return the faults of `READ-WF-RESOLVE` for the reviews: a review of an own form."""
    name = reading["reader"]["id"]
    every: dict[str, dict[str, Json]] = reading.get("reviews") or {}
    own = every.get(name, {})
    return [
        Fault(
            "READ-WF-RESOLVE",
            "error",
            None,
            f'The reading of the reader "{name}" has a review of the form of the proposition '
            f'"{prop}" of this reader. A review is about the form of another reader.',
            {"prop": prop},
            "Give the review with the name of the reader who wrote the form.",
        )
        for prop in own
    ]


def reader_faults(reading: Json) -> list[Fault]:
    """Return the fault of `READ-WF-READER`: a fresh reader that saw more than a blind packet."""
    reader = reading["reader"]
    seen = [name for name in reader["saw"] if name not in PACKET]
    if reader["independence"] != "fresh" or not seen:
        return []
    names = ", ".join(f'"{name}"' for name in seen)
    return [
        Fault(
            "READ-WF-READER",
            "error",
            None,
            f'The record of the reader "{reader["id"]}" has the independence "fresh", and it '
            f"says that the reader saw {names}. A fresh reader sees only a blind packet: the "
            "text, the words and the syntax annotations.",
            {"saw": seen},
            "Give the independence shared, or correct the field saw.",
        )
    ]


def question_faults(text: Text, reading: Json) -> list[Fault]:
    """Return the faults of `READ-WF-RESOLVE` for the critical questions that the steps raise.

    A critical question is a question of the scheme of its step, so a step
    with no scheme raises none. The number of a question is not larger than
    the number of the questions of the scheme.
    """
    found: list[Fault] = []
    for step in map_of(reading)["steps"]:
        raised: list[int] = unique(step.get("raised", []))
        place, name = step_place(text, step), step["id"]
        if "scheme" not in step:
            if raised:
                message = (
                    f'The step "{name}" raises a critical question, and it has no scheme: the '
                    "critical questions are those of the scheme of a step."
                )
                repair = "Give the scheme of the step, or remove the field raised of the step."
                found.append(
                    Fault("READ-WF-RESOLVE", "error", place, message, {"step": name}, repair)
                )
            continue
        count = len(QUESTIONS[step["scheme"]])
        has = f"{count} critical question{'' if count == 1 else 's'}" if count else None
        for number in raised:
            if number <= count:
                continue
            message = (
                f'The step "{name}" raises the critical question {number}, and the scheme '
                f'"{step["scheme"]}" has {has or "no critical question"}.'
            )
            evidence = {"step": name, "question": number}
            repair = "Give the number of a critical question of the scheme of the step."
            found.append(Fault("READ-WF-RESOLVE", "error", place, message, evidence, repair))
    return found


def way_fault(name: str, way: str, premise: str | None) -> tuple[str, Json, str] | None:
    """Return what is wrong with the way of an attack and its premise: they do not agree.

    An attack that undermines names a premise, and no other attack names one.
    The result has a message, evidence and a repair.
    """
    if way == "undermine" and premise is None:
        message = (
            f'The attack "{name}" has the way "undermine", and it names no premise: an attack '
            "that undermines denies a premise of its target."
        )
        repair = "Give the premise in the field on of the attack, or give the attack another way."
        return message, {}, repair
    if way != "undermine" and premise is not None:
        message = (
            f'The attack "{name}" has the way "{way}", and it names the premise "{premise}": '
            "only an attack that undermines names a premise."
        )
        repair = "Remove the field on of the attack, or give the attack the way undermine."
        return message, {"id": premise}, repair
    return None


def attack_fault(own: Json, attack: Json) -> tuple[str, Json, str] | None:
    """Return what is wrong with the form of an attack: a message, evidence and a repair.

    An attack that undermines denies one premise of its target, and no step
    argues for this premise. Only such an attack names a premise. A target or
    a premise that the map does not have is a fault of the names, and no
    fault of the form of the attack.
    """
    name, way = attack["id"], attack["how"]
    premise: str | None = attack.get("on")
    if way != "undermine" or premise is None:
        return way_fault(name, way, premise)
    targets = [step for step in own["steps"] if step["id"] == attack["tgt"]]
    if not targets or premise not in own["props"]:
        return None
    subject = f'The attack "{name}" denies the premise "{premise}" of the step "{attack["tgt"]}"'
    arguing = [step["id"] for step in own["steps"] if step["concl"] == premise and step["prems"]]
    if premise not in targets[0]["prems"]:
        message = f"{subject}, and the step has no such premise."
        repair = "Name a premise of the step that the attack is on, or correct the step."
        return message, {"id": premise}, repair
    if arguing:
        message = (
            f'{subject}, and the step "{arguing[0]}" argues for this premise: an attack on a '
            "premise with an argument is an attack on the step of the argument."
        )
        repair = (
            f"Give the attack the target {arguing[0]}, with the way rebut and with no field on."
        )
        return message, {"id": premise, "step": arguing[0]}, repair
    return None


def attack_faults(reading: Json) -> list[Fault]:
    """Return the faults of `READ-WF-ATTACK`: an attack that does not have the form of its way."""
    own = map_of(reading)
    found: list[Fault] = []
    for attack in own["attacks"]:
        wrong = attack_fault(own, attack)
        if wrong is not None:
            message, evidence, repair = wrong
            named = {"attack": attack["id"]} | evidence
            found.append(Fault("READ-WF-ATTACK", "error", None, message, named, repair))
    return found


def signature_faults(reading: Json) -> list[Fault]:
    """Return the faults of `READ-WF-SIG`: the faults of the signature of the forms.

    A symbol is a predicate or a constant, and not the two. The template of a
    predicate has a place for each argument of the predicate, and no other
    place. Each template of a modality has the place `{0}`, and no other
    place.
    """
    signature = forms_of(reading)["sig"]
    found = [
        Fault(
            "READ-WF-SIG",
            "error",
            None,
            f'The signature has the symbol "{name}" as a predicate and as a constant. A symbol '
            "names one thing.",
            {"symbol": name},
            "Give the predicate or the constant another symbol.",
        )
        for name in signature["preds"]
        if name in signature["consts"]
    ]
    for name, pred in signature["preds"].items():
        arity, places = pred["arity"], logic.places_of(pred["say"])
        if set(places) == set(range(arity)):
            continue
        if arity == 0:
            needs = 'no place such as "{0}": the predicate has no argument.'
        elif arity == 1:
            needs = 'the place "{0}" for the argument of the predicate, and no other place.'
        else:
            needs = (
                f"a place for each of the {arity} arguments of the predicate, from "
                f'"{{0}}" to "{{{arity - 1}}}", and no other place.'
            )
        found.append(
            Fault(
                "READ-WF-SIG",
                "error",
                None,
                f'The template "{pred["say"]}" of the predicate "{name}" must have {needs}',
                {"symbol": name, "arity": arity},
                "Correct the template, or the number of the arguments of the predicate.",
            )
        )
    modals: Json = signature.get("modals") or {}
    for name, modality in modals.items():
        for field, what in (("box", "necessary"), ("dia", "possible")):
            template = str(modality[field])
            if set(logic.places_of(template)) != {0}:
                message = (
                    f'The template "{template}" of the field {field} of the modality "{name}" '
                    f'must have the place "{{0}}" for the thing that is {what}, and no other '
                    "place."
                )
                evidence = {"modality": name, "field": field}
                found.append(
                    Fault("READ-WF-SIG", "error", None, message, evidence, "Correct the template.")
                )
    return found


def text_faults(
    signature: Json, prop: str, place: Place | None, texts: Sequence[str]
) -> tuple[list[Fault], list[str]]:
    """Return the faults of `READ-WF-FORM` for the texts of the forms of a proposition.

    A text with a fault is no form of the language for the signature. The
    texts are the form of the proposition, and then its alternatives. The
    result has also the symbols of the texts that are forms.
    """
    found: list[Fault] = []
    symbols: list[str] = []
    for index, source in enumerate(texts):
        try:
            symbols += logic.symbols_of(logic.parse(signature, source))
        except logic.FormFault as fault:
            subject = (
                f'The form of the proposition "{prop}"'
                if index == 0
                else f'The alternative {index} of the form of the proposition "{prop}"'
            )
            message = (
                f"{subject} is no form of the language. {fault.message} The fault is at the "
                f'character {fault.place} of "{source}".'
            )
            evidence = {"prop": prop, "form": source, "at": fault.place}
            evidence |= {"alt": index} if index else {}
            repair = "Correct the text of the form, or the signature."
            found.append(Fault("READ-WF-FORM", "error", place, message, evidence, repair))
    return found, unique(symbols)


def lex_faults(
    text: Text, reading: Json, prop: str, place: Place | None, symbols: Sequence[str]
) -> list[Fault]:
    """Return the faults of the lexical map of the forms of a proposition.

    `READ-WF-RESOLVE`: an entry with a symbol that the signature does not
    have. `READ-WF-SPAN`: words that are no words of the document.
    `READ-WF-LEX`: a symbol of a form with no entry, and an entry whose words
    are in no unit that expresses the proposition. A proposition that the map
    does not have has no fault of the last sort. The forms of the proposition
    have the symbols `symbols`.
    """
    forms = forms_of(reading)
    declared = [*forms["sig"]["preds"], *forms["sig"]["consts"]]
    lex: list[Json] = forms["props"][prop].get("lex", [])
    subject = f'The lexical map of the proposition "{prop}"'
    found: list[Fault] = []
    for name in unique([entry["sym"] for entry in lex]):
        if name not in declared:
            message = f'{subject} names the symbol "{name}", and the signature has no such symbol.'
            repair = "Give the symbol in the field forms.sig, or correct the name."
            evidence = {"prop": prop, "symbol": name}
            found.append(Fault("READ-WF-RESOLVE", "error", place, message, evidence, repair))
    words = unique([place_of(entry) for entry in lex if "para" in entry])
    spans = [span_fault(text, subject, ("prop", prop), item) for item in words]
    found += [fault for fault in spans if fault]
    for name in symbols:
        if not any(entry["sym"] == name for entry in lex):
            message = (
                f'A form of the proposition "{prop}" has the symbol "{name}", and the lexical '
                "map of the proposition has no entry for it."
            )
            repair = (
                "Give the words that express the symbol in the field lex of the proposition, or "
                'give the symbol with "implicit": true.'
            )
            evidence = {"prop": prop, "symbol": name}
            found.append(Fault("READ-WF-LEX", "error", place, message, evidence, repair))
    for entry in unique(lex) if prop in map_of(reading)["props"] else []:
        if "para" not in entry or not is_inside(text, place_of(entry)):
            continue
        if expressed_in(reading["units"], prop, entry):
            continue
        para, (start, stop) = entry["para"], entry["span"]
        message = (
            f'{subject} gives the symbol "{entry["sym"]}" the words [{start}, {stop}) of '
            f"{para}, and these words are in no unit that expresses the proposition."
        )
        repair = (
            "Give words of a unit that expresses the proposition: a unit names the propositions "
            'that it expresses in its field props. Or give the symbol with "implicit": true.'
        )
        evidence = {"prop": prop, "symbol": entry["sym"]}
        evidence |= {"para": para, "start": start, "stop": stop}
        found.append(Fault("READ-WF-LEX", "error", place_of(entry), message, evidence, repair))
    return found


def forms_faults(text: Text, reading: Json) -> list[Fault]:
    """Return the faults of the forms of the propositions of a reading.

    `READ-WF-RESOLVE`: a form of a proposition that the map does not have.
    Then the faults of the texts of the forms and of the lexical map. A fault
    of the forms of a proposition is at the first unit that expresses the
    proposition.
    """
    forms = forms_of(reading)
    found: list[Fault] = []
    for prop, form in forms["props"].items():
        expressing = [unit for unit in reading["units"] if prop in unit.get("props", [])]
        place = shown(text, place_of(expressing[0])) if expressing else None
        texts = [] if form["form"] is None else [form["form"]]
        texts += [alt["form"] for alt in form.get("alts", [])]
        if prop not in map_of(reading)["props"]:
            message = (
                f'The section forms has a form of the proposition "{prop}", and the reading '
                "has no such proposition."
            )
            found.append(
                Fault("READ-WF-RESOLVE", "error", None, message, {"id": prop}, PROP_REPAIR)
            )
        faults, symbols = text_faults(forms["sig"], prop, place, texts)
        found += faults + lex_faults(text, reading, prop, place, symbols)
    return found


def bridge_faults(text: Text, reading: Json) -> list[Fault]:
    """Return the faults of the bridge premises of the steps of a reading.

    `READ-WF-RESOLVE`: bridge premises of a step that the map does not have.
    `READ-WF-FORM`: a text that is no form of the language for the signature.
    A fault of a bridge premise is at the first word of the marker of its
    step.
    """
    forms = forms_of(reading)
    steps = {step["id"]: step for step in map_of(reading)["steps"]}
    found: list[Fault] = []
    for name, texts in forms.get("bridges", {}).items():
        place = step_place(text, steps[name]) if name in steps else None
        if name not in steps:
            message = (
                f'The section forms has bridge premises for the step "{name}", and the reading '
                "has no such step."
            )
            found.append(
                Fault("READ-WF-RESOLVE", "error", None, message, {"id": name}, STEP_REPAIR)
            )
        for number, source in enumerate(texts, start=1):
            try:
                logic.parse(forms["sig"], source)
            except logic.FormFault as fault:
                message = (
                    f'The bridge premise {number} of the step "{name}" is no form of the '
                    f"language. {fault.message} The fault is at the character {fault.place} of "
                    f'"{source}".'
                )
                evidence = {"step": name, "form": source, "at": fault.place, "bridge": number}
                repair = "Correct the text of the form, or the signature."
                found.append(Fault("READ-WF-FORM", "error", place, message, evidence, repair))
    return found


def form_faults(text: Text, reading: Json) -> list[Fault]:
    """Return the faults of the checks `READ-WF-*` for a reading, in the order of the checks."""
    return (
        id_faults(text, reading)
        + resolve_faults(text, reading)
        + span_faults(text, reading)
        + ctx_faults(text, reading)
        + attack_faults(reading)
        + reader_faults(reading)
        + review_faults(reading)
        + signature_faults(reading)
        + forms_faults(text, reading)
        + bridge_faults(text, reading)
    )


# ---------------------------------------------------------------- units and obligations


def overlap_faults(reading: Json) -> list[Fault]:
    """Return the faults of `READ-COVER` for units that share words and are not nested."""
    units = reading["units"]
    found: list[Fault] = []
    for index, first in enumerate(units):
        for second in units[index + 1 :]:
            (a_start, a_stop), (b_start, b_stop) = first["span"], second["span"]
            apart = a_stop <= b_start or b_stop <= a_start
            nested = (a_start <= b_start and b_stop <= a_stop) or (
                b_start <= a_start and a_stop <= b_stop
            )
            if first["para"] != second["para"] or apart or nested:
                continue
            found.append(
                Fault(
                    "READ-COVER",
                    "error",
                    (first["para"], max(a_start, b_start), min(a_stop, b_stop)),
                    f'The units "{first["id"]}" and "{second["id"]}" share these words, and '
                    "neither has each word of the other. Two units share words only if one of "
                    "them is inside the other.",
                    {"fault": "overlap", "units": [first["id"], second["id"]]},
                    "Correct the span of one of the two units.",
                )
            )
    return found


def ante_faults(text: Text, obligations: Sequence[Json], reading: Json) -> list[Fault]:
    """Return the faults of `OBL-ANTE`: an antecedent that does not start before its word."""
    found: list[Fault] = []
    for item in obligations:
        answer = reading["answers"].get(item["id"])
        if answer is None or item["kind"] != "REF":
            continue
        word: Place = (item["para"], item["span"][0], item["span"][1])
        antes = unique(
            [
                place
                for body in bodies(answer)
                if body.get("cataphoric") is not True
                for place in body_places("REF", body)
            ]
        )
        found += [
            Fault(
                "OBL-ANTE",
                "error",
                word,
                f"The antecedent of this answer is the words [{ante[1]}, {ante[2]}) of "
                f"{ante[0]}, which do not start before the word. An antecedent starts before "
                "its word, unless the answer has the flag cataphoric.",
                {"obligation": item["id"], "para": ante[0], "start": ante[1], "stop": ante[2]},
                "Correct the antecedent, or give the flag cataphoric.",
            )
            for ante in antes
            if not starts_before(text, ante, word)
        ]
    return found


def order_faults(obligations: Sequence[Json], reading: Json) -> list[Fault]:
    """Return the faults of `OBL-ORDER`: an order that names a word that is no item.

    The order of an answer to an obligation of the kind `SCOPE`, and of each
    alternative of it, names items of the obligation by their first words.
    """
    found: list[Fault] = []
    for item in obligations:
        answer = reading["answers"].get(item["id"])
        if answer is None or item["kind"] != "SCOPE":
            continue
        firsts = [span[0] for span in item["items"]]
        listed = ", ".join(str(word) for word in firsts)
        for order in unique([body["order"] for body in bodies(answer)]):
            if all(word in firsts for word in order):
                continue
            found.append(
                Fault(
                    "OBL-ORDER",
                    "error",
                    (item["para"], item["span"][0], item["span"][1]),
                    f"The order {', '.join(str(word) for word in order)} of this answer names "
                    "a word that is no scope-bearing item of the sentence. The first words of "
                    f"the items are: {listed}.",
                    {
                        "obligation": item["id"],
                        "order": [str(word) for word in order],
                        "items": [str(word) for word in firsts],
                    },
                    "Give an order of the first words of two items or more.",
                )
            )
    return found


def sense_faults(obligations: Sequence[Json], reading: Json) -> list[Fault]:
    """Return the faults of `OBL-SENSE`: a sense that the term of the obligation does not have.

    An answer to an obligation of the kind `TERM`, and each alternative of
    it, can name a sense that the lexicon gives to the term.
    """
    found: list[Fault] = []
    for item in obligations:
        answer = reading["answers"].get(item["id"])
        if answer is None or item["kind"] != "TERM":
            continue
        senses: list[str] = item.get("senses", [])
        named = unique([body["sense"] for body in bodies(answer) if body["type"] == "sense"])
        listed = (
            f"The senses of the term are: {', '.join(senses)}."
            if senses
            else "The lexicon gives no senses to this term."
        )
        found += [
            Fault(
                "OBL-SENSE",
                "error",
                (item["para"], item["span"][0], item["span"][1]),
                f'The sense "{sense}" of this answer is no sense of the term "{item["term"]}". '
                + listed,
                {"obligation": item["id"], "sense": sense, "senses": senses},
                "Give a sense of the term, or an answer of the type defined or background.",
            )
            for sense in named
            if sense not in senses
        ]
    return found


def unknown_faults(text: Text, obligations: Sequence[Json], reading: Json) -> list[Fault]:
    """Return the faults of `OBL-UNKNOWN`: an answer to no obligation of the document."""
    known = {item["id"] for item in obligations if item["kind"] != "UNIT"}
    found: list[Fault] = []
    for key in reading["answers"]:
        if key in known:
            continue
        para, _, word = key_parts(key)
        there = para in text.sizes and word < text.sizes[para]
        found.append(
            Fault(
                "OBL-UNKNOWN",
                "warn",
                (para, word, word + 1) if there else None,
                f"The answer to {key} is an answer to no obligation: the document has no "
                "obligation with this id.",
                {"obligation": key},
                "Call obligations for the ids, and correct the id or remove the answer.",
            )
        )
    return found


def state_of(reading: Json, item: Json) -> str:
    """Return what a reading does with an obligation: `answered`, `na` or `open`.

    The units of the reading answer an obligation of the kind `UNIT`: a unit
    that shares a word with its words.
    """
    start, stop = item["span"]
    if item["kind"] == "UNIT":
        shares = any(
            unit["para"] == item["para"] and unit["span"][0] < stop and start < unit["span"][1]
            for unit in reading["units"]
        )
        return "answered" if shares else "open"
    answer = reading["answers"].get(item["id"])
    if answer is None:
        return "open"
    return "na" if "na" in answer else "answered"


def tally(obligations: Sequence[Json], reading: Json) -> list[Json]:
    """Return the numbers of a reading for each kind of obligation that the document has."""
    states = [(item["kind"], state_of(reading, item)) for item in obligations]
    return [
        {
            "kind": kind,
            "total": sum(1 for name, _ in states if name == kind),
            "na": states.count((kind, "na")),
            "open": states.count((kind, "open")),
        }
        for kind in oblig.KINDS
        if any(name == kind for name, _ in states)
    ]


# ---------------------------------------------------------------- the findings of a reading


def gaps_in(para: oblig.Para, units: Sequence[tuple[int, int]]) -> list[tuple[int, int, str]]:
    """Return the gaps of some units in a paragraph: the words, and the form of a clause head.

    A sentence with a word and with no unit is a gap, with no form. In each
    other sentence, the head of a clause that is in no unit is a gap.
    """
    rows = para.rows or []
    heads = [row for row in rows if syntax.is_clause_head(rows, row)]
    found: list[tuple[int, int, str]] = []
    for sentence in para.sentences:
        if sentence.words == 0:
            continue
        if not any(start < sentence.stop and sentence.start < stop for start, stop in units):
            found.append((sentence.start, sentence.stop, ""))
            continue
        found += [
            (head.word, head.word + 1, head.form)
            for head in heads
            if sentence.start <= head.word < sentence.stop
            and not any(start <= head.word < stop for start, stop in units)
        ]
    return found


def gap_faults(
    views: Sequence[tuple[oblig.Para, oblig.Para, str | None]], reading: Json
) -> list[Fault]:
    """Return the faults of `READ-COVER` for the gaps of the units of a reading.

    `views` has, for each paragraph in text order, its view with the syntax
    annotation in force, its view with no annotation, and the reader of the
    annotation. The check asks for the paragraphs that the reading reads. A
    gap that the view with no annotation does not have rests on the annotation.
    """
    scope = scope_of(reading)
    found: list[Fault] = []
    for view, plain, annotator in views:
        if view.id not in scope:
            continue
        units = [
            (unit["span"][0], unit["span"][1])
            for unit in reading["units"]
            if unit["para"] == view.id
        ]
        before = {(start, stop) for start, stop, _ in gaps_in(plain, units)}
        for start, stop, head in gaps_in(view, units):
            rests = () if (start, stop) in before or annotator is None else (annotator,)
            if head:
                found.append(
                    Fault(
                        "READ-COVER",
                        "error",
                        (view.id, start, stop),
                        f'The head "{head}" of a clause is in no unit. The head of each clause '
                        "is in the unit of its clause, or in the unit of a clause that this "
                        "clause is a part of.",
                        {"fault": "clause", "head": head},
                        "Give a unit that has this word, or correct the span of the unit of "
                        "its clause.",
                        rests,
                    )
                )
            else:
                found.append(
                    Fault(
                        "READ-COVER",
                        "error",
                        (view.id, start, stop),
                        "No unit has a word of this sentence. Each sentence has one unit at least.",
                        {"fault": "sentence"},
                        "Give a unit for the words of the sentence.",
                        rests,
                    )
                )
    return found


def open_faults(
    obligations: Sequence[Json],
    by_syntax: Mapping[str, str],
    reading: Json,
) -> list[Fault]:
    """Return the faults of `OBL-OPEN`: an obligation with no answer, where the reading reads.

    `by_syntax` has the obligations that rest on a syntax annotation: the id,
    and the reader of the annotation. The check `READ-COVER` reports an open
    obligation of the kind `UNIT`.
    """
    scope = scope_of(reading)
    return [
        Fault(
            "OBL-OPEN",
            "error",
            (item["para"], item["span"][0], item["span"][1]),
            f"This obligation of the kind {item['kind']} has no answer: {item['question']}",
            {"obligation": item["id"], "kind": item["kind"]},
            "Give an answer with the id of the obligation, or a reason for no answer.",
            (by_syntax[item["id"]],) if item["id"] in by_syntax else (),
        )
        for item in obligations
        if item["para"] in scope and item["kind"] != "UNIT" and state_of(reading, item) == "open"
    ]


def step_faults(obligations: Sequence[Json], reading: Json) -> list[Fault]:
    """Return the faults of `READ-INFER-NOSTEP`: an inference with no step in the map.

    In a reading with a map, each obligation that the reading answers with an
    inference is the marker of one step at least. A reading with no map has
    no layer L5, and so no such fault.
    """
    own = map_of(reading)
    if own == EMPTY_MAP:
        return []
    markers = {step["marker"] for step in own["steps"]}
    return [
        Fault(
            "READ-INFER-NOSTEP",
            "error",
            (item["para"], item["span"][0], item["span"][1]),
            f"The answer to {item['id']} is an inference, and no step of the map has this "
            "obligation as its marker. Each inference of a reading with a map has a step.",
            {"obligation": item["id"]},
            "Give a step with this marker in the field map.steps.",
        )
        for item in obligations
        if is_inference(reading, item["id"]) and item["id"] not in markers
    ]


def reading_faults(
    text: Text,
    views: Sequence[tuple[oblig.Para, oblig.Para, str | None]],
    obligations: Sequence[Json],
    by_syntax: Mapping[str, str],
    reading: Json,
) -> list[Fault]:
    """Return the faults of a stored reading for a document: tier T2.

    A reading that is not well-formed has the faults of its form only. A
    well-formed reading has those of the units that overlap, of the gaps, of
    the open obligations, of the inferences with no step, of the antecedents,
    of the orders, of the senses and of the answers to no obligation.
    """
    form = form_faults(text, reading)
    if form:
        return form
    return (
        overlap_faults(reading)
        + gap_faults(views, reading)
        + open_faults(obligations, by_syntax, reading)
        + step_faults(obligations, reading)
        + ante_faults(text, obligations, reading)
        + order_faults(obligations, reading)
        + sense_faults(obligations, reading)
        + unknown_faults(text, obligations, reading)
    )


# ---------------------------------------------------------------- a stored reading


def scope_of(reading: Json) -> list[str]:
    """Return the paragraphs that a reading reads, in the order of their numbers.

    A reading reads the paragraphs in which it has a unit or the answer to an
    obligation. The checks of the reading ask for each answer in these
    paragraphs only.
    """
    found = [unit["para"] for unit in reading["units"]]
    found += [key_parts(key)[0] for key in reading["answers"]]
    return sorted(unique(found), key=para_number)


def named_paras(reading: Json) -> list[str]:
    """Return the paragraphs that a reading names, in the order of their numbers.

    These are the paragraphs of its units, of the mentions of its chains, of
    its answers, of the words that its answers name, and of the words of the
    lexical maps of its forms.
    """
    found = [unit["para"] for unit in reading["units"]]
    found += [item["para"] for chain in reading["chains"] for item in chain["mentions"]]
    for key, answer in reading["answers"].items():
        para, kind, _ = key_parts(key)
        found.append(para)
        found += [place[0] for body in bodies(answer) for place in body_places(kind, body)]
    found += [
        entry["para"]
        for form in forms_of(reading)["props"].values()
        for entry in form.get("lex", [])
        if "para" in entry
    ]
    return sorted(unique(found), key=para_number)


def expressed_in(units: Sequence[Json], prop: str, entry: Json) -> bool:
    """Say whether the words of an entry of a lexical map are in a unit of a proposition.

    The unit expresses the proposition `prop`, and it has each word of the
    entry.
    """
    start, stop = entry["span"]
    return any(
        prop in unit.get("props", [])
        and unit["para"] == entry["para"]
        and unit["span"][0] <= start
        and stop <= unit["span"][1]
        for unit in units
    )


def without(reading: Json, stale: Sequence[str]) -> Json:
    """Return a reading without the items of some paragraphs, and what names a removed item.

    A unit in the context of a removed supposition goes, and so does an answer
    that names a removed unit or chain, or words of a removed paragraph. A
    chain goes if each of its mentions is removed, and a gist goes if its
    thesis is removed. A step of the map goes if the answer to its marker or
    the unit of its context is removed, and an attack goes with each of its
    two steps. A proposition stays. The form of a proposition goes if words
    of its lexical map are in a removed paragraph, or if the words were in a
    unit that expresses the proposition and are in no such unit now.
    """
    chains = [
        chain | {"mentions": [item for item in chain["mentions"] if item["para"] not in stale]}
        for chain in reading["chains"]
        if not chain["mentions"] or any(item["para"] not in stale for item in chain["mentions"])
    ]
    units = [unit for unit in reading["units"] if unit["para"] not in stale]
    while True:
        ids = {unit["id"] for unit in units}
        kept = [unit for unit in units if unit["ctx"] == "root" or unit["ctx"] in ids]
        if len(kept) == len(units):
            break
        units = kept
    unit_ids = {unit["id"] for unit in units}
    chain_ids = {chain["id"] for chain in chains}

    def stays(key: str, answer: Json) -> bool:
        para, kind, _ = key_parts(key)
        return para not in stale and all(
            all(place[0] not in stale for place in body_places(kind, body))
            and all(name in unit_ids for name in body_units(kind, body))
            and all(name in chain_ids for name in body_chains(kind, body))
            for body in bodies(answer)
        )

    result = reading | {
        "chains": chains,
        "units": units,
        "answers": {
            key: answer for key, answer in reading["answers"].items() if stays(key, answer)
        },
    }
    if "map" in reading:
        own = map_of(reading)
        steps = [
            step
            for step in own["steps"]
            if (step["marker"] is None or step["marker"] in result["answers"])
            and (step["ctx"] == "root" or step["ctx"] in unit_ids)
        ]
        step_ids = {step["id"] for step in steps}
        attacks = [
            attack
            for attack in own["attacks"]
            if attack["src"] in step_ids and attack["tgt"] in step_ids
        ]
        left = own | {"steps": steps, "attacks": attacks}
        result = {name: value for name, value in result.items() if name != "map"}
        if left != EMPTY_MAP:
            result["map"] = left
    if "forms" in reading:
        before: list[Json] = reading["units"]
        had = {step["id"] for step in map_of(reading)["steps"]}
        has = {step["id"] for step in map_of(result)["steps"]}
        bridges = {
            name: texts
            for name, texts in reading["forms"].get("bridges", {}).items()
            if name in has or name not in had
        }
        forms = {name: part for name, part in reading["forms"].items() if name != "bridges"} | {
            "props": {
                name: form
                for name, form in reading["forms"]["props"].items()
                if all(
                    "para" not in entry
                    or (
                        entry["para"] not in stale
                        and (
                            not expressed_in(before, name, entry)
                            or expressed_in(units, name, entry)
                        )
                    )
                    for entry in form.get("lex", [])
                )
            }
        }
        forms |= {"bridges": bridges} if bridges else {}
        result = {name: value for name, value in result.items() if name != "forms"}
        if forms != EMPTY_FORMS:
            result["forms"] = forms
    gist = reading.get("gist")
    if gist and (gist["thesis"] is None or gist["thesis"] in unit_ids):
        result["gist"] = gist | {
            "supports": [name for name in gist["supports"] if name in unit_ids],
            "unargued": [name for name in gist["unargued"] if name in unit_ids],
        }
    else:
        result.pop("gist", None)
    return result


def reading_of(record: Json) -> Json:
    """Return the reading of the record of a stored reading."""
    return {name: value for name, value in record.items() if name not in {"schema", "paras"}}


def current(record: Json, stamp_of: Callable[[str], str | None]) -> tuple[Json, list[str]]:
    """Return the part of a stored reading that is current for a text, and the stale paragraphs.

    A paragraph is stale if the text has no such paragraph, or if its stamp is
    not the stamp of the record.
    """
    reading = reading_of(record)
    stale = [
        para
        for para in named_paras(reading)
        if stamp_of(para) is None or record["paras"].get(para) != stamp_of(para)
    ]
    return without(reading, stale), stale


def stamped(reading: Json, stamp_of: Callable[[str], str | None], schema: str) -> Json:
    """Return the record of a reading: the reading with the stamps of its paragraphs."""
    stamps = {para: stamp_of(para) for para in named_paras(reading) if stamp_of(para) is not None}
    return {"schema": schema, "paras": stamps} | reading
