"""The comparison of two readings, derived a second time in plain Python.

The model works on the JSON form of a reading and of an intent sheet. It does
not read a source: the caller gives the paragraphs of the document in the
order of the text, the obligations of the document, and a function that
writes a place with its words. So the model has the rules of the
specification, section 9.4, and no rule about tokens or triggers.

The rules: where the answers of two readers to one obligation agree (`REF`,
`CONN`, `ATTR`, `QUEST`); which units of two readers align, and where aligned
units agree; where two readers agree about the thesis; where a reading agrees
with the intent sheet of the author; the finding of each item in which the two
sides differ; the finding of each answer with a live alternative, which rests
on its reading alone; and the comparisons of a version.
"""

from collections.abc import Callable, Sequence
from typing import Any

from tests import oracle_reading as reading

Json = dict[str, Any]
Place = reading.Place
PlaceText = Callable[[Place], str]
"""A function that writes a place with its words, as in `p01 [16, 17) "something"`."""

SHEET = "intent"
"""The name of the intent sheet as a side of a comparison."""
RULED = ("REF", "CONN", "ATTR", "QUEST", "SCOPE", "MODAL")
"""The kinds of obligation with a rule of agreement for their answers."""
ITEM_KINDS = (*RULED, "UNIT", "STEP", "THESIS")
"""The kinds of items with a rate of agreement, in the order of a result."""
KINDS = (
    *ITEM_KINDS,
    "STANCE",
    "PROM",
    "BACK",
    "QUANT",
    "NEGC",
    "TERM",
    "DEF",
    "CMP",
    "EX",
    "QUOTE",
    "CITE",
    "RANGE",
)
"""The kinds of items that a request can name."""
UNCOMMITTED = ("suppose", "question", "quote")
"""The forces of a unit that the author does not assert."""
NO_GIST = "no gist"
"""What a reading with no gist says about the thesis: nothing."""


# ---------------------------------------------------------------- places


def shared(first: Place, second: Place) -> int:
    """Return the number of words that two places of one paragraph share."""
    if first[0] != second[0]:
        return 0
    return max(0, min(first[2], second[2]) - max(first[1], second[1]))


def shares_part(part: tuple[int, int], first: Place, second: Place) -> bool:
    """Say whether two places share a part of the longer one at least: `part` is a fraction."""
    longer = max(first[2] - first[1], second[2] - second[1])
    return longer > 0 and shared(first, second) * part[1] >= longer * part[0]


def aligns(first: Place, second: Place) -> bool:
    """Say whether two places align: they share one half of the longer one at least."""
    return shares_part((1, 2), first, second)


# ---------------------------------------------------------------- answers


def nearest_mention(
    text: reading.Text, mentions: Sequence[Place], word: Place, *, cataphoric: bool
) -> Place | None:
    """Return the mention of a chain that is nearest to a word.

    This is the last mention that starts before the word, or the first mention
    that starts after it for a cataphoric reference.
    """
    best: Place | None = None
    for mention in mentions:
        if cataphoric:
            on_side = reading.starts_before(text, word, mention)
            nearer = best is None or reading.starts_before(text, mention, best)
        else:
            on_side = reading.starts_before(text, mention, word)
            nearer = best is None or reading.starts_before(text, best, mention)
        if on_side and nearer:
            best = mention
    return best


def ref_view(
    text: reading.Text, source: Json, word: Place, body: Json
) -> tuple[str, Place | None] | None:
    """Return what an answer to a reference says about its word, for a comparison.

    The view is the words that the word depends on, or the type of an answer
    that names no words. An answer that names a chain with no mention on the
    side of the antecedent gives `nothing`. An answer that names a chain that
    the reading does not have has no view.
    """
    kind = body["type"]
    if kind == "chain":
        chain = next((item for item in source["chains"] if item["id"] == body["chain"]), None)
        if chain is None:
            return None
        mentions = [reading.place_of(item) for item in chain["mentions"]]
        found = nearest_mention(text, mentions, word, cataphoric=bool(body.get("cataphoric")))
        return ("words", found) if found else ("nothing", None)
    if kind in {"bound", "discourse"}:
        return ("words", reading.place_of(body["ante" if kind == "bound" else "range"]))
    return (kind, None)


def views_agree(first: tuple[str, Place | None], second: tuple[str, Place | None]) -> bool:
    """Say whether two views of one word agree.

    Two views agree if they have the same type that names no words, or if
    their words share one word at least.
    """
    if first[1] is not None and second[1] is not None:
        return shared(first[1], second[1]) > 0
    return first[0] == second[0] and first[1] is None and second[1] is None


def answer_differences(
    text: reading.Text, sources: tuple[Json, Json], obligation: Json, answers: tuple[Json, Json]
) -> list[str] | None:
    """Return the parts in which two answers to one obligation differ, by name.

    The result is empty if the answers agree, and `None` for a kind with no
    rule of agreement. `sources` are the readings of the two answers.
    """
    kind = obligation["kind"]
    one, other = answers
    found: list[str] | None = None
    if kind not in RULED:
        found = None
    elif "na" in one and "na" in other:
        found = [] if one["na"] == other["na"] else ["reason"]
    elif "na" in one or "na" in other:
        found = ["answer"]
    elif kind == "REF":
        word = (obligation["para"], obligation["span"][0], obligation["span"][0] + 1)
        views = (ref_view(text, sources[0], word, one), ref_view(text, sources[1], word, other))
        if views[0] is not None and views[1] is not None:
            found = [] if views_agree(views[0], views[1]) else ["referent"]
    elif kind in {"CONN", "QUEST"}:
        part = "relation" if kind == "CONN" else "type"
        found = [] if one["type"] == other["type"] else [part]
    elif kind == "SCOPE":
        found = [] if one["order"] == other["order"] else ["order"]
    elif kind == "MODAL":
        found = [] if one["modality"] == other["modality"] else ["modality"]
    else:
        extents = (reading.place_of(one["extent"]), reading.place_of(other["extent"]))
        found = [
            *([] if one["holder"] == other["holder"] else ["holder"]),
            *([] if one["endorse"] == other["endorse"] else ["endorse"]),
            *([] if shares_part((4, 5), *extents) else ["extent"]),
        ]
    return found


# ---------------------------------------------------------------- what a side says


def side_text(place_text: PlaceText, side: Any) -> str:  # noqa: ANN401 - an id or a place
    """Return a side of a relation as text: a unit, or some words."""
    return f"the unit {side}" if isinstance(side, str) else place_text(reading.place_of(side))


def term_summary(body: Json) -> str:
    """Return the body of an answer to an obligation of the kind `TERM` as text."""
    if body["type"] == "defined":
        return f"the sense that the unit {body['unit']} defines"
    return f"the sense {body['sense']}" if body["type"] == "sense" else "a background term"


def optional_summary(kind: str, body: Json) -> str:
    """Return the body of an answer as text, for a kind whose answer has one value or `null`.

    These are the kinds `NEGC`, `EX`, `QUOTE`, `CITE` and `RANGE`.
    """
    if kind == "QUOTE":
        source = body["source"]
        return f"a quotation of the source {source}" if source else "a quotation with no source"
    if kind == "CITE":
        cited = body["claim"]
        return (
            f"a citation for the claim of the unit {cited}"
            if cited
            else "a citation for no claim of the text"
        )
    if kind == "NEGC":
        claim = body["claim"]
        who = f"the unit {claim} puts forward" if claim else "nobody puts forward"
        return f"a denial of a claim that {who}"
    if kind == "EX":
        general = body["general"]
        return (
            f"an example of the claim of the unit {general}"
            if general
            else "an example of no claim of the text"
        )
    scale = body["scale"]
    return f'a range on the scale "{scale}"' if scale else "two ends with no scale"


def plain_summary(kind: str, body: Json) -> str | None:
    """Return the body of an answer as text, for a kind whose answer names no words.

    These are the kinds `STANCE`, `QUEST`, `PROM`, `MODAL`, `QUANT`, `NEGC`,
    `TERM`, `EX`, `QUOTE`, `CITE` and `RANGE`. The result is `None` for each
    other kind.
    """
    found: str | None = None
    if kind == "STANCE":
        found = f"support by {', '.join(body['support'])}" if body["support"] else "no support"
    elif kind == "QUEST" and body["type"] == "rhetorical":
        found = f"a rhetorical question that asserts {body['asserts']}"
    elif kind == "QUEST":
        answer = body["answer"]
        found = "an open question, " + (f"with the answer {answer}" if answer else "with no answer")
    elif kind == "PROM":
        delivered = body["delivered"]
        where = (
            "not delivered"
            if delivered is None
            else "delivered outside the text"
            if delivered == "outside"
            else f"delivered by {delivered}"
        )
        found = f'a promise of "{body["gloss"]}", {where}'
    elif kind == "MODAL":
        found = f"the modality {body['modality']}"
    elif kind == "QUANT":
        found = f'the force {body["force"]}, of the domain "{body["domain"]}"'
    elif kind == "TERM":
        found = term_summary(body)
    elif kind in {"NEGC", "EX", "QUOTE", "CITE", "RANGE"}:
        found = optional_summary(kind, body)
    return found


def order_summary(place_text: PlaceText, obligation: Json, order: Sequence[int]) -> str:
    """Return an order of scope as text: each item with its words and its first word.

    A word that is the first word of no item of the obligation has its number
    only.
    """
    named: list[str] = []
    for word in order:
        item = next((span for span in obligation["items"] if span[0] == word), None)
        quote = ""
        if item is not None:
            where = f"{obligation['para']} [{item[0]}, {item[1]})"
            quote = place_text((obligation["para"], item[0], item[1])).removeprefix(where).strip()
        named.append(f"{quote} ({word})" if quote else f"({word})")
    return f"the order {', '.join(named)}"


def reference_summary(place_text: PlaceText, source: Json, body: Json) -> str:
    """Return the body of an answer to an obligation of the kind `REF` as text."""
    if body["type"] == "chain":
        chain = next((item for item in source["chains"] if item["id"] == body["chain"]), None)
        label = f' "{chain["label"]}"' if chain else ""
        return f"the chain {body['chain']}{label}" + (
            ", cataphoric" if body.get("cataphoric") else ""
        )
    if body["type"] == "bound":
        return f"bound by {place_text(reading.place_of(body['ante']))}"
    if body["type"] == "discourse":
        return f"the part of the text {place_text(reading.place_of(body['range']))}"
    return str(body["type"])


def body_summary(place_text: PlaceText, source: Json, obligation: Json, body: Json) -> str:  # noqa: PLR0911 - one form for each kind of answer
    """Return the body of an answer to an obligation as text."""
    kind = obligation["kind"]
    plain = plain_summary(kind, body)
    if plain is not None:
        return plain
    if kind == "SCOPE":
        return order_summary(place_text, obligation, body["order"])
    if kind == "REF":
        return reference_summary(place_text, source, body)
    if kind == "CONN":
        if body["type"] == "inference":
            return f"inference from {', '.join(body['from'])} to {body['to']}, {body['mode']}"
        if body["type"] == "none":
            return "no relation"
        sources = ", ".join(side_text(place_text, side) for side in body["from"])
        return f"{body['type']} from {sources} to {side_text(place_text, body['to'])}"
    if kind == "DEF":
        return {
            "unique": "definite as the one thing of its kind",
            "familiar": "definite as a thing that the reader knows",
        }.get(body["type"]) or (
            f"definite by a bridge from {place_text(reading.place_of(body['anchor']))}"
        )
    if kind == "CMP":
        standard = body["standard"]
        named = (
            f'"{standard}"' if isinstance(standard, str) else place_text(reading.place_of(standard))
        )
        return f"a comparison with {named}"
    if kind == "ATTR":
        extent = place_text(reading.place_of(body["extent"]))
        return (
            f"the holder {body['holder']}, the endorsement {body['endorse']}, the extent {extent}"
        )
    target = body["target"]
    return "a pointer at " + ("nothing" if target is None else side_text(place_text, target))


def answer_summary(place_text: PlaceText, source: Json, obligation: Json, answer: Json) -> str:
    """Return an answer to an obligation as text."""
    if "na" in answer:
        return f"no answer ({answer['na']})"
    return body_summary(place_text, source, obligation, answer)


def live_alts(
    place_text: PlaceText, source: Json, obligation: Json, answer: Json | None
) -> list[str]:
    """Return the live alternatives of an answer to an obligation, as text."""
    if answer is None or "na" in answer:
        return []
    alts: list[Json] = answer.get("alts") or []
    return [
        body_summary(place_text, source, obligation, alt) for alt in alts if alt["status"] == "live"
    ]


def unit_summary(place_text: PlaceText, unit: Json) -> str:
    """Return a unit as text: its id, its words, its force, its holder and its endorsement."""
    start = (
        f"the unit {unit['id']} at {place_text(reading.place_of(unit))}, with the force "
        f"{unit['force']}"
    )
    if "endorse" in unit:
        return f"{start}, the holder {unit['holder']} and the endorsement {unit['endorse']}"
    return f"{start} and the holder {unit['holder']}"


def item_of(
    kind: str, place: Place | None, topic: str, sides: tuple[str, str], differ: list[str]
) -> Json:
    """Return one item of a comparison: a thing that the two sides speak about."""
    return {
        "kind": kind,
        "place": place,
        "topic": topic,
        "first": sides[0],
        "second": sides[1],
        "differ": differ,
    }


# ---------------------------------------------------------------- two readings


def best_aligned(place: Place, units: Sequence[Json]) -> Json | None:
    """Return the unit that aligns best with a place, if a unit aligns with it.

    Of the units that align with the place, this is the one that shares the
    most words with it, and the first of them in the order of the list.
    """
    best: Json | None = None
    for unit in units:
        if not aligns(place, reading.place_of(unit)):
            continue
        if best is None or shared(place, reading.place_of(unit)) > shared(
            place, reading.place_of(best)
        ):
            best = unit
    return best


def unit_pairs(first: Json, second: Json) -> tuple[list[tuple[Json, Json]], int, int]:
    """Return the pairs of aligned units of two readings, and the numbers of the other units.

    The comparison is for the paragraphs that the two readers read. Each unit
    is in a pair with the unit of the other reading that aligns best with it.
    The numbers count the units of each reading with no aligned unit.
    """
    common = [para for para in reading.scope_of(first) if para in reading.scope_of(second)]
    mine = [unit for unit in first["units"] if unit["para"] in common]
    theirs = [unit for unit in second["units"] if unit["para"] in common]
    pairs: list[tuple[Json, Json]] = []
    alone = [0, 0]
    for unit in mine:
        partner = best_aligned(reading.place_of(unit), theirs)
        if partner is None:
            alone[0] += 1
        else:
            pairs.append((unit, partner))
    for unit in theirs:
        partner = best_aligned(reading.place_of(unit), mine)
        if partner is None:
            alone[1] += 1
        elif (partner, unit) not in pairs:
            pairs.append((partner, unit))
    return pairs, alone[0], alone[1]


def expressing(source: Json, prop: str) -> list[Json]:
    """Return the units of a reading that express a proposition."""
    return [unit for unit in source["units"] if prop in unit.get("props", [])]


def props_align(sources: tuple[Json, Json], mine: str, theirs: str) -> bool:
    """Say whether a proposition of a first reading aligns with one of a second reading.

    They align if a unit that expresses the one aligns with a unit that
    expresses the other. A proposition that no unit expresses aligns with
    nothing.
    """
    return any(
        aligns(reading.place_of(unit), reading.place_of(other))
        for unit in expressing(sources[0], mine)
        for other in expressing(sources[1], theirs)
    )


def premises_agree(sources: tuple[Json, Json], mine: Json, theirs: Json) -> bool:
    """Say whether the sets of premises of two steps of two readings are equal.

    Each premise of a step has a premise of the other step that aligns with
    it.
    """
    return all(
        any(props_align(sources, prem, other) for other in theirs["prems"])
        for prem in mine["prems"]
    ) and all(
        any(props_align(sources, prem, other) for prem in mine["prems"])
        for other in theirs["prems"]
    )


def step_pairs(first: Json, second: Json) -> list[tuple[Json, Json]]:
    """Return the pairs of steps of two readings whose conclusions align.

    The partner of a step is, of the steps of the other reading whose
    conclusion aligns with its conclusion, the first one with the same
    premises, or the first one. The pairs of the steps of the first reading
    come first.
    """
    sources = (first, second)
    mine: list[Json] = reading.map_of(first)["steps"]
    theirs: list[Json] = reading.map_of(second)["steps"]
    pairs: list[tuple[Json, Json]] = []
    for step in mine:
        found = [item for item in theirs if props_align(sources, step["concl"], item["concl"])]
        same = [item for item in found if premises_agree(sources, step, item)]
        if found:
            pairs.append((step, (same or found)[0]))
    for step in theirs:
        found = [item for item in mine if props_align(sources, item["concl"], step["concl"])]
        same = [item for item in found if premises_agree(sources, item, step)]
        if found and ((same or found)[0], step) not in pairs:
            pairs.append(((same or found)[0], step))
    return pairs


def step_summary(source: Json, step: Json) -> str:
    """Return a step as text, with the gloss of each of its propositions."""
    props: dict[str, Json] = reading.map_of(source)["props"]

    def named(name: str) -> str:
        return f'{name} "{props[name]["gloss"]}"' if name in props else name

    prems = ", ".join(named(name) for name in step["prems"]) or "no premise"
    return f"the step {step['id']} from {prems} to {named(step['concl'])}"


def step_item(first: Json, second: Json, pair: tuple[Json, Json]) -> Json:
    """Return the item about two steps of two readings whose conclusions align.

    The item is at the words of the first unit of the first reading that
    expresses the conclusion and aligns with a unit of the conclusion of the
    second reading.
    """
    one, other = pair
    theirs = [reading.place_of(unit) for unit in expressing(second, other["concl"])]
    place = next(
        reading.place_of(unit)
        for unit in expressing(first, one["concl"])
        if any(aligns(reading.place_of(unit), found) for found in theirs)
    )
    differ = [] if premises_agree((first, second), one, other) else ["premises"]
    said = (step_summary(first, one), step_summary(second, other))
    return item_of("STEP", place, f"the steps {one['id']} and {other['id']}", said, differ)


def thesis_of(source: Json) -> Place | str | None:
    """Return what a reading says about the thesis.

    The result is the words of the thesis unit, `None` if the reader can name
    no thesis, and `NO_GIST` if the reading has no gist.
    """
    if "gist" not in source:
        return NO_GIST
    name = source["gist"]["thesis"]
    unit = next((item for item in source["units"] if item["id"] == name), None)
    return reading.place_of(unit) if unit else None


def thesis_item(place_text: PlaceText, first: Place | None, second: Place | None) -> Json:
    """Return the item about the thesis of two sides that each say something about it."""
    agree = aligns(first, second) if first is not None and second is not None else first == second
    texts = tuple("no thesis" if place is None else place_text(place) for place in (first, second))
    return item_of(
        "THESIS", first or second, "the thesis", (texts[0], texts[1]), [] if agree else ["thesis"]
    )


def compare_readings(
    text: reading.Text,
    place_text: PlaceText,
    obligations: Sequence[Json],
    first: Json,
    second: Json,
) -> Json:
    """Return the comparison of two readings: the items, and the numbers of the other units."""
    items: list[Json] = []
    for obligation in obligations:
        kind = obligation["kind"]
        one = first["answers"].get(obligation["id"])
        other = second["answers"].get(obligation["id"])
        if one is None or other is None:
            continue
        differ = answer_differences(text, (first, second), obligation, (one, other))
        if differ is None:
            continue
        said = (
            answer_summary(place_text, first, obligation, one),
            answer_summary(place_text, second, obligation, other),
        )
        place = (obligation["para"], obligation["span"][0], obligation["span"][1])
        items.append(item_of(kind, place, f"the answer to {obligation['id']}", said, differ))
    pairs, first_only, second_only = unit_pairs(first, second)
    for one, other in pairs:
        differ = [name for name in ("force", "holder") if one[name] != other[name]]
        said = (unit_summary(place_text, one), unit_summary(place_text, other))
        topic = f"the units {one['id']} and {other['id']}"
        items.append(item_of("UNIT", reading.place_of(one), topic, said, differ))
    items += [step_item(first, second, pair) for pair in step_pairs(first, second)]
    theses = (thesis_of(first), thesis_of(second))
    if not isinstance(theses[0], str) and not isinstance(theses[1], str):
        items.append(thesis_item(place_text, theses[0], theses[1]))
    return {
        "first": first["reader"]["id"],
        "second": second["reader"]["id"],
        "items": items,
        "first_only": first_only,
        "second_only": second_only,
    }


# ---------------------------------------------------------------- the sheet and a reading


def claim_differences(unit: Json) -> list[str]:
    """Return the parts in which a unit differs from a claim that the author holds at its words.

    The author asserts a claim of the sheet. So the unit is no supposition, no
    question and no quotation; a reported view has the endorsement `yes`; and
    another unit has the holder `author`.
    """
    if unit["force"] in UNCOMMITTED:
        return ["force"]
    if unit["force"] == "report":
        return [] if unit.get("endorse") == "yes" else ["endorse"]
    return [] if unit["holder"] == "author" else ["holder"]


def sheet_referents(
    text: reading.Text,
    place_text: PlaceText,
    obligations: Sequence[Json],
    sheet: Json,
    source: Json,
) -> list[Json]:
    """Return the items about the referents of a sheet that a reading answers."""
    items: list[Json] = []
    for obligation in obligations:
        answer = source["answers"].get(obligation["id"])
        referent = sheet["referents"].get(obligation["id"])
        if answer is None or referent is None:
            continue
        if "na" in answer:
            differ: list[str] | None = ["answer"]
        else:
            word = (obligation["para"], obligation["span"][0], obligation["span"][0] + 1)
            view = ref_view(text, source, word, answer)
            wanted = ("words", reading.place_of(referent))
            differ = None if view is None else [] if views_agree(wanted, view) else ["referent"]
        if differ is None:
            continue
        said = (
            place_text(reading.place_of(referent)),
            answer_summary(place_text, source, obligation, answer),
        )
        place = (obligation["para"], obligation["span"][0], obligation["span"][1])
        topic = f"the answer to {obligation['id']}"
        items.append(item_of(obligation["kind"], place, topic, said, differ))
    return items


def support_items(place_text: PlaceText, sheet: Json, source: Json) -> list[Json]:
    """Return the items about the support of the claims of the intent sheet.

    The author says that some claims support a claim. If the claim and each
    of these claims have a place in a paragraph that the reader reads, the
    author states a step. A reader with a map has a step for it: its
    conclusion is at a unit that aligns with the place of the claim, and its
    premises are at units that align with the places of the supports, as
    sets. The partner of the claim is the first such step with these
    premises, or the first such step. A reader with no map has no item.
    """
    own = reading.map_of(source)
    if own == reading.EMPTY_MAP:
        return []
    scope = reading.scope_of(source)
    places = {
        claim["id"]: reading.place_of(claim["at"])
        for claim in sheet["claims"]
        if "id" in claim and "at" in claim and claim["at"]["para"] in scope
    }

    def is_at(prop: str, words: Place) -> bool:
        return any(aligns(reading.place_of(unit), words) for unit in expressing(source, prop))

    items: list[Json] = []
    for number, claim in enumerate(sheet["claims"], 1):
        supports: list[str] = claim.get("supported_by") or []
        located = "at" in claim and claim["at"]["para"] in scope
        if not located or not supports or any(name not in places for name in supports):
            continue
        place = reading.place_of(claim["at"])
        wanted = [places[name] for name in supports]

        def agrees(step: Json, wanted: Sequence[Place] = wanted) -> bool:
            return all(
                any(is_at(prem, words) for prem in step["prems"]) for words in wanted
            ) and all(any(is_at(prem, words) for words in wanted) for prem in step["prems"])

        found = [step for step in own["steps"] if is_at(step["concl"], place)]
        same = [step for step in found if agrees(step)]
        name = f'the claim "{claim["id"]}"' if "id" in claim else f"the claim {number}"
        said = (
            f"the support by {', '.join(place_text(words) for words in wanted)}",
            step_summary(source, (same or found)[0]) if found else "no step to these words",
        )
        differ = ["step"] if not found else [] if same else ["premises"]
        items.append(item_of("STEP", place, f"the support of {name}", said, differ))
    return items


def compare_sheet(
    text: reading.Text,
    place_text: PlaceText,
    obligations: Sequence[Json],
    sheet: Json,
    source: Json,
) -> Json:
    """Return the comparison of the intent sheet with a reading.

    The items are the referents, the claims with a place and an aligned unit,
    the paragraphs of the opponents, the support of the claims, and the
    thesis. The number counts the claims with a place in a paragraph that the
    reader reads and with no aligned unit.
    """
    items = sheet_referents(text, place_text, obligations, sheet, source)
    scope = reading.scope_of(source)
    placed = 0
    for number, claim in enumerate(sheet["claims"], 1):
        if "at" not in claim or claim["at"]["para"] not in scope:
            continue
        placed += 1
        place = reading.place_of(claim["at"])
        unit = best_aligned(place, source["units"])
        if unit is None:
            continue
        placed -= 1
        topic = f'the claim "{claim["id"]}"' if "id" in claim else f"the claim {number}"
        said = (
            f"a claim of the author at {place_text(place)}",
            unit_summary(place_text, unit),
        )
        items.append(item_of("UNIT", place, topic, said, claim_differences(unit)))
    for opponent in sheet["opponents"]:
        for para in reading.unique(opponent["paras"]):
            units = [unit for unit in source["units"] if unit["para"] == para]
            if not units:
                continue
            holders = reading.unique([unit["holder"] for unit in units])
            place = (
                para,
                min(unit["span"][0] for unit in units),
                max(unit["span"][1] for unit in units),
            )
            name = f'the view of the opponent "{opponent["id"]}"'
            count = f"{len(units)} unit{'' if len(units) == 1 else 's'}"
            noun = "holder" if len(holders) == 1 else "holders"
            said = (name, f"{count} with the {noun} {', '.join(holders)}")
            differ = [] if any(holder != "author" for holder in holders) else ["holder"]
            items.append(item_of("UNIT", place, f"{name} in {para}", said, differ))
    items += support_items(place_text, sheet, source)
    wanted = sheet.get("thesis", {}).get("at")
    found = thesis_of(source)
    if wanted is not None and not isinstance(found, str):
        items.append(thesis_item(place_text, reading.place_of(wanted), found))
    return {
        "first": SHEET,
        "second": source["reader"]["id"],
        "items": items,
        "first_only": placed,
        "second_only": 0,
    }


# ---------------------------------------------------------------- the result


def rates(items: Sequence[Json]) -> list[Json]:
    """Return the agreement for each kind: the number of its items, and of those that agree."""
    found: list[Json] = []
    for kind in ITEM_KINDS:
        compared = [item for item in items if item["kind"] == kind]
        agreed = sum(1 for item in compared if not item["differ"])
        found.append({"kind": kind, "compared": len(compared), "agreed": agreed})
    return found


def agreement_text(items: Sequence[Json], kinds: Sequence[str]) -> str:
    """Return the agreement of some items for some kinds as text, as in `REF 2 of 3`."""
    compared = [rate for rate in rates(items) if rate["kind"] in kinds and rate["compared"]]
    if not compared:
        return "no item that a rule compares"
    return ", ".join(f"{rate['kind']} {rate['agreed']} of {rate['compared']}" for rate in compared)


def sides_text(comparison: Json) -> str:
    """Return the two sides of a comparison in a sentence."""
    first, second = comparison["first"], comparison["second"]
    if first == SHEET:
        return f"the intent sheet and the reading of {second}"
    if first == second:
        return f"the reading of {first} and the same reading"
    return f"the readings of {first} and {second}"


def side_name(name: str, *, at_start: bool = False) -> str:
    """Return the name of a side in a sentence: the intent sheet, or a reader."""
    article = "The" if at_start else "the"
    return f"{article} intent sheet" if name == SHEET else f"{article} reader {name}"


READINGS_REPAIR = (
    "Read the words again. If a reading is wrong, correct the reading, or set the status "
    "reading-error. If the words can say the two things, revise the text."
)
"""The repair of a finding about the readings of readers."""
SHEET_REPAIR = (
    "Read the words again. If the reading is wrong, correct the reading, or set the status "
    "reading-error. If the words do not say what the intent sheet says, revise the text."
)
"""The repair of a finding about the intent sheet and a reading."""


def faults(comparison: Json) -> list[reading.Fault]:
    """Return the findings of a comparison: one for each item in which the two sides differ.

    A finding is a warning of the check `DIFF-<KIND>`. It rests on the
    readings of the two sides; the intent sheet is no reading.
    """
    first = side_name(comparison["first"], at_start=True)
    second = side_name(comparison["second"], at_start=True)
    readers = tuple(
        name
        for name in reading.unique([comparison["first"], comparison["second"]])
        if name != SHEET
    )
    found: list[reading.Fault] = []
    for item in comparison["items"]:
        if not item["differ"]:
            continue
        message = (
            f"{first} and {side_name(comparison['second'])} do not agree about {item['topic']}. "
            f"{first}: {item['first']}. {second}: {item['second']}. "
            f"Differences: {', '.join(item['differ'])}."
        )
        evidence = {
            "about": item["topic"],
            "a": item["first"],
            "b": item["second"],
            "differ": item["differ"],
        }
        repair = SHEET_REPAIR if comparison["first"] == SHEET else READINGS_REPAIR
        found.append(
            reading.Fault(
                f"DIFF-{item['kind']}", "warn", item["place"], message, evidence, repair, readers
            )
        )
    return found


def live_faults(
    place_text: PlaceText, obligations: Sequence[Json], source: Json
) -> list[reading.Fault]:
    """Return the findings of the live alternatives of a reading.

    An answer with a live alternative is a finding of its reading alone: the
    reader says that a careful reader could take the words in a second way.
    """
    name = source["reader"]["id"]
    found: list[reading.Fault] = []
    for obligation in obligations:
        kind = obligation["kind"]
        answer = source["answers"].get(obligation["id"])
        alts = live_alts(place_text, source, obligation, answer)
        if answer is None or not alts:
            continue
        primary = answer_summary(place_text, source, obligation, answer)
        topic = f"the answer to {obligation['id']}"
        message = (
            f"{side_name(name, at_start=True)} has a live alternative for {topic}: "
            f"{'; or '.join([primary, *alts])}."
        )
        place = (obligation["para"], obligation["span"][0], obligation["span"][1])
        evidence = {"about": topic, "a": primary, "alternatives": alts}
        found.append(
            reading.Fault(
                f"DIFF-{kind}", "warn", place, message, evidence, READINGS_REPAIR, (name,)
            )
        )
    return found


def comparisons_of(
    text: reading.Text,
    place_text: PlaceText,
    obligations: Sequence[Json],
    sheet: Json | None,
    readings: Sequence[Json],
) -> list[Json]:
    """Return the comparisons of a version.

    These are the intent sheet with each reading, and then each two readings.
    `readings` are the well-formed readings of the version, in the order of
    the names of their readers.
    """
    found: list[Json] = []
    if sheet is not None:
        found += [
            compare_sheet(text, place_text, obligations, sheet, source) for source in readings
        ]
    for place, first in enumerate(readings):
        found += [
            compare_readings(text, place_text, obligations, first, second)
            for second in readings[place + 1 :]
        ]
    return found
