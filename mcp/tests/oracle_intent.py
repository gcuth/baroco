"""The intent sheet, derived a second time in plain Python.

The model works on the JSON form of a sheet. It does not read a source: the
caller gives the paragraphs of the document, the number of words of each,
and the ids of the obligations of the kind `REF`. So the model has the rules
of the specification, section 9.3, and of the checks `READ-INTENT-*`: an id
names one claim or one opponent, each name names something, and each place
is a place of the document.
"""

from collections.abc import Callable, Collection, Sequence
from typing import Any

from tests import oracle_reading as reading

Json = dict[str, Any]


def normal(sheet: Json) -> Json:
    """Return the parts of a sheet as a record has them.

    A record has each part but the thesis, which it has if the author gave
    one. A place that the author did not give has no field, and a claim with
    no support has no field for it. The referents are in the order of the
    obligations.
    """

    def placed(item: Json, fields: Json) -> Json:
        return fields | ({"at": item["at"]} if item.get("at") is not None else {})

    def claim_of(claim: Json) -> Json:
        named: Json = {"id": claim["id"]} if claim.get("id") is not None else {}
        support: Json = {"supported_by": claim["supported_by"]} if claim.get("supported_by") else {}
        return placed(claim, named | {"gloss": claim["gloss"]} | support)

    thesis: Json | None = sheet.get("thesis")
    claims: list[Json] = sheet.get("claims") or []
    referents: Json = sheet.get("referents") or {}
    opponents: list[Json] = sheet.get("opponents") or []
    terms: dict[str, str] = sheet.get("terms") or {}
    found: Json = {} if thesis is None else {"thesis": placed(thesis, {"gloss": thesis["gloss"]})}
    return found | {
        "claims": [claim_of(claim) for claim in claims],
        "referents": {key: referents[key] for key in sorted(referents, key=reading.answer_order)},
        "opponents": list(opponents),
        "terms": dict(sorted(terms.items())),
    }


def claim_name(claim: Json, place: int) -> tuple[str, Any]:
    """Return the name of a claim in a message and in the evidence.

    The name is the id of the claim, or its number in the sheet from 1 if it has no id.
    """
    if "id" in claim:
        return f'The claim "{claim["id"]}"', claim["id"]
    return f"The claim {place + 1}", place + 1


def repeated(what: str, ids: list[str]) -> list[reading.Fault]:
    """Return the faults of `READ-INTENT-ID` for the ids of the things of one kind."""
    return [
        reading.Fault(
            "READ-INTENT-ID",
            "error",
            None,
            f'The id "{name}" names {ids.count(name)} {what}s of the intent sheet. An id names '
            f"one {what}.",
            {"id": name, "count": ids.count(name)},
            f"Give each {what} an id of its own.",
        )
        for name in reading.unique(ids)
        if ids.count(name) > 1
    ]


def resolve_faults(text: reading.Text, refs: Collection[str], sheet: Json) -> list[reading.Fault]:
    """Return the faults of `READ-INTENT-RESOLVE`: each name of the sheet that names nothing.

    A claim is supported by other claims of the sheet. An opponent has
    paragraphs of the document. A referent is for an obligation of the kind
    `REF` that the document has: `refs` has the ids of these obligations.
    """
    ids = [claim["id"] for claim in sheet["claims"] if "id" in claim]
    found: list[reading.Fault] = []
    for place, claim in enumerate(sheet["claims"]):
        subject, name = claim_name(claim, place)
        at = reading.shown(text, reading.place_of(claim["at"])) if "at" in claim else None
        for support in reading.unique(claim.get("supported_by", [])):
            if support == claim.get("id"):
                message = (
                    f'{subject} has the support "{support}": a claim does not support the '
                    "claim itself."
                )
                repair = "Remove the id from the field supported_by."
            elif support not in ids:
                message = (
                    f'{subject} has the support "{support}", and the intent sheet has no claim '
                    f'"{support}".'
                )
                repair = "Give the claim in the field claims, or correct the id."
            else:
                continue
            evidence = {"claim": name, "id": support}
            found.append(
                reading.Fault("READ-INTENT-RESOLVE", "error", at, message, evidence, repair)
            )
    for opponent in sheet["opponents"]:
        found += [
            reading.Fault(
                "READ-INTENT-RESOLVE",
                "error",
                None,
                f'The opponent "{opponent["id"]}" has the paragraph {para}, and the document '
                "has no such paragraph.",
                {"opponent": opponent["id"], "para": para},
                "Give the ids of paragraphs of the document.",
            )
            for para in reading.unique(opponent["paras"])
            if para not in text.sizes
        ]
    found += [
        reading.Fault(
            "READ-INTENT-RESOLVE",
            "error",
            reading.shown(text, reading.first_word(key)),
            f"The intent sheet has a referent for {key}, and the document has no such obligation.",
            {"obligation": key},
            "Call obligations with the kind REF for the ids of the obligations, and correct "
            "the id.",
        )
        for key in sheet["referents"]
        if key not in refs
    ]
    return found


def span_faults(text: reading.Text, sheet: Json) -> list[reading.Fault]:
    """Return the faults of `READ-INTENT-SPAN`: each place of the sheet that the document lacks."""
    places: list[tuple[str, Json, Json]] = []
    if "at" in sheet.get("thesis", {}):
        places.append(("The thesis", {}, sheet["thesis"]["at"]))
    for place, claim in enumerate(sheet["claims"]):
        subject, name = claim_name(claim, place)
        if "at" in claim:
            places.append((subject, {"claim": name}, claim["at"]))
    places += [
        (f"The referent for {key}", {"obligation": key}, at)
        for key, at in sheet["referents"].items()
    ]
    found: list[reading.Fault] = []
    for subject, named, at in places:
        para, start, stop = reading.place_of(at)
        fault = reading.span_fault(text, subject, ("", ""), (para, start, stop))
        if fault is not None:
            evidence = named | {"para": para, "start": start, "stop": stop}
            found.append(
                reading.Fault(
                    "READ-INTENT-SPAN", "error", None, fault.message, evidence, fault.repair
                )
            )
    return found


def form_faults(text: reading.Text, refs: Collection[str], sheet: Json) -> list[reading.Fault]:
    """Return the faults of the checks `READ-INTENT-*` for the parts of a sheet.

    `sheet` has the parts as a record has them. A sheet with no fault is well-formed.
    """
    ids = [claim["id"] for claim in sheet["claims"] if "id" in claim]
    opponents = [opponent["id"] for opponent in sheet["opponents"]]
    return (
        repeated("claim", ids)
        + repeated("opponent", opponents)
        + resolve_faults(text, refs, sheet)
        + span_faults(text, sheet)
    )


def named_paras(sheet: Json) -> list[str]:
    """Return the paragraphs whose words a sheet names, in the order of their numbers.

    These are the paragraphs of the places of the thesis, of the claims and of
    the referents, and those of the obligations of the referents.
    """
    found: list[str] = []
    if "at" in sheet.get("thesis", {}):
        found.append(sheet["thesis"]["at"]["para"])
    found += [claim["at"]["para"] for claim in sheet["claims"] if "at" in claim]
    for key, at in sheet["referents"].items():
        found += [reading.key_parts(key)[0], at["para"]]
    return sorted(set(found), key=reading.para_number)


def stamped(sheet: Json, stamp_of: Callable[[str], str | None], schema: str) -> Json:
    """Return the record of a sheet: its parts with the stamps of the paragraphs that it names."""
    stamps = {para: stamp_of(para) for para in named_paras(sheet) if stamp_of(para) is not None}
    return {"schema": schema, "paras": stamps} | sheet


def counts(sheet: Json) -> Json:
    """Return the numbers of the parts of a sheet, as a response has them."""
    return {"thesis": "thesis" in sheet} | {
        name: len(sheet[name]) for name in ("claims", "referents", "opponents", "terms")
    }


def size_text(sheet: Json) -> str:
    """Return the numbers of the parts of a sheet as text."""

    def counted(name: str) -> str:
        return f"{len(sheet[name + 's'])} {name}{'' if len(sheet[name + 's']) == 1 else 's'}"

    parts = [counted(name) for name in ("claim", "referent", "opponent", "term")]
    return f"{'a' if 'thesis' in sheet else 'no'} thesis, {', '.join(parts)}"


def without(sheet: Json, stale: Sequence[str], gone: Sequence[str]) -> Json:
    """Return a sheet without its places in stale paragraphs and without the paragraphs `gone`.

    A thesis or a claim keeps its gloss and loses its place. A referent goes
    if its word or its antecedent is in a stale paragraph. An opponent loses
    each paragraph that the document does not have, and an opponent with no
    paragraph goes.
    """

    def kept(item: Json) -> Json:
        lost = "at" in item and item["at"]["para"] in stale
        return {name: value for name, value in item.items() if not (lost and name == "at")}

    found = dict(sheet)
    if "thesis" in sheet:
        found["thesis"] = kept(sheet["thesis"])
    found["claims"] = [kept(claim) for claim in sheet["claims"]]
    found["referents"] = {
        key: at
        for key, at in sheet["referents"].items()
        if reading.key_parts(key)[0] not in stale and at["para"] not in stale
    }
    opponents = [
        opponent | {"paras": [para for para in opponent["paras"] if para not in gone]}
        for opponent in sheet["opponents"]
    ]
    found["opponents"] = [opponent for opponent in opponents if opponent["paras"]]
    return found


def current(record: Json, stamp_of: Callable[[str], str | None]) -> tuple[Json, list[str]]:
    """Return the part of a stored sheet that is current, and its stale paragraphs.

    A paragraph whose words the sheet names is stale if the document has no
    such paragraph, or if its stamp is not the stamp of the record. A
    paragraph of an opponent is stale if the document has no such paragraph.
    """
    sheet = {name: value for name, value in record.items() if name not in {"schema", "paras"}}
    stale = [
        para
        for para in named_paras(sheet)
        if stamp_of(para) is None or stamp_of(para) != record["paras"].get(para)
    ]
    gone = [
        para
        for opponent in sheet["opponents"]
        for para in opponent["paras"]
        if stamp_of(para) is None
    ]
    return without(sheet, stale, gone), sorted({*stale, *gone}, key=reading.para_number)


def state(record: Json | None, stamp_of: Callable[[str], str | None]) -> tuple[Json, str]:
    """Return the state of the sheet of a version, as a response has it and as a line of text.

    A version with no stored sheet has the state `absent`. A stored sheet has
    the numbers of the parts of its current part, and its stale paragraphs.
    """
    if record is None:
        return {"state": "absent"}, "Intent sheet: none."
    sheet, stale = current(record, stamp_of)
    found = {"state": "stale" if stale else "current", "counts": counts(sheet), "stale": stale}
    end = f"; stale for {', '.join(stale)}." if stale else "."
    return found, f"Intent sheet: {size_text(sheet)}{end}"
