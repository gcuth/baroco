"""Each file in `schema/` is a valid schema, and examples show what it accepts and rejects.

A format that a subcommand reads or writes has its examples in the golden
cases. The requests of the golden cases show what a request schema accepts and
rejects (see `test_golden.py`). The responses of the golden cases show what a
response schema accepts, and each of `RESPONSE_FAULTS` is such a response with
one change that the schema must reject. Each other format has example files in
`fixtures/schema/<format>/valid` and `fixtures/schema/<format>/invalid`.
"""

import copy
import json
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest
from jsonschema import Draft202012Validator

from baroco_mcp import SCHEMA
from tests.golden import SCHEMAS, expected, subcommands
from tests.helpers import REPO
from tests.schemas import DIALECT, ID_PREFIX, faults

EXAMPLES = REPO / "fixtures" / "schema"

Json = dict[str, Any]
Change = Callable[[Json], object]

OF_SUBCOMMANDS = sorted(
    f"{subcommand}.{side}" for subcommand in subcommands() for side in ("request", "response")
)
"""The formats that a subcommand reads or writes."""

# The common definitions have no instance of their own.
WITH_EXAMPLES = sorted(name for name in SCHEMAS if name not in {"common", *OF_SUBCOMMANDS})

MINIMUM = 2
"""The number of examples of each kind that a format must have."""


def rule_of(response: Json, rule: str) -> Json:
    """Return the entry of a rule in the rule list of a response."""
    (found,) = [entry for entry in response["rules"] if entry["id"] == rule]
    entry: Json = found
    return entry


TOPIC: Json = {"schema": SCHEMA, "topic": "usage", "text": "# Usage of baroco\n"}
"""The response of `guide` for a topic. The golden cases do not hold the text of a topic."""

CERTIFIED: Json = expected("certify", "worked-example", "import Baroco\n")
"""A response of `certify` with a file: the golden file has no text of the file."""

RESPONSE_FAULTS: list[tuple[str, Json, str, Change]] = [
    ("guide", expected("guide", "index"), "index-with-topic", lambda r: r.update(topic="usage")),
    ("guide", TOPIC, "topic-without-text", lambda r: r.pop("text")),
    ("guide", TOPIC, "topic-with-first-call", lambda r: r.update(first_call={})),
    (
        "guide",
        expected("guide", "index"),
        "topic-of-the-index-with-no-sections",
        lambda r: r["topics"][0].pop("sections"),
    ),
    ("guide", expected("guide", "section"), "section-with-no-name", lambda r: r.update(section="")),
    (
        "guide",
        expected("guide", "section"),
        "section-with-the-list-of-topics",
        lambda r: r.update(topics=[]),
    ),
    ("words", expected("words", "one-paragraph"), "no-text", lambda r: r.pop("text")),
    (
        "words",
        expected("words", "one-paragraph"),
        "word-records",
        lambda r: r["paras"][0].update(words=[{"w": 0, "form": "It"}]),
    ),
    (
        "source_put",
        expected("source_put", "text-of-a-source"),
        "no-number-of-words",
        lambda r: r.pop("words"),
    ),
    (
        "source_put",
        expected("source_put", "text-of-a-source"),
        "text-with-no-word",
        lambda r: r.update(words=0),
    ),
    (
        "syntax_parse",
        expected("syntax_parse", "words-for-a-parser"),
        "no-words-for-the-parser",
        lambda r: r.pop("parse"),
    ),
    (
        "syntax_parse",
        expected("syntax_parse", "rows-of-a-parser"),
        "annotation-with-the-words-for-the-parser",
        lambda r: r.update(parse="1\tIt\n"),
    ),
    ("finding_set", expected("finding_set", "waive"), "no-record", lambda r: r.pop("record")),
    (
        "finding_set",
        expected("finding_set", "waive"),
        "append-not-a-list",
        lambda r: r.update(append=r["append"][0]),
    ),
    ("doc_open", expected("doc_open", "two-paragraphs"), "no-handle", lambda r: r.pop("doc")),
    (
        "doc_open",
        expected("doc_open", "two-paragraphs"),
        "handle-without-version",
        lambda r: r.update(doc=r["doc"].split("@")[0]),
    ),
    (
        "doc_open",
        expected("doc_open", "two-paragraphs"),
        "no-paragraph",
        lambda r: r["paras"].clear(),
    ),
    (
        "doc_open",
        expected("doc_open", "two-paragraphs"),
        "record-name",
        lambda r: r["records"].update({"../x": r["records"]["p01.words"]}),
    ),
    (
        "doc_open",
        expected("doc_open", "two-paragraphs"),
        "no-blocks-record",
        lambda r: r["records"].pop("blocks"),
    ),
    ("doc_open", expected("doc_open", "two-paragraphs"), "no-rules", lambda r: r.pop("rules")),
    ("doc_open", expected("doc_open", "two-paragraphs"), "no-append", lambda r: r.pop("append")),
    ("lexicon", expected("lexicon", "get"), "no-classes", lambda r: r.pop("classes")),
    ("lexicon", expected("lexicon", "audit"), "no-verbs", lambda r: r.pop("verbs")),
    (
        "lexicon",
        expected("lexicon", "audit-with-lemmas"),
        "noun-with-a-form",
        lambda r: r["nouns"][0].update(form=r["nouns"][0].pop("word")),
    ),
    ("lexicon", expected("lexicon", "put"), "no-local-document", lambda r: r.pop("local")),
    (
        "lexicon",
        expected("lexicon", "put"),
        "decision-with-no-reader",
        lambda r: r["decisions"][0].pop("reader"),
    ),
    (
        "lexicon",
        expected("lexicon", "put"),
        "no-decision",
        lambda r: r["decisions"].clear(),
    ),
    (
        "lexicon",
        expected("lexicon", "put-members"),
        "member-with-a-register",
        lambda r: r["decisions"][0].update(register="plain"),
    ),
    (
        "lexicon",
        expected("lexicon", "put-members"),
        "reader-of-a-multiword-member",
        lambda r: r["local"]["added"]["animate"].update({"it is": "b1"}),
    ),
    (
        "lexicon",
        expected("lexicon", "audit"),
        "word-with-no-place",
        lambda r: r["undecided"][0].pop("para"),
    ),
    (
        "lexicon",
        expected("lexicon", "audit"),
        "audit-with-classes",
        lambda r: r.update(classes={}),
    ),
    (
        "lexicon",
        expected("lexicon", "get"),
        "unknown-register",
        lambda r: r["register"].update(word="common"),
    ),
    (
        "lexicon",
        expected("lexicon", "get"),
        "drop-without-member",
        lambda r: r["drops"][0].pop("member"),
    ),
    (
        "doc_status",
        expected("doc_status", "open-findings"),
        "paragraph-without-layers",
        lambda r: r["paras"][0].pop("layers"),
    ),
    (
        "doc_status",
        expected("doc_status", "open-findings"),
        "unknown-state-of-a-layer",
        lambda r: r["paras"][0]["layers"].update(words="old"),
    ),
    (
        "doc_status",
        expected("doc_status", "open-findings"),
        "next-call-that-is-no-tool",
        lambda r: r.update(next="lexicon"),
    ),
    ("doc_status", expected("doc_status", "no-finding"), "no-tier", lambda r: r["tiers"].clear()),
    (
        "doc_revise",
        expected("doc_revise", "second-version"),
        "no-removed-paragraphs",
        lambda r: r.pop("removed"),
    ),
    (
        "doc_revise",
        expected("doc_revise", "second-version"),
        "paragraph-without-status",
        lambda r: r["paras"][0].pop("status"),
    ),
    (
        "doc_revise",
        expected("doc_revise", "second-version"),
        "unknown-status",
        lambda r: r["paras"][0].update(status="moved"),
    ),
    (
        "doc_revise",
        expected("doc_revise", "second-version"),
        "removed-paragraph-twice",
        lambda r: r.update(removed=["p02", "p02"]),
    ),
    (
        "doc_open",
        expected("doc_open", "two-paragraphs"),
        "paragraph-with-status",
        lambda r: r["paras"][0].update(status="new"),
    ),
    (
        "style_check",
        expected("style_check", "findings"),
        "no-total",
        lambda r: r.pop("findings_total"),
    ),
    (
        "style_check",
        expected("style_check", "findings"),
        "no-count-of-inactive-entries",
        lambda r: r.pop("inactive_entries"),
    ),
    (
        "style_check",
        expected("style_check", "findings"),
        "finding-without-id",
        lambda r: r["findings"][0].pop("id"),
    ),
    (
        "style_check",
        expected("style_check", "findings"),
        "not-run-without-the-layer",
        lambda r: rule_of(r, "STY-W02").update(status="not-run"),
    ),
    (
        "style_check",
        expected("style_check", "settings-of-the-owner"),
        "off-with-absent-layers",
        lambda r: rule_of(r, "STY-W08").update(without=["syntax"]),
    ),
    (
        "style_check",
        expected("style_check", "findings"),
        "without-no-layer",
        lambda r: rule_of(r, "STY-W04").update(without=[]),
    ),
    (
        "style_check",
        expected("style_check", "findings"),
        "without-an-unknown-layer",
        lambda r: rule_of(r, "STY-W04").update(without=["grammar"]),
    ),
    (
        "style_check",
        expected("style_check", "waivers-in-the-source"),
        "waived-for-no-block",
        lambda r: rule_of(r, "STY-W02").update(waived=[]),
    ),
    (
        "style_check",
        expected("style_check", "waivers-in-the-source"),
        "waived-for-a-wrong-id",
        lambda r: rule_of(r, "STY-W02").update(waived=["1"]),
    ),
    (
        "report",
        expected("report", "waivers-in-the-source-json"),
        "source-waiver-without-hits",
        lambda r: r["report"]["waivers"][0].pop("hits"),
    ),
    (
        "report",
        expected("report", "waivers-in-the-source-json"),
        "source-waiver-with-a-finding",
        lambda r: r["report"]["waivers"][0].update(finding="F-0001"),
    ),
    (
        "report",
        expected("report", "json"),
        "tool-waiver-with-a-rule",
        lambda r: r["report"]["waivers"][0].update(rule="STY-W02"),
    ),
    (
        "report",
        expected("report", "json"),
        "waiver-by-no-one",
        lambda r: r["report"]["waivers"][0].pop("by"),
    ),
    ("report", expected("report", "json"), "json-without-report", lambda r: r.pop("report")),
    (
        "report",
        expected("report", "obligations-json"),
        "numbers-without-a-kind",
        lambda r: r["report"]["obligations"]["counts"].pop("SCOPE"),
    ),
    (
        "report",
        expected("report", "markdown"),
        "markdown-with-report",
        lambda r: r.update(report=expected("report", "json")["report"]),
    ),
    ("report", expected("report", "markdown"), "no-append", lambda r: r.pop("append")),
    (
        "report",
        expected("report", "registers-json"),
        "register-without-word",
        lambda r: r["report"]["registers"][0].pop("word"),
    ),
    (
        "report",
        expected("report", "registers-json"),
        "reader-that-is-no-name",
        lambda r: r["report"]["registers"][0].update(reader="Reader 1"),
    ),
    ("report", expected("report", "json"), "no-registers", lambda r: r["report"].pop("registers")),
    (
        "report",
        expected("report", "lexicon-drops-json"),
        "drop-without-class",
        lambda r: r["report"].update(drops=["café"]),
    ),
    (
        "syntax_put",
        expected("syntax_put", "warnings-and-notes"),
        "accepted-with-no-text-for-the-file",
        lambda r: r.pop("annotation"),
    ),
    (
        "syntax_put",
        expected("syntax_put", "warnings-and-notes"),
        "accepted-finding-with-no-id",
        lambda r: r["findings"][0].pop("id"),
    ),
    (
        "syntax_put",
        expected("syntax_put", "warnings-and-notes"),
        "reader-that-is-no-name",
        lambda r: r["annotation"].update(reader="../s1"),
    ),
    (
        "syntax_put",
        expected("syntax_put", "forms-are-not-the-words"),
        "rejected-finding-with-an-id",
        lambda r: r["findings"][0].update(id="F-0001"),
    ),
    (
        "syntax_put",
        expected("syntax_put", "forms-are-not-the-words"),
        "rejected-with-a-record-for-the-log",
        lambda r: r["append"].append(r["findings"][0] | {"id": "F-0001"}),
    ),
    (
        "syntax_put",
        expected("syntax_put", "forms-are-not-the-words"),
        "rejected-with-a-text-for-the-file",
        lambda r: r.update(annotation={"reader": "s1", "para": "p02", "conllu": ""}),
    ),
    (
        "syntax_put",
        expected("syntax_put", "forms-are-not-the-words"),
        "rejected-with-no-finding",
        lambda r: r["findings"].clear(),
    ),
    (
        "doc_status",
        expected("doc_status", "readings"),
        "reading-with-a-state-of-no-list",
        lambda r: r["paras"][0]["layers"]["reading"].update(b1="done"),
    ),
    (
        "doc_status",
        expected("doc_status", "readings"),
        "no-open-obligations",
        lambda r: r.pop("open_obligations"),
    ),
    (
        "report",
        expected("report", "readings-json"),
        "reader-with-no-role",
        lambda r: r["report"]["readers"][0].pop("role"),
    ),
    (
        "report",
        expected("report", "readings-json"),
        "reading-with-no-scope",
        lambda r: r["report"]["readings"][0].pop("scope"),
    ),
    (
        "reading_put",
        expected("reading_put", "whole-reading"),
        "accepted-with-no-record-for-the-workspace",
        lambda r: r.pop("reading"),
    ),
    (
        "reading_put",
        expected("reading_put", "units-first"),
        "more-open-obligations-than-the-limit",
        lambda r: r["open"].extend(r["open"] * 8),
    ),
    (
        "reading_put",
        expected("reading_put", "whole-reading"),
        "record-with-no-stamps",
        lambda r: r["reading"].pop("paras"),
    ),
    (
        "reading_put",
        expected("reading_put", "map"),
        "numbers-with-no-steps",
        lambda r: r["counts"].pop("steps"),
    ),
    (
        "reading_put",
        expected("reading_put", "map"),
        "record-with-a-step-with-no-marker-field",
        lambda r: r["reading"]["map"]["steps"][0].pop("marker"),
    ),
    (
        "reading_put",
        expected("reading_put", "map"),
        "record-with-a-marker-of-another-kind",
        lambda r: r["reading"]["map"]["steps"][0].update(marker="O:p01:REF:21"),
    ),
    (
        "reading_put",
        expected("reading_put", "map"),
        "record-with-a-proposition-with-no-gloss",
        lambda r: r["reading"]["map"]["props"]["P1"].pop("gloss"),
    ),
    (
        "reading_put",
        expected("reading_put", "more-of-a-map"),
        "record-with-an-attack-with-no-id",
        lambda r: r["reading"]["map"]["attacks"][0].pop("id"),
    ),
    (
        "reading_put",
        expected("reading_put", "map"),
        "record-with-a-unit-with-a-proposition-that-is-no-id",
        lambda r: r["reading"]["units"][0].update(props=["P 1"]),
    ),
    (
        "reading_put",
        expected("reading_put", "senses-of-a-term"),
        "record-with-a-sense-and-a-unit",
        lambda r: r["reading"]["answers"]["O:p03:TERM:1"].update(unit="u1"),
    ),
    (
        "reading_put",
        expected("reading_put", "senses-of-a-term"),
        "record-with-a-sense-of-no-name",
        lambda r: r["reading"]["answers"]["O:p03:TERM:1"].pop("sense"),
    ),
    (
        "reading_put",
        expected("reading_put", "technical-terms"),
        "record-with-a-term-defined-by-no-unit",
        lambda r: r["reading"]["answers"]["O:p01:TERM:0"].pop("unit"),
    ),
    (
        "reading_put",
        expected("reading_put", "technical-terms"),
        "record-with-a-background-term-and-a-unit",
        lambda r: r["reading"]["answers"]["O:p03:TERM:6"].update(unit="u2"),
    ),
    (
        "reading_put",
        expected("reading_put", "denials"),
        "record-with-a-denial-of-no-claim",
        lambda r: r["reading"]["answers"]["O:p01:NEGC:11"].pop("claim"),
    ),
    (
        "reading_put",
        expected("reading_put", "denials"),
        "record-with-a-claim-that-is-a-number",
        lambda r: r["reading"]["answers"]["O:p01:NEGC:21"].update(claim=1),
    ),
    (
        "reading_put",
        expected("reading_put", "whole-reading"),
        "record-with-an-order-of-one-item",
        lambda r: r["reading"]["answers"]["O:p01:SCOPE:0"].update(order=[0]),
    ),
    (
        "reading_put",
        expected("reading_put", "whole-reading"),
        "record-with-an-order-and-a-modality",
        lambda r: r["reading"]["answers"]["O:p01:SCOPE:15"].update(modality="deontic"),
    ),
    (
        "reading_put",
        expected("reading_put", "answer-to-no-obligation"),
        "accepted-finding-with-no-id",
        lambda r: r["findings"][0].pop("id"),
    ),
    (
        "reading_put",
        expected("reading_put", "name-of-no-unit"),
        "rejected-with-a-record-for-the-workspace",
        lambda r: r.update(reading=expected("reading_put", "whole-reading")["reading"]),
    ),
    (
        "reading_put",
        expected("reading_put", "name-of-no-unit"),
        "rejected-finding-with-an-id",
        lambda r: r["findings"][0].update(id="F-0001"),
    ),
    (
        "reading_put",
        expected("reading_put", "units-that-overlap"),
        "rejected-with-no-finding",
        lambda r: r["findings"].clear(),
    ),
    (
        "report",
        expected("report", "obligations-json"),
        "no-obligations",
        lambda r: r["report"].pop("obligations"),
    ),
    (
        "report",
        expected("report", "obligations-json"),
        "kind-with-no-count",
        lambda r: r["report"]["obligations"]["counts"].pop("BACK"),
    ),
    (
        "obligations",
        expected("obligations", "worked-example"),
        "no-silent-places",
        lambda r: r.pop("silent"),
    ),
    (
        "obligations",
        expected("obligations", "worked-example"),
        "silent-place-with-no-count",
        lambda r: r["silent"][0].update(count=0),
    ),
    (
        "obligations",
        expected("obligations", "worked-example"),
        "connective-with-no-trigger",
        lambda r: next(item for item in r["obligations"] if item["kind"] == "CONN").pop("trigger"),
    ),
    (
        "obligations",
        expected("obligations", "worked-example"),
        "unit-with-the-answer-of-a-reference",
        lambda r: r["obligations"][0].update(answer_type="reference"),
    ),
    (
        "obligations",
        expected("obligations", "worked-example"),
        "quantity-with-the-answer-of-a-modal-word",
        lambda r: next(item for item in r["obligations"] if item["kind"] == "QUANT").update(
            answer_type="modality"
        ),
    ),
    (
        "obligations",
        expected("obligations", "worked-example"),
        "order-with-no-items",
        lambda r: next(item for item in r["obligations"] if item["kind"] == "SCOPE").pop("items"),
    ),
    (
        "obligations",
        expected("obligations", "worked-example"),
        "order-with-one-item",
        lambda r: next(item for item in r["obligations"] if item["kind"] == "SCOPE").update(
            items=[[0, 1]]
        ),
    ),
    (
        "obligations",
        expected("obligations", "worked-example"),
        "unit-with-items",
        lambda r: r["obligations"][0].update(items=[[0, 1], [3, 4]]),
    ),
    (
        "obligations",
        expected("obligations", "worked-example"),
        "order-of-a-trigger",
        lambda r: next(item for item in r["obligations"] if item["kind"] == "SCOPE").update(
            source="trigger", trigger="every"
        ),
    ),
    (
        "lexicon",
        expected("lexicon", "get-senses"),
        "merged-lexicon-with-no-senses",
        lambda r: r.pop("sense"),
    ),
    (
        "lexicon",
        expected("lexicon", "put-senses"),
        "decision-with-one-sense",
        lambda r: r["decisions"][1].update(senses=["efficient"]),
    ),
    (
        "lexicon",
        expected("lexicon", "put-senses"),
        "decision-with-senses-and-a-register",
        lambda r: r["decisions"][1].update(register="technical"),
    ),
    (
        "obligations",
        expected("obligations", "senses-of-a-term"),
        "term-with-one-sense",
        lambda r: r["obligations"][0].update(senses=["strong"]),
    ),
    (
        "obligations",
        expected("obligations", "senses-of-a-term"),
        "term-with-a-sense-that-is-no-id",
        lambda r: r["obligations"][0].update(senses=["strong", "Weak"]),
    ),
    (
        "obligations",
        expected("obligations", "technical-terms"),
        "unit-with-senses",
        lambda r: r["obligations"][0].update(senses=["strong", "weak"]),
    ),
    (
        "obligations",
        expected("obligations", "technical-terms"),
        "term-with-no-key",
        lambda r: next(item for item in r["obligations"] if item["kind"] == "TERM").pop("term"),
    ),
    (
        "obligations",
        expected("obligations", "technical-terms"),
        "term-of-a-trigger",
        lambda r: next(item for item in r["obligations"] if item["kind"] == "TERM").update(
            source="trigger", trigger="premise"
        ),
    ),
    (
        "obligations",
        expected("obligations", "technical-terms"),
        "unit-with-a-term",
        lambda r: r["obligations"][0].update(term="supervenience"),
    ),
    (
        "obligations",
        expected("obligations", "denials"),
        "denial-with-no-trigger",
        lambda r: next(item for item in r["obligations"] if item["kind"] == "NEGC").pop("trigger"),
    ),
    (
        "obligations",
        expected("obligations", "denials"),
        "denial-with-the-answer-of-a-relation",
        lambda r: next(item for item in r["obligations"] if item["kind"] == "NEGC").update(
            answer_type="relation"
        ),
    ),
    (
        "obligations",
        expected("obligations", "bare-plural-subject"),
        "subject-with-a-trigger",
        lambda r: next(item for item in r["obligations"] if item["source"] == "subject").update(
            trigger="few"
        ),
    ),
    (
        "obligations",
        expected("obligations", "bare-plural-subject"),
        "reference-of-a-subject",
        lambda r: next(item for item in r["obligations"] if item["kind"] == "REF").update(
            source="subject"
        ),
    ),
    (
        "obligations",
        expected("obligations", "clauses"),
        "question-of-a-clause",
        lambda r: r["obligations"][1].update(kind="QUEST", id="O:p01:QUEST:1"),
    ),
    (
        "obligations",
        expected("obligations", "clauses"),
        "annotation-in-force-with-no-reader",
        lambda r: r["in_force"][0].pop("reader"),
    ),
    (
        "doc_revise",
        expected("doc_revise", "intent-sheet-of-the-version-before"),
        "no-stale-paragraphs-of-the-intent-sheet",
        lambda r: r.pop("stale_intent"),
    ),
    (
        "doc_revise",
        expected("doc_revise", "intent-sheet-of-the-version-before"),
        "intent-sheet-with-no-stamps",
        lambda r: r["intent"].pop("paras"),
    ),
    (
        "doc_status",
        expected("doc_status", "intent-sheet"),
        "current-intent-sheet-with-a-stale-paragraph",
        lambda r: r["intent_sheet"].update(stale=["p01"]),
    ),
    (
        "doc_status",
        expected("doc_status", "stale-intent-sheet"),
        "stale-intent-sheet-with-no-stale-paragraph",
        lambda r: r["intent_sheet"].update(stale=[]),
    ),
    (
        "doc_status",
        expected("doc_status", "open-findings"),
        "absent-intent-sheet-with-counts",
        lambda r: r["intent_sheet"].update(counts={}),
    ),
    (
        "report",
        expected("report", "stale-intent-sheet-json"),
        "no-state-of-the-intent-sheet",
        lambda r: r["report"].pop("intent_sheet"),
    ),
    (
        "report",
        expected("report", "comparisons-json"),
        "no-comparisons",
        lambda r: r["report"].pop("comparisons"),
    ),
    (
        "report",
        expected("report", "comparisons-json"),
        "comparison-with-the-intent-sheet-as-the-second-side",
        lambda r: r["report"]["comparisons"][0].update(b="intent"),
    ),
    (
        "diff",
        expected("diff", "two-readings"),
        "rate-of-a-kind-with-no-rule",
        lambda r: r["rates"][0].update(kind="BACK"),
    ),
    (
        "diff",
        expected("diff", "two-readings"),
        "no-first-side",
        lambda r: r.pop("a"),
    ),
    (
        "diff",
        expected("diff", "intent-sheet-and-a-reading"),
        "intent-sheet-as-the-second-side",
        lambda r: r.update(b="intent"),
    ),
    (
        "diff",
        expected("diff", "two-readings"),
        "finding-with-no-id",
        lambda r: r["findings"][0].pop("id"),
    ),
    (
        "diff",
        expected("diff", "two-readings"),
        "units-with-no-number",
        lambda r: r["unaligned"].pop("b"),
    ),
    (
        "intent_put",
        expected("intent_put", "whole-sheet"),
        "accepted-with-no-record-for-the-workspace",
        lambda r: r.pop("intent"),
    ),
    (
        "intent_put",
        expected("intent_put", "whole-sheet"),
        "accepted-with-findings",
        lambda r: r.update(findings=[], findings_total=0),
    ),
    (
        "intent_put",
        expected("intent_put", "whole-sheet"),
        "count-of-no-part",
        lambda r: r["counts"].update(notes=1),
    ),
    (
        "intent_put",
        expected("intent_put", "whole-sheet"),
        "record-with-a-claim-with-no-gloss",
        lambda r: r["intent"]["claims"][0].pop("gloss"),
    ),
    (
        "intent_put",
        expected("intent_put", "fault-of-each-check"),
        "rejected-with-a-record",
        lambda r: r.update(intent={}),
    ),
    (
        "intent_put",
        expected("intent_put", "fault-of-each-check"),
        "finding-with-an-id",
        lambda r: r["findings"][0].update(id="F-0001"),
    ),
    (
        "intent_put",
        expected("intent_put", "fault-of-each-check"),
        "finding-of-a-reader",
        lambda r: r["findings"][0].update(readers=["b1"]),
    ),
    (
        "intent_put",
        expected("intent_put", "more-errors-than-a-response-lists"),
        "more-findings-than-the-limit",
        lambda r: r["findings"].append(r["findings"][0]),
    ),
    (
        "blind_packet",
        expected("blind_packet", "new-reader"),
        "reader-with-no-record",
        lambda r: r.update(reader="b1"),
    ),
    (
        "blind_packet",
        expected("blind_packet", "new-reader"),
        "no-paragraph-to-read",
        lambda r: r.update(paras=[]),
    ),
    (
        "blind_packet",
        expected("blind_packet", "new-reader"),
        "level-of-no-list",
        lambda r: r.update(level="rows"),
    ),
    (
        "blind_packet",
        expected("blind_packet", "new-reader"),
        "handle-of-the-document",
        lambda r: r.update(doc="essay-3f9a@v001"),
    ),
    (
        "blind_packet",
        expected("blind_packet", "paragraphs-of-the-request"),
        "no-next-paragraphs",
        lambda r: r.pop("next"),
    ),
    (
        "blind_packet",
        expected("blind_packet", "new-reader"),
        "reading-that-is-no-record",
        lambda r: r["reading"].pop("paras"),
    ),
    (
        "check",
        expected("check", "terms"),
        "tier-of-another-build",
        lambda r: r.update(tiers=["T5"]),
    ),
    (
        "check",
        expected("check", "verdicts-of-the-worked-example"),
        "verdict-that-is-no-verdict",
        lambda r: r["steps"][0].update(verdict="probable"),
    ),
    (
        "check",
        expected("check", "verdicts-of-the-worked-example"),
        "certificate-with-no-verdict",
        lambda r: r["steps"][0].pop("verdict"),
    ),
    (
        "check",
        expected("check", "verdicts-of-the-worked-example"),
        "verdict-with-no-liberties",
        lambda r: r["steps"][0].pop("liberties"),
    ),
    (
        "check",
        expected("check", "verdicts-of-the-worked-example"),
        "stage-that-is-no-stage",
        lambda r: r["steps"][0].update(stage="late"),
    ),
    (
        "check",
        expected("check", "modal-step-with-a-proof"),
        "frame-condition-that-is-not-in-the-list",
        lambda r: r["steps"][0].update(frames={"know": "S3"}),
    ),
    (
        "check",
        expected("check", "modal-commitments-with-a-kripke-model"),
        "frame-condition-of-the-commitments-that-is-not-in-the-list",
        lambda r: r["commitments"].update(frames={"know": "S6"}),
    ),
    (
        "check",
        expected("check", "restatement-with-modal-forms"),
        "frame-conditions-of-a-restatement-that-are-a-list",
        lambda r: r["restated"][0].update(frames=["S5"]),
    ),
    (
        "check",
        expected("check", "modal-step-with-a-proof"),
        "frame-conditions-of-no-modality",
        lambda r: r["steps"][0].update(frames={}),
    ),
    (
        "check",
        expected("check", "modal-step-with-a-proof"),
        "frame-conditions-with-no-verdict",
        lambda r: r.update(
            steps=[
                {name: r["steps"][0][name] for name in ("id", "label", "with_questions", "frames")}
            ]
        ),
    ),
    (
        "check",
        expected("check", "verdicts-of-the-worked-example"),
        "liberty-that-is-not-in-the-list",
        lambda r: r["steps"][0].update(liberties=["tense"]),
    ),
    (
        "check",
        expected("check", "idle-premise-that-the-truth-table-shows"),
        "idle-premises-with-no-certificate",
        lambda r: r["steps"][1].pop("certificate"),
    ),
    (
        "check",
        expected("check", "idle-premise-that-the-truth-table-shows"),
        "idle-premise-that-is-no-id",
        lambda r: r["steps"][1].update(idle=["the second premise"]),
    ),
    (
        "check",
        expected("check", "form-that-says-more-for-a-reviewer"),
        "review-with-another-answer",
        lambda r: r["renderings"][0]["reviews"][0].update(answer="equal"),
    ),
    (
        "check",
        expected("check", "review-of-another-form"),
        "stale-review-with-no-proposition",
        lambda r: r["stale_reviews"][0].pop("prop"),
    ),
    (
        "check",
        expected("check", "verdicts-of-the-worked-example"),
        "rendering-with-no-words",
        lambda r: r["renderings"][0].update(say=""),
    ),
    (
        "check",
        expected("check", "verdicts-of-the-worked-example"),
        "rendering-of-a-unit-with-no-quote",
        lambda r: r["renderings"][0]["units"][0].pop("quote"),
    ),
    (
        "check",
        expected("check", "restatement-that-says-more"),
        "restatement-with-another-relation",
        lambda r: r["restated"][0].update(relation="equal"),
    ),
    (
        "check",
        expected("check", "restatement-that-says-more"),
        "restatement-with-one-unit",
        lambda r: r["restated"][0]["units"].pop(),
    ),
    (
        "check",
        expected("check", "verdicts-of-the-worked-example"),
        "commitments-with-no-consistency",
        lambda r: r["commitments"].pop("consistency"),
    ),
    (
        "check",
        expected("check", "commitments-that-the-truth-table-refutes"),
        "commitments-with-another-certificate",
        lambda r: r["commitments"].update(by="model"),
    ),
    (
        "check",
        expected("check", "one-word-with-two-symbols"),
        "pair-of-symbols-with-no-lemma",
        lambda r: r["steps"][0]["identified"][0].pop("lemma"),
    ),
    (
        "check",
        expected("check", "one-word-with-two-symbols"),
        "pair-of-symbols-with-one-symbol",
        lambda r: r["steps"][0]["identified"][0]["symbols"].pop(),
    ),
    (
        "check",
        expected("check", "one-word-with-two-symbols"),
        "no-pair-of-symbols-in-the-list",
        lambda r: r["steps"][0].update(identified=[]),
    ),
    (
        "check",
        expected("check", "verdicts-of-the-worked-example"),
        "alternative-with-no-verdict",
        lambda r: r["steps"][0]["alternatives"][0].pop("verdict"),
    ),
    (
        "check",
        expected("check", "verdicts-of-the-worked-example"),
        "alternative-with-the-number-0",
        lambda r: r["steps"][0]["alternatives"][0].update(alt=0),
    ),
    (
        "check",
        expected("check", "verdicts-of-the-worked-example"),
        "no-alternative-in-the-list",
        lambda r: r["steps"][0].update(alternatives=[]),
    ),
    (
        "check",
        expected("check", "verdicts-of-the-worked-example"),
        "proof-file-with-no-text",
        lambda r: r["prove"][0].pop("source"),
    ),
    (
        "check",
        expected("check", "verdicts-of-the-worked-example"),
        "proof-file-with-a-short-id",
        lambda r: r["prove"][0].update(id="3f9a"),
    ),
    (
        "check",
        expected("check", "terms"),
        "no-tier",
        lambda r: r.update(tiers=[]),
    ),
    (
        "check",
        expected("check", "terms"),
        "no-list-of-checks",
        lambda r: r.pop("checks"),
    ),
    (
        "check",
        expected("check", "terms"),
        "finding-with-no-id",
        lambda r: r["findings"][0].pop("id"),
    ),
    (
        "check",
        expected("check", "open-obligations-in-each-paragraph"),
        "blocked-paragraph-with-no-open-obligation",
        lambda r: r["blocked"][0].update(open=0),
    ),
    (
        "check",
        expected("check", "open-obligations-in-each-paragraph"),
        "blocked-paragraph-with-no-number",
        lambda r: r["blocked"][0].pop("open"),
    ),
    (
        "check",
        expected("check", "more-findings-than-a-response-lists"),
        "more-findings-than-the-limit",
        lambda r: r["findings"].append(r["findings"][0]),
    ),
    (
        "check",
        expected("check", "terms"),
        "no-profile",
        lambda r: r.pop("profile"),
    ),
    (
        "check",
        expected("check", "terms"),
        "no-steps",
        lambda r: r.pop("steps"),
    ),
    (
        "check",
        expected("check", "objection-to-a-step"),
        "step-with-a-label-of-no-list",
        lambda r: r["steps"][0].update(label="defeated"),
    ),
    (
        "check",
        expected("check", "objection-to-a-step"),
        "step-with-one-label",
        lambda r: r["steps"][0].pop("with_questions"),
    ),
    (
        "check",
        expected("check", "objection-to-a-step"),
        "step-with-no-id",
        lambda r: r["steps"][0].pop("id"),
    ),
    (
        "reader_state",
        expected("reader_state", "last-unit"),
        "argument-with-no-step",
        lambda r: r["state"]["commits"][4].pop("step"),
    ),
    (
        "reader_state",
        expected("reader_state", "last-unit"),
        "step-of-a-ground-that-is-no-argument",
        lambda r: r["state"]["commits"][0].update(step="s1"),
    ),
    (
        "reader_state",
        expected("reader_state", "last-unit"),
        "commitment-with-no-verdict",
        lambda r: r["added"]["commits"][0].pop("accepted"),
    ),
    (
        "reader_state",
        expected("reader_state", "last-unit"),
        "ground-of-no-list",
        lambda r: r["state"]["commits"][0].update(ground="proved"),
    ),
    (
        "reader_state",
        expected("reader_state", "last-unit"),
        "removed-commitment",
        lambda r: r["removed"]["commits"].append(r["state"]["commits"][0]),
    ),
    (
        "reader_state",
        expected("reader_state", "last-unit"),
        "removed-term",
        lambda r: r["removed"]["defined"].append("machine"),
    ),
    (
        "reader_state",
        expected("reader_state", "last-unit"),
        "question-among-the-promises",
        lambda r: r["state"]["promises"].append("O:p02:QUEST:0"),
    ),
    (
        "reader_state",
        expected("reader_state", "last-unit"),
        "objection-with-no-unit",
        lambda r: r["removed"]["objections"][0].pop("unit"),
    ),
    (
        "reader_state",
        expected("reader_state", "last-unit"),
        "state-with-no-suppositions",
        lambda r: r["state"].pop("path"),
    ),
    (
        "reader_state",
        expected("reader_state", "last-unit"),
        "unit-with-no-words",
        lambda r: r.update(quote=""),
    ),
    (
        "reader_state",
        expected("reader_state", "last-unit"),
        "no-profile",
        lambda r: r.pop("profile"),
    ),
    ("certify", CERTIFIED, "no-file", lambda r: r.pop("cert")),
    ("certify", CERTIFIED, "file-with-no-import", lambda r: r.update(cert="def x := 1\n")),
    ("certify", CERTIFIED, "no-literal", lambda r: r["literals"].clear()),
    ("certify", CERTIFIED, "literal-twice", lambda r: r["literals"].append("source")),
    ("certify", CERTIFIED, "no-theorem", lambda r: r["theorems"].clear()),
    ("certify", CERTIFIED, "no-job", lambda r: r.pop("job")),
    ("certify", CERTIFIED, "job-that-is-no-handle", lambda r: r.update(job=r["job_record"]["doc"])),
    ("certify", CERTIFIED, "no-record", lambda r: r.pop("job_record")),
    ("certify", CERTIFIED, "record-with-no-hash", lambda r: r["job_record"]["hashes"].clear()),
    ("job", expected("job", "running"), "no-status", lambda r: r.pop("status")),
    ("job", expected("job", "running"), "unknown-status", lambda r: r.update(status="done")),
    (
        "job",
        expected("job", "running"),
        "certificate-of-a-job-that-runs",
        lambda r: r.update(certificate=expected("job", "certified")["certificate"]),
    ),
    ("job", expected("job", "certified"), "no-certificate", lambda r: r.pop("certificate")),
    (
        "job",
        expected("job", "certified"),
        "certificate-with-another-status",
        lambda r: r["certificate"].update(status="failed"),
    ),
    (
        "job",
        expected("job", "failed"),
        "theorem-with-no-status",
        lambda r: r["certificate"]["theorems"][0].pop("status"),
    ),
    ("certify", CERTIFIED, "no-list-of-steps-with-no-theorem", lambda r: r.pop("omitted")),
    ("certify", CERTIFIED, "reason-with-no-text", lambda r: r["omitted"].append("")),
    (
        "certify",
        CERTIFIED,
        "theorem-with-no-result",
        lambda r: r["theorems"][0].pop("states"),
    ),
]
"""For a subcommand: a response that its schema accepts, the name of a fault, and the change
that gives the response this one fault."""


def examples(kind: str) -> list[Any]:
    """Return one test parameter for each example file of the kind `valid` or `invalid`."""
    return [
        pytest.param(name, path, id=f"{name}/{path.name}")
        for name in WITH_EXAMPLES
        for path in sorted((EXAMPLES / name / kind).glob("*.json"))
    ]


def test_schema_files_exist() -> None:
    """The schema directory holds the formats of each subcommand, and the common formats."""
    assert {"common", "error", "blocks", "words", *OF_SUBCOMMANDS} <= set(SCHEMAS)


def test_server_uses_the_schema_id_of_the_schema_files() -> None:
    """The schema id that the server sends is the id that the schema files require."""
    assert SCHEMAS["common"]["$defs"]["schemaId"]["const"] == SCHEMA


def test_a_call_can_remove_the_answer_to_an_obligation_of_each_kind() -> None:
    """The field `remove` of `reading_put` takes each kind of obligation that has an answer.

    The units of a reading answer the kind `UNIT`, so it has no answer to
    remove. A new kind is in the list of kinds, and then it is here too.
    """
    kinds = [
        kind for kind in SCHEMAS["common"]["$defs"]["obligationKind"]["enum"] if kind != "UNIT"
    ]
    removable = SCHEMAS["reading_put.request"]["properties"]["remove"]["items"]["anyOf"][1]
    assert removable["pattern"] == (
        f"^O:p(0[0-9]|[1-9][0-9]+):({'|'.join(kinds)}):(0|[1-9][0-9]*)$"
    )
    assert set(kinds) == {
        name.split(":")[2] for name in SCHEMAS["reading"]["$defs"]["answers"]["patternProperties"]
    }


@pytest.mark.parametrize("name", sorted(SCHEMAS))
def test_schema_is_valid(name: str) -> None:
    """A schema file is a valid schema of the 2020-12 dialect with the expected id."""
    schema = SCHEMAS[name]
    Draft202012Validator.check_schema(schema)
    assert schema["$schema"] == DIALECT
    assert schema["$id"] == ID_PREFIX + name
    assert schema["title"]


@pytest.mark.parametrize("name", WITH_EXAMPLES)
def test_schema_has_examples(name: str) -> None:
    """A schema has at least two valid and two invalid examples."""
    for kind in ("valid", "invalid"):
        found = list((EXAMPLES / name / kind).glob("*.json"))
        assert len(found) >= MINIMUM, f"{name} has {len(found)} {kind} examples"


def test_each_example_directory_has_a_schema() -> None:
    """No example directory is left behind for a schema that does not exist."""
    assert sorted(path.name for path in EXAMPLES.iterdir() if path.is_dir()) == WITH_EXAMPLES


@pytest.mark.parametrize(("name", "path"), examples("valid"))
def test_valid_example_is_accepted(name: str, path: Path) -> None:
    """The schema accepts each valid example."""
    assert faults(SCHEMAS, name, json.loads(path.read_text(encoding="utf-8"))) == []


@pytest.mark.parametrize(("name", "path"), examples("invalid"))
def test_invalid_example_is_rejected(name: str, path: Path) -> None:
    """The schema rejects each invalid example."""
    assert faults(SCHEMAS, name, json.loads(path.read_text(encoding="utf-8"))) != []


@pytest.mark.parametrize(
    ("subcommand", "response", "change"),
    [
        pytest.param(subcommand, response, change, id=f"{subcommand}/{fault}")
        for subcommand, response, fault, change in RESPONSE_FAULTS
    ],
)
def test_response_with_one_fault_is_rejected(
    subcommand: str, response: Json, change: Change
) -> None:
    """A response schema accepts a response, and rejects it after one change."""
    changed = copy.deepcopy(response)
    change(changed)
    assert faults(SCHEMAS, f"{subcommand}.response", response) == []
    assert faults(SCHEMAS, f"{subcommand}.response", changed) != []


@pytest.mark.parametrize("subcommand", subcommands())
def test_response_schema_has_faults(subcommand: str) -> None:
    """Each response schema has two responses with a fault, or more."""
    assert sum(1 for name, *_ in RESPONSE_FAULTS if name == subcommand) >= MINIMUM
