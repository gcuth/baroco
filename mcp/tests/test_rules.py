"""Rule fixtures: each style rule gives the expected hits on the texts of its fixture file.

`fixtures/rules/<rule-id>.json` holds the cases of one rule. A case has a
name, a text and the expected hits of the rule: for each hit, the paragraph,
the span of words and the quoted words. A hit with none of the three is a
finding about the document as a whole. The texts are checked with the base
lexicon of the repository. A file can hold settings of the owner in the field
`settings`, for a rule that is off by default, and registers of words in the
field `register`, for a rule that reads the declared terms.

A case can hold a syntax annotation in the field `syntax`: for a paragraph id,
its sentences. A sentence is a list of rows, and a row is the form, the lemma,
the part of speech, the id of the head and the relation of a word, with a
space between each two of them. A row can have its features as a sixth item,
and the column MISC with its alternatives as a seventh item. The rule then
runs with these annotations, by the reader `s1`. A hit of such a case names
the flags of its finding, if the finding has a flag.

A case can hold registered source texts in the field `sources`: for the
citation key of a source, its text. The rule then runs with these texts.

A case can hold a reading in the field `reading`: the sections of a reading
of the text, such as `units` and `answers`. The rule then runs with this
reading, by the blind reader `b1`: `reading_put` must accept it. A hit of
such a case names the severity of its finding, because a reading can change
the reaction of a rule. The texts of such a case have the triggers of the
repository, which raise the obligations that a reading answers.
"""

import json
from typing import Any

import pytest

from baroco_mcp import SCHEMA, procs
from tests.helpers import BINARY, LEXICON, REPO

pytestmark = pytest.mark.anyio

RULES = REPO / "fixtures" / "rules"
FIXTURES = {
    path.stem: json.loads(path.read_text(encoding="utf-8")) for path in RULES.glob("*.json")
}
CASES = [
    pytest.param(rule, case, id=f"{rule}/{case['name']}")
    for rule, fixture in sorted(FIXTURES.items())
    for case in fixture["cases"]
]
MINIMUM = 3
PLACE = ("para", "span", "quote")
"""The fields of a finding that a hit of a case holds."""
READER = {"id": "b1", "role": "blind", "independence": "fresh", "saw": ["text", "words"]}
"""The reader of the reading of a case."""


def lexicon_of(fixture: dict[str, Any]) -> dict[str, Any]:
    """Return the lexicon for the cases of a fixture file: the base lexicon of the repository.

    The house lexicon of the request holds the settings and the registers of the file.
    """
    base = json.loads((LEXICON / "base.json").read_text(encoding="utf-8"))
    triggers = json.loads((LEXICON / "triggers.json").read_text(encoding="utf-8"))
    house: dict[str, Any] = {
        "schema": SCHEMA,
        "cls": {},
        "rules": fixture.get("settings", {}),
        "register": fixture.get("register", {}),
    }
    return {"base": base, "triggers": triggers, "house": house}


async def opened(text: str, lexicon: dict[str, Any]) -> dict[str, Any]:
    """Return the response of `doc_open` for a text with a lexicon."""
    return await procs.call(BINARY, "doc_open", {"text": text, "lexicon": lexicon}, timeout=30)


def conllu_of(sentences: list[list[str]]) -> str:
    """Return the CoNLL-U text of the sentences of a case."""
    lines: list[str] = []
    for sentence in sentences:
        for number, row in enumerate(sentence, 1):
            form, lemma, upos, head, deprel, *more = row.split(" ")
            feats, misc = [*more, "_", "_"][:2]
            columns = [str(number), form, lemma, upos, "_", feats, head, deprel, "_", misc]
            lines.append("\t".join(columns))
        lines.append("")
    return "\n".join(lines)


async def checked(case: dict[str, Any], lexicon: dict[str, Any]) -> dict[str, Any]:
    """Return the response for the text of a case: of `doc_open`, or of `style_check`.

    A case with a syntax annotation, with a reading or with source texts goes
    to `style_check` with them. Each annotation of a case must be in force: a case with an
    annotation that has an error would run with no annotation. The reading of
    a case must be accepted.
    """
    response = await opened(case["text"], lexicon)
    if not {"syntax", "reading", "sources"} & set(case):
        return response
    request: dict[str, Any] = {
        "source": case["text"],
        "blocks": response["records"]["blocks"],
        "lexicon": lexicon,
    }
    if "syntax" in case:
        annotations = {para: conllu_of(rows) for para, rows in case["syntax"].items()}
        request["syntax"] = {"s1": annotations}
    if "sources" in case:
        request["sources"] = case["sources"]
    if "reading" in case:
        sent = request | {"reader": READER} | case["reading"]
        put = await procs.call(BINARY, "reading_put", sent, timeout=30)
        assert put["accepted"], put["text"]
        request["readings"] = {"b1": put["reading"]}
    checked_response = await procs.call(BINARY, "style_check", request, timeout=30)
    in_force = checked_response["in_force"]
    assert isinstance(in_force, list)
    paras = {str(item["para"]) for item in in_force if isinstance(item, dict)}
    assert paras == set(case.get("syntax", {})), "each annotation of a case is correct"
    return checked_response


async def test_each_rule_has_a_fixture_file_and_no_more_exist() -> None:
    """The fixture files are the rules of the executable."""
    response = await opened("A text.", lexicon_of({}))
    assert sorted(FIXTURES) == sorted(rule["id"] for rule in response["rules"])


@pytest.mark.parametrize("rule", sorted(FIXTURES))
def test_fixture_has_enough_cases(rule: str) -> None:
    """A rule has three cases or more with a hit, and three cases or more with no hit."""
    fixture = FIXTURES[rule]
    assert fixture["rule"] == rule
    names = [case["name"] for case in fixture["cases"]]
    assert len(names) == len(set(names)), "each case has its own name"
    assert sum(1 for case in fixture["cases"] if case["hits"]) >= MINIMUM
    assert sum(1 for case in fixture["cases"] if not case["hits"]) >= MINIMUM


@pytest.mark.parametrize(("rule", "case"), CASES)
async def test_rule_gives_the_expected_hits(rule: str, case: dict[str, Any]) -> None:
    """The findings of the rule on the text of a case are the hits of the case."""
    response = await checked(case, lexicon_of(FIXTURES[rule]))
    assert response["findings_total"] == len(response["findings"]), "a case has few findings"
    names = (*PLACE, "flags", *(["severity"] if "reading" in case else []))
    hits = [
        {name: finding[name] for name in names if finding.get(name)}
        for finding in response["findings"]
        if finding["check"] == rule
    ]
    assert hits == case["hits"]
