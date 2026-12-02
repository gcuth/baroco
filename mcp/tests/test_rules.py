"""Rule fixtures: each style rule gives the expected hits on the texts of its fixture file.

`fixtures/rules/<rule-id>.json` holds the cases of one rule. A case has a
name, a text and the expected hits of the rule: for each hit, the paragraph,
the span of words and the quoted words. A hit with none of the three is a
finding about the document as a whole. The texts are checked with the base
lexicon of the repository. A file can hold settings of the owner in the field
`settings`, for a rule that is off by default.

A case can hold a syntax annotation in the field `syntax`: for a paragraph id,
its sentences. A sentence is a list of rows, and a row is the form, the lemma,
the part of speech, the id of the head and the relation of a word, with a
space between each two of them. A row can have its features as a sixth item.
The rule then runs with these annotations, by the reader `s1`.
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


async def opened(text: str, settings: dict[str, Any] | None = None) -> dict[str, Any]:
    """Return the response of `doc_open` for a text, with the base lexicon of the repository.

    `settings` are settings of the owner for some rules: the house lexicon of the request
    holds them.
    """
    base = json.loads((LEXICON / "base.json").read_text(encoding="utf-8"))
    house = {"schema": SCHEMA, "cls": {}, "rules": settings or {}}
    lexicon = {"base": base, "house": house}
    return await procs.call(BINARY, "doc_open", {"text": text, "lexicon": lexicon}, timeout=30)


def conllu_of(sentences: list[list[str]]) -> str:
    """Return the CoNLL-U text of the sentences of a case."""
    lines: list[str] = []
    for sentence in sentences:
        for number, row in enumerate(sentence, 1):
            form, lemma, upos, head, deprel, *more = row.split(" ")
            feats = more[0] if more else "_"
            columns = [str(number), form, lemma, upos, "_", feats, head, deprel, "_", "_"]
            lines.append("\t".join(columns))
        lines.append("")
    return "\n".join(lines)


async def checked(case: dict[str, Any], settings: dict[str, Any] | None) -> dict[str, Any]:
    """Return the response for the text of a case: of `doc_open`, or of `style_check`.

    A case with a syntax annotation goes to `style_check` with the annotation.
    Each annotation of a case must be in force: a case with an annotation that
    has an error would run with no annotation.
    """
    response = await opened(case["text"], settings)
    if "syntax" not in case:
        return response
    base = json.loads((LEXICON / "base.json").read_text(encoding="utf-8"))
    house = {"schema": SCHEMA, "cls": {}, "rules": settings or {}}
    request = {
        "source": case["text"],
        "blocks": response["records"]["blocks"],
        "lexicon": {"base": base, "house": house},
        "syntax": {"s1": {para: conllu_of(rows) for para, rows in case["syntax"].items()}},
    }
    checked_response = await procs.call(BINARY, "style_check", request, timeout=30)
    in_force = checked_response["in_force"]
    assert isinstance(in_force, list)
    paras = {str(item["para"]) for item in in_force if isinstance(item, dict)}
    assert paras == set(case["syntax"]), "each annotation of a case is correct"
    return checked_response


async def test_each_rule_has_a_fixture_file_and_no_more_exist() -> None:
    """The fixture files are the rules of the executable."""
    response = await opened("A text.")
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
    response = await checked(case, FIXTURES[rule].get("settings"))
    assert response["findings_total"] == len(response["findings"]), "a case has few findings"
    hits = [
        {name: finding[name] for name in PLACE if name in finding}
        for finding in response["findings"]
        if finding["check"] == rule
    ]
    assert hits == case["hits"]
