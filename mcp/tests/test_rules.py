"""Rule fixtures: each style rule gives the expected hits on the texts of its fixture file.

`fixtures/rules/<rule-id>.json` holds the cases of one rule. A case has a
name, a text and the expected hits of the rule: for each hit, the paragraph,
the span of words and the quoted words. A hit with none of the three is a
finding about the document as a whole. The texts are checked with the base
lexicon of the repository. A file can hold settings of the owner in the field
`settings`, for a rule that is off by default.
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
    response = await opened(case["text"], FIXTURES[rule].get("settings"))
    assert response["findings_total"] == len(response["findings"]), "a case has few findings"
    hits = [
        {name: finding[name] for name in PLACE if name in finding}
        for finding in response["findings"]
        if finding["check"] == rule
    ]
    assert hits == case["hits"]
