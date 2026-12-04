"""The golden cases of `check` cover each check of the tiers T3 and T4.

The specification, section 17.1, asks for fixtures of each check: two that
give a finding at least, and two that give none. The golden cases of `check`
are these fixtures for the checks of the coherence of a text and for the
checks of the validity of its steps: the executable and the oracle give the
same response for each of them. These tests make sure that no check is
without its cases, and that each finding has the repairs of the table of its
check.
"""

import re

import pytest

from baroco_mcp import JSON
from tests import oracle, oracle_reading, oracle_state, oracle_valid
from tests.golden import SCHEMAS, expected, results
from tests.helpers import REPO

MINIMUM = 2
"""The number of cases with a finding, and with no finding, that each check has."""

RESULTS: dict[str, dict[str, JSON]] = {case: expected("check", case) for case in results("check")}
"""The golden responses of `check` that are results."""

TIERS: dict[str, tuple[str, ...]] = {"T3": oracle_state.CHECKS, "T4": oracle_valid.CHECKS}
"""The checks of each tier of `check`, in the order of the table of their repairs."""

CHECKS = (*oracle_state.CHECKS, *oracle_valid.CHECKS)
"""The checks of the two tiers."""

REPAIRS = oracle_state.REPAIRS | oracle_valid.REPAIRS
"""The repairs of each check of the two tiers."""


def checks_of(response: dict[str, JSON]) -> set[str]:
    """Return the checks of the findings that a response lists."""
    findings = response["findings"]
    assert isinstance(findings, list)
    return {str(item["check"]) for item in findings if isinstance(item, dict)}


@pytest.mark.parametrize("check", CHECKS)
def test_a_check_has_cases_with_a_finding_and_cases_with_none(check: str) -> None:
    """Each check of the tiers fires in two golden cases or more, and not in two others."""
    firing = [case for case, response in RESULTS.items() if check in checks_of(response)]
    quiet = [case for case, response in RESULTS.items() if check not in checks_of(response)]
    assert len(firing) >= MINIMUM, f"{check} has a finding in {firing} only"
    assert len(quiet) >= MINIMUM, f"{check} has no finding in {quiet} only"


@pytest.mark.parametrize("case", sorted(RESULTS))
def test_a_response_names_each_check_and_gives_the_repairs_of_its_findings(case: str) -> None:
    """A response names the checks of its tiers, and a finding has the repairs of its check.

    The text has the repairs of each check with a listed finding, one time.
    """
    response = RESULTS[case]
    tiers = response["tiers"]
    assert isinstance(tiers, list)
    checks = [check for tier in tiers for check in TIERS[str(tier)]]
    assert response["checks"] == checks
    findings = response["findings"]
    assert isinstance(findings, list)
    for item in findings:
        assert isinstance(item, dict)
        assert item["check"] in checks
        assert item["repairs"] == list(REPAIRS[str(item["check"])])
    text = str(response["text"])
    for check in checks_of(response):
        line = f"- {check}: {' '.join(REPAIRS[check])}"
        assert text.count(line) == 1
    assert ("Repairs:" in text.splitlines()) == bool(findings)


def test_the_tables_of_the_schemes_use_the_closed_lists_of_the_reading_schema() -> None:
    """The oracle and the schema of a reading name the same schemes and the same slots.

    A slot that a scheme needs is a slot that the scheme has, and each slot
    of the closed list is a slot of one scheme at least.
    """
    step = SCHEMAS["reading"]["$defs"]["map"]["properties"]["steps"]["items"]["properties"]
    assert step["scheme"]["enum"] == [*oracle_state.SCHEMES, None]
    assert step["slots"]["additionalProperties"]["enum"] == list(oracle.SLOT_NAMES)
    for allowed, required in oracle_state.SCHEMES.values():
        assert set(required) <= set(allowed)
        assert len(set(allowed)) == len(allowed)
    used = {name for allowed, _ in oracle_state.SCHEMES.values() for name in allowed}
    assert used == set(oracle.SLOT_NAMES)


def test_no_finding_of_a_golden_case_is_of_an_unknown_check() -> None:
    """Each finding of `check` is a finding of a check of the table of the repairs."""
    found = {check for response in RESULTS.values() for check in checks_of(response)}
    assert found <= set(CHECKS)
    assert set(REPAIRS) == set(CHECKS)


@pytest.mark.parametrize("document", ["README.md", "kit/usage.md"])
def test_a_document_lists_each_scheme_with_its_slots(document: str) -> None:
    """The table of the schemes of a document has each scheme, with the slots of its table.

    A row has the necessary slots first, and then the other slots that a
    premise of a step with the scheme can fill. A row with a number after the
    scheme is a row of the table of the critical questions.
    """
    text = (REPO / document).read_text(encoding="utf-8")
    rows = re.findall(
        r"^\| `([a-z-]+)` \| [^|\d][^|]* \| ([^|]+) \| ([^|]+) \|$", text, re.MULTILINE
    )
    listed = {
        name: tuple(tuple(re.findall(r"`([a-z-]+)`", cell)) for cell in (needed, other))
        for name, needed, other in rows
        if name in oracle_state.SCHEMES
    }
    assert list(listed) == list(oracle_state.SCHEMES)
    for name, (allowed, required) in oracle_state.SCHEMES.items():
        needed, other = listed[name]
        assert needed == required
        assert set(other) == set(allowed) - set(required)


@pytest.mark.parametrize("document", ["README.md", "kit/usage.md"])
def test_a_document_lists_each_critical_question(document: str) -> None:
    """The table of the critical questions of a document has each question of each scheme.

    A row has the scheme, the number of the question, the question, and the
    way of the attack that it brings. The rows are in the order of the tables.
    """
    text = (REPO / document).read_text(encoding="utf-8")
    rows = re.findall(r"^\| `([a-z-]+)` \| (\d+) \| ([^|]+) \| `([a-z]+)` \|$", text, re.MULTILINE)
    listed = [(scheme, int(number), question, how) for scheme, number, question, how in rows]
    assert listed == [
        (scheme, number, question, how)
        for scheme, questions in oracle_reading.QUESTIONS.items()
        for number, (question, how) in enumerate(questions, start=1)
    ]


def test_each_scheme_has_its_critical_questions() -> None:
    """The table of the questions has each scheme, and each question brings an attack."""
    assert list(oracle_reading.QUESTIONS) == list(oracle_state.SCHEMES)
    attack = SCHEMAS["reading"]["$defs"]["map"]["properties"]["attacks"]["items"]["properties"]
    ways = {how for questions in oracle_reading.QUESTIONS.values() for _, how in questions}
    assert ways == set(attack["how"]["enum"])


@pytest.mark.parametrize("document", ["README.md", "kit/usage.md"])
def test_a_document_lists_each_check_of_the_tier_with_its_severity(document: str) -> None:
    """The tables of the checks of a document have each check of the two tiers, in their order.

    The row of a check names each severity that a finding of the check has in
    a golden case.
    """
    text = (REPO / document).read_text(encoding="utf-8")
    rows = re.findall(r"^\| `((?:READ|ARG|LOG)-[A-Z-]+)` \| ([^|]+) \|", text, re.MULTILINE)
    listed = {check: cell for check, cell in rows if check in CHECKS}
    assert list(listed) == list(CHECKS)
    for response in RESULTS.values():
        findings = response["findings"]
        assert isinstance(findings, list)
        for item in findings:
            assert isinstance(item, dict)
            assert str(item["severity"]) in listed[str(item["check"])].split()


def test_the_worked_example_has_the_findings_of_appendix_c_that_the_tier_gives() -> None:
    """The worked example has the two findings of the specification, appendix C, of this tier.

    For a sceptic, the two premises rest on the word of the author, and the
    text does not establish its thesis. In the appendix, the thesis is out
    because the logic refutes the first step: the checks of the logic are not
    in this build, so a reader who accepts the word of the author has no
    finding here.
    """
    found = RESULTS["worked-example"]["findings"]
    assert isinstance(found, list)
    listed = [item for item in found if isinstance(item, dict)]
    assert [(item["check"], item["severity"], item["span"]) for item in listed] == [
        ("READ-CLAIM-BARE", "warn", [0, 5]),
        ("READ-CLAIM-BARE", "warn", [15, 26]),
        ("ARG-THESIS-OUT", "error", [28, 33]),
    ]
    assert len(listed) == len(found)
    assert RESULTS["worked-example-for-a-specialist"]["findings"] == []


@pytest.mark.parametrize(
    ("document", "case"),
    [
        ("README.md", "verdicts-of-the-worked-example"),
        ("kit/usage.md", "verdicts-with-a-proof-that-used-its-time"),
    ],
)
def test_the_example_of_tier_4_of_a_document_is_the_text_of_a_golden_case(
    document: str, case: str
) -> None:
    """The example of a result of tier T4 in a document is the text of a response."""
    text = (REPO / document).read_text(encoding="utf-8")
    start = text.index("```\nChecks of tier T4 on the reading of b1") + len("```\n")
    assert text[start : text.index("\n```", start)] == RESULTS[case]["text"]
