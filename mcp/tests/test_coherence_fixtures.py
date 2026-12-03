"""The golden cases of `check` cover each check of tier T3.

The specification, section 17.1, asks for fixtures of each check: two that
give a finding at least, and two that give none. The golden cases of `check`
are these fixtures for the checks of the coherence of a text: the executable
and the oracle give the same response for each of them. These tests make
sure that no check is without its cases, and that each finding has the
repairs of the table of its check.
"""

import pytest

from baroco_mcp import JSON
from tests import oracle_state
from tests.golden import expected, results

MINIMUM = 2
"""The number of cases with a finding, and with no finding, that each check has."""

RESULTS: dict[str, dict[str, JSON]] = {case: expected("check", case) for case in results("check")}
"""The golden responses of `check` that are results."""


def checks_of(response: dict[str, JSON]) -> set[str]:
    """Return the checks of the findings that a response lists."""
    findings = response["findings"]
    assert isinstance(findings, list)
    return {str(item["check"]) for item in findings if isinstance(item, dict)}


@pytest.mark.parametrize("check", oracle_state.CHECKS)
def test_a_check_has_cases_with_a_finding_and_cases_with_none(check: str) -> None:
    """Each check of the tier fires in two golden cases or more, and not in two others."""
    firing = [case for case, response in RESULTS.items() if check in checks_of(response)]
    quiet = [case for case, response in RESULTS.items() if check not in checks_of(response)]
    assert len(firing) >= MINIMUM, f"{check} has a finding in {firing} only"
    assert len(quiet) >= MINIMUM, f"{check} has no finding in {quiet} only"


@pytest.mark.parametrize("case", sorted(RESULTS))
def test_a_response_names_each_check_and_gives_the_repairs_of_its_findings(case: str) -> None:
    """A response names the checks of the tier, and a finding has the repairs of its check.

    The text has the repairs of each check with a listed finding, one time.
    """
    response = RESULTS[case]
    assert response["checks"] == list(oracle_state.CHECKS)
    findings = response["findings"]
    assert isinstance(findings, list)
    for item in findings:
        assert isinstance(item, dict)
        assert item["repairs"] == list(oracle_state.REPAIRS[str(item["check"])])
    text = str(response["text"])
    for check in checks_of(response):
        line = f"- {check}: {' '.join(oracle_state.REPAIRS[check])}"
        assert text.count(line) == 1
    assert ("Repairs:" in text.splitlines()) == bool(findings)


def test_no_finding_of_a_golden_case_is_of_an_unknown_check() -> None:
    """Each finding of `check` is a finding of a check of the table of the repairs."""
    found = {check for response in RESULTS.values() for check in checks_of(response)}
    assert found <= set(oracle_state.CHECKS)
    assert set(oracle_state.REPAIRS) == set(oracle_state.CHECKS)
