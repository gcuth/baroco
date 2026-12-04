"""The model of tier T4 gives what cases that are made by hand state.

The Lean tests of `Baroco/Circle.lean` state the same cases for the library.
The golden cases of `check` compare the model and the library on whole
responses.
"""

from tests import oracle_valid as valid

USES = {"a": ["b"], "b": ["c", "x"], "c": ["a"], "d": ["d"], "e": ["a"], "x": []}
"""A relation with a circle of three names, a circle of one name, and two names in no
circle."""


def test_circles_are_the_sets_of_names_that_lead_to_each_other() -> None:
    """Each set of names that lead to each other is one circle, at its first name."""
    assert valid.circles_of(USES) == [["a", "b", "c"], ["d"]]
    assert valid.circles_of({"a": ["b"], "b": ["c"], "c": []}) == []
    assert valid.circles_of({}) == []
    assert valid.circles_of({"a": ["b"], "b": ["a"], "c": ["d"], "d": ["c"]}) == [
        ["a", "b"],
        ["c", "d"],
    ]
    # Two circles with a way from the one to the other, and no way back, are two circles.
    assert valid.circles_of({"a": ["b"], "b": ["a", "c"], "c": ["d"], "d": ["c"]}) == [
        ["a", "b"],
        ["c", "d"],
    ]
    # A name of no line of the relation leads to nothing.
    assert valid.circles_of({"a": ["z"]}) == []


def test_names_of_a_list_in_words() -> None:
    """Some names are a list with commas and the word `and`."""
    assert valid.and_list([]) == ""
    assert valid.and_list(["a"]) == "a"
    assert valid.and_list(["a", "b"]) == "a and b"
    assert valid.and_list(["a", "b", "c"]) == "a, b and c"
    assert valid.named(["P1"]) == "the proposition P1"
    assert valid.named(["P1", "C1"]) == "the propositions P1 and C1"
