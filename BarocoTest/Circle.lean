import Baroco.Circle

/-!
# Tests for `Baroco.Circle`
-/

namespace BarocoTest.Circle

open Baroco

/-- A relation with a circle of three names, a circle of one name, and two names in no
circle. -/
def uses : List (String × List String) :=
  [("a", ["b"]), ("b", ["c", "x"]), ("c", ["a"]), ("d", ["d"]), ("e", ["a"]), ("x", [])]

-- The names that a name leads to, in one move or in more.
#guard reached uses "a" = ["b", "c", "x", "a"] && reached uses "x" = []
#guard reached uses "e" = ["a", "b", "c", "x"] && reached uses "d" = ["d"]
#guard reached uses "z" = [] && reached [] "a" = []
-- A name of no line of the relation leads to nothing.
#guard reached [("a", ["z"])] "a" = ["z"]
-- Each set of names that lead to each other is one circle, at its first name.
#guard circles uses = [["a", "b", "c"], ["d"]]
#guard circles [("a", ["b"]), ("b", ["c"]), ("c", [])] = [] && circles [] = []
#guard circles [("a", ["b"]), ("b", ["a"]), ("c", ["d"]), ("d", ["c"])] = [["a", "b"], ["c", "d"]]
-- Two circles with a way from the one to the other, and no way back, are two circles.
#guard circles [("a", ["b"]), ("b", ["a", "c"]), ("c", ["d"]), ("d", ["c"])] =
  [["a", "b"], ["c", "d"]]

/-! ## The kernel evaluates the circles -/

example : circles uses = [["a", "b", "c"], ["d"]] := by decide +kernel

end BarocoTest.Circle
