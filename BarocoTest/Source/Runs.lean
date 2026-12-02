import Baroco.Source.Runs

/-!
# Tests for `Baroco.Source.Runs`
-/

namespace BarocoTest.Source.Runs

open Baroco.Source

#guard grams 2 ["a", "b", "c"] = ["a b", "b c"]
#guard grams 3 ["a", "b", "c"] = ["a b c"]
#guard grams 5 ["a", "b"] = [] && grams 2 [] = []

-- The number of items that two sorted lists of distinct items share.
#guard shared 6 ["a", "c", "e"] ["b", "c", "e"] = 2
#guard shared 4 ["a", "b"] ["c", "d"] = 0 && shared 2 [] ["a", "b"] = 0
#guard distinctSorted ["b", "a", "b", "c", "a"] = ["a", "b", "c"]

/-! ## The kernel evaluates the comparison -/

example : shared 4 (distinctSorted (grams 2 ["a", "b", "c"]))
    (distinctSorted (grams 2 ["b", "c", "d"])) = 1 := by
  decide +kernel

end BarocoTest.Source.Runs
