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

/-! ## Runs of numbers -/

-- The runs of some items, and the comparison of sorted lists, are the same for numbers.
#guard runsOf 2 [1, 2, 3] = [[1, 2], [2, 3]] && runsOf 3 [1, 2] = ([] : List (List Nat))
#guard grams 2 ["a", "b", "c"] = (runsOf 2 ["a", "b", "c"]).map (" ".intercalate ·)
#guard distinctSorted [3, 1, 3, 2, 1] = [1, 2, 3]
#guard shared 6 [1, 3, 5] [2, 3, 5] = 2

example : shared 4 (distinctSorted [5, 1, 5]) (distinctSorted [1, 2]) = 1 := by decide +kernel

end BarocoTest.Source.Runs
