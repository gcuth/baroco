import Baroco.Sort

/-!
# Tests for `Baroco.Sort`
-/

namespace BarocoTest.Sort

open Baroco

/-- The order of numbers. -/
def less (first second : Nat) : Bool := first < second

#guard sortBy less [3, 1, 2] = [1, 2, 3]
#guard sortBy less [5, 4, 3, 2, 1, 0] = [0, 1, 2, 3, 4, 5]
#guard sortBy less [1, 2, 3] = [1, 2, 3]
#guard sortBy less [2, 1, 2, 1, 2] = [1, 1, 2, 2, 2]
#guard sortBy less ([] : List Nat) = [] && sortBy less [7] = [7]
-- A list of 1000 numbers, last number first.
#guard sortBy less (List.range 1000).reverse = List.range 1000

/-- The order of pairs by their first part. -/
def byFirst (first second : Nat × String) : Bool := first.1 < second.1

-- The sort is stable: items of which none is before the other keep their order.
#guard sortBy byFirst [(2, "a"), (1, "b"), (2, "c"), (1, "d"), (2, "e")] =
  [(1, "b"), (1, "d"), (2, "a"), (2, "c"), (2, "e")]
#guard sortBy (fun _ _ => false) [3, 1, 2] = [3, 1, 2]

-- A merge takes the item of the first list unless an item of the second list is before it.
#guard mergeWith less 6 [1, 3, 5] [2, 3, 4] = [1, 2, 3, 3, 4, 5]
#guard mergeWith byFirst 4 [(1, "a"), (2, "b")] [(1, "c"), (2, "d")] =
  [(1, "a"), (1, "c"), (2, "b"), (2, "d")]
-- With too little fuel, no item is lost.
#guard mergeWith less 1 [1, 3] [2, 4] = [1, 3, 2, 4]
#guard mergePairs less 4 [[2], [1], [4], [3], [0]] = [[1, 2], [3, 4], [0]]
#guard mergeAll less 5 0 [[2], [1]] = [2, 1]

/-! ## The kernel evaluates a sort -/

example : sortBy less [3, 1, 2, 5, 4] = [1, 2, 3, 4, 5] := by decide +kernel

example : sortBy (fun (first second : String) => first < second) ["b", "c", "a"] =
    ["a", "b", "c"] := by decide +kernel

end BarocoTest.Sort
