/-!
# A merge sort the kernel can evaluate

`sortBy` sorts a list by a comparison. Every function here recurses
structurally, with fuel where two lists shrink in turn, so the kernel can
evaluate a sort. The core library's merge sort uses well-founded recursion,
which the checking path does not allow.

The sort is stable: items where neither is before the other keep their order.
The theorem `sortBy_perm` proves that the sort only moves items; it never
drops, adds or changes one.
-/

namespace Baroco

variable {α : Type}

/--
Merges two lists, each sorted by `before`, into one sorted list. The item from
the first list goes first unless the item from the second list is before it.

`fuel` must be at least the total number of items in both lists.
-/
def mergeWith (before : α → α → Bool) : Nat → List α → List α → List α
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, xs, ys => xs ++ ys
  | fuel + 1, x :: xs, y :: ys =>
    if before y x then y :: mergeWith before fuel (x :: xs) ys
    else x :: mergeWith before fuel xs (y :: ys)

/-- Merges neighbouring sorted lists in pairs. `fuel` is passed to every merge. -/
def mergePairs (before : α → α → Bool) (fuel : Nat) : List (List α) → List (List α)
  | first :: second :: rest =>
    mergeWith before fuel first second :: mergePairs before fuel rest
  | runs => runs

/-- Merges sorted lists into one sorted list, merging neighbours in pairs each round.
`rounds` must be at least the number of lists, and `fuel` is passed to every merge. -/
def mergeAll (before : α → α → Bool) (fuel : Nat) : Nat → List (List α) → List α
  | _, [] => []
  | _, [only] => only
  | 0, runs => runs.flatten
  | rounds + 1, runs => mergeAll before fuel rounds (mergePairs before fuel runs)

/-- Sorts the items by `before`: every item comes after the items that are before it. Items
where neither is before the other keep their order. -/
def sortBy (before : α → α → Bool) (items : List α) : List α :=
  mergeAll before items.length items.length (items.map fun item => [item])

/-- A merge is a permutation of its two lists joined. -/
theorem mergeWith_perm (before : α → α → Bool) (fuel : Nat) (xs ys : List α) :
    (mergeWith before fuel xs ys).Perm (xs ++ ys) := by
  induction fuel generalizing xs ys with
  | zero => cases xs <;> cases ys <;> simp [mergeWith]
  | succ fuel ih =>
    cases xs with
    | nil => simp [mergeWith]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeWith]
      | cons y ys =>
        simp only [mergeWith]
        split
        · exact ((ih (x :: xs) ys).cons y).trans List.perm_middle.symm
        · exact (ih xs (y :: ys)).cons x

/-- Merging neighbours in pairs keeps the same items. -/
theorem mergePairs_perm (before : α → α → Bool) (fuel : Nat) (runs : List (List α)) :
    (mergePairs before fuel runs).flatten.Perm runs.flatten := by
  fun_induction mergePairs before fuel runs with
  | case1 first second rest ih =>
    simp only [List.flatten_cons, ← List.append_assoc]
    exact (mergeWith_perm before fuel first second).append ih
  | case2 runs _ => exact List.Perm.refl _

/-- Merging all lists keeps the same items. -/
theorem mergeAll_perm (before : α → α → Bool) (fuel rounds : Nat) (runs : List (List α)) :
    (mergeAll before fuel rounds runs).Perm runs.flatten := by
  fun_induction mergeAll before fuel rounds runs with
  | case1 => simp
  | case2 _ only => simp
  | case3 runs _ _ => exact List.Perm.refl _
  | case4 rounds runs _ _ ih => exact ih.trans (mergePairs_perm before fuel runs)

/-- Sorting yields a permutation of the input: the sort only moves items. -/
theorem sortBy_perm (before : α → α → Bool) (items : List α) :
    (sortBy before items).Perm items := by
  have singles : (items.map fun item => [item]).flatten = items := by
    induction items with
    | nil => rfl
    | cons item rest ih => simp [ih]
  simpa [sortBy, singles] using
    mergeAll_perm before items.length items.length (items.map fun item => [item])

end Baroco
