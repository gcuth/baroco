/-!
# A merge sort that the kernel evaluates

`sortBy` puts the items of a list in an order. Each function here recurses
structurally, with fuel where two lists shrink in turn, so the kernel can
evaluate a sort. The merge sort of the core library uses well-founded
recursion, which the checking path does not permit.

The sort is stable: two items of which none is before the other keep their
order. The theorem `sortBy_perm` says that the sort only moves items: it does
not drop, add or change one.
-/

namespace Baroco

variable {α : Type}

/--
The items of two lists that are each in the order of `before`, as one list in
that order. An item of the first list comes first, unless an item of the
second list is before it.

`fuel` is at least the number of items of the two lists.
-/
def mergeWith (before : α → α → Bool) : Nat → List α → List α → List α
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, xs, ys => xs ++ ys
  | fuel + 1, x :: xs, y :: ys =>
    if before y x then y :: mergeWith before fuel (x :: xs) ys
    else x :: mergeWith before fuel xs (y :: ys)

/-- A list of sorted lists with each two neighbours merged. `fuel` is fuel for a merge. -/
def mergePairs (before : α → α → Bool) (fuel : Nat) : List (List α) → List (List α)
  | first :: second :: rest =>
    mergeWith before fuel first second :: mergePairs before fuel rest
  | runs => runs

/-- The items of some sorted lists as one sorted list. `rounds` is at least the number of
lists, and `fuel` is fuel for a merge. -/
def mergeAll (before : α → α → Bool) (fuel : Nat) : Nat → List (List α) → List α
  | _, [] => []
  | _, [only] => only
  | 0, runs => runs.flatten
  | rounds + 1, runs => mergeAll before fuel rounds (mergePairs before fuel runs)

/-- The items in the order of `before`: an item comes after each item that is before it. Two
items of which none is before the other keep their order. -/
def sortBy (before : α → α → Bool) (items : List α) : List α :=
  mergeAll before items.length items.length (items.map fun item => [item])

/-- A merge has the items of its two lists. -/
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

/-- The merged neighbours have the items of the lists. -/
theorem mergePairs_perm (before : α → α → Bool) (fuel : Nat) (runs : List (List α)) :
    (mergePairs before fuel runs).flatten.Perm runs.flatten := by
  fun_induction mergePairs before fuel runs with
  | case1 first second rest ih =>
    simp only [List.flatten_cons, ← List.append_assoc]
    exact (mergeWith_perm before fuel first second).append ih
  | case2 runs _ => exact List.Perm.refl _

/-- The merge of all lists has the items of the lists. -/
theorem mergeAll_perm (before : α → α → Bool) (fuel rounds : Nat) (runs : List (List α)) :
    (mergeAll before fuel rounds runs).Perm runs.flatten := by
  fun_induction mergeAll before fuel rounds runs with
  | case1 => simp
  | case2 _ only => simp
  | case3 runs _ _ => exact List.Perm.refl _
  | case4 rounds runs _ _ ih => exact ih.trans (mergePairs_perm before fuel runs)

/-- A sorted list has the items of the list: the sort only moves items. -/
theorem sortBy_perm (before : α → α → Bool) (items : List α) :
    (sortBy before items).Perm items := by
  have singles : (items.map fun item => [item]).flatten = items := by
    induction items with
    | nil => rfl
    | cons item rest ih => simp [ih]
  simpa [sortBy, singles] using
    mergeAll_perm before items.length items.length (items.map fun item => [item])

end Baroco
