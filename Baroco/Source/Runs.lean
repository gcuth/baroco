import Baroco.Sort

/-!
# Runs of words

Two texts are alike when they share runs of words, where a run is a sequence
of consecutive words. Both the duplicate-text detector and the alignment of two
versions of a document compare the distinct runs of two blocks. The run lists
are sorted, so a comparison walks each list once.

A run is either a string or a number that encodes one. The duplicate-text
detector compares numbers, because the Lean kernel compares numbers quickly.
-/

namespace Baroco.Source

/-- Lists every run of `size` consecutive items, in order. -/
def runsOf {α : Type} (size : Nat) : List α → List (List α)
  | [] => []
  | item :: rest =>
    let run := (item :: rest).take size
    if run.length == size then run :: runsOf size rest else []

/-- Lists every run of `size` consecutive items, each joined into one string with spaces. -/
def grams (size : Nat) (items : List String) : List String :=
  (runsOf size items).map (" ".intercalate ·)

/-- Drops every item that equals the item before it, which removes all duplicates from a
sorted list. -/
private def dropRepeats {α : Type} [BEq α] : List α → List α
  | first :: second :: rest =>
    if first == second then dropRepeats (second :: rest) else first :: dropRepeats (second :: rest)
  | items => items

/-- The distinct items of a list, in sorted order. -/
def distinctSorted {α : Type} [BEq α] [LT α] [DecidableRel (α := α) (· < ·)]
    (items : List α) : List α :=
  dropRepeats (sortBy (· < ·) items)

/-- Counts the items that two sorted lists of distinct items have in common. `fuel` must be at
least the total length of both lists. -/
def shared {α : Type} [BEq α] [LT α] [DecidableRel (α := α) (· < ·)] :
    Nat → List α → List α → Nat
  | fuel + 1, first :: more, second :: others =>
    if first == second then 1 + shared fuel more others
    else if first < second then shared fuel more (second :: others)
    else shared fuel (first :: more) others
  | _, _, _ => 0

end Baroco.Source
