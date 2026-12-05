import Baroco.Sort

/-!
# Runs of words

Two texts are alike when they share runs of words. A run is some words that
follow each other, as one text. The detector of duplicated text and the
alignment of two versions of a document compare the distinct runs of two
blocks. The lists of runs are sorted, so a comparison reads each list once.

A run is a text, or the number of a text: the detector of duplicated text
compares numbers, because the kernel of Lean compares numbers fast.
-/

namespace Baroco.Source

/-- Each run of `size` items that follow each other. -/
def runsOf {α : Type} (size : Nat) : List α → List (List α)
  | [] => []
  | item :: rest =>
    let run := (item :: rest).take size
    if run.length == size then run :: runsOf size rest else []

/-- Each run of `size` items that follow each other, as one text with spaces between the
items. -/
def grams (size : Nat) (items : List String) : List String :=
  (runsOf size items).map (" ".intercalate ·)

/-- A sorted list without the items that repeat the item before them. -/
private def dropRepeats {α : Type} [BEq α] : List α → List α
  | first :: second :: rest =>
    if first == second then dropRepeats (second :: rest) else first :: dropRepeats (second :: rest)
  | items => items

/-- The distinct items of a list, in their order. -/
def distinctSorted {α : Type} [BEq α] [LT α] [DecidableRel (α := α) (· < ·)]
    (items : List α) : List α :=
  dropRepeats (sortBy (· < ·) items)

/-- The number of items that two sorted lists of distinct items share. `fuel` is at least the
number of items of the two lists. -/
def shared {α : Type} [BEq α] [LT α] [DecidableRel (α := α) (· < ·)] :
    Nat → List α → List α → Nat
  | fuel + 1, first :: more, second :: others =>
    if first == second then 1 + shared fuel more others
    else if first < second then shared fuel more (second :: others)
    else shared fuel (first :: more) others
  | _, _, _ => 0

end Baroco.Source
