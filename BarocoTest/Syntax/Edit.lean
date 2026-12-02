import Baroco.Syntax.Edit

/-!
# Tests for `Baroco.Syntax.Edit`
-/

namespace BarocoTest.Syntax.Edit

open Baroco.Syntax

/-- The words of a text with spaces between them. -/
def split (text : String) : List String := (text.splitOn " ").filter (!·.isEmpty)

/-- The edits that make the forms `got` from the words `source`. -/
def diff (source got : String) : List Edit := edits (split source) (split got)

/-! ## Equal lists have no edit -/

#guard diff "It does n't follow ." "It does n't follow ." = []
#guard diff "" "" = []

/-! ## One edit -/

-- A form that is not the word.
#guard diff "It does not follow ." "It do not follow ." = [.changed 1 "does" "do"]
-- A word with no form, at the start, in the middle and at the end.
#guard diff "It does not follow ." "does not follow ." = [.missing 0 "It"]
#guard diff "It does not follow ." "It does follow ." = [.missing 2 "not"]
#guard diff "It does not follow ." "It does not follow" = [.missing 4 "."]
-- A form that is no word: the number is that of the word before which the form is.
#guard diff "It does not follow ." "So It does not follow ." = [.extra 0 "So"]
#guard diff "It does not follow ." "It does really not follow ." = [.extra 2 "really"]
#guard diff "It does not follow ." "It does not follow . ." = [.extra 5 "."]
-- All words are missing, and all forms are extra.
#guard diff "a b" "" = [.missing 0 "a", .missing 1 "b"]
#guard diff "" "a b" = [.extra 0 "a", .extra 0 "b"]

/-! ## More than one edit -/

-- The edits are in the order of the words, and their number is the smallest that there is.
#guard diff "a b c d e f" "a x c d f g" = [.changed 1 "b" "x", .missing 4 "e", .extra 6 "g"]
-- A contraction that the annotation does not split: one word is missing and one form changes.
#guard diff "It does n't follow ." "It doesn't follow ." =
  [.missing 1 "does", .changed 2 "n't" "doesn't"]
-- Two words in the other order: the report keeps one of them with its form.
#guard diff "a b" "b a" = [.missing 0 "a", .extra 2 "a"]
-- A repeated word: the words that are equal at the start stay together.
#guard diff "the the cat" "the cat" = [.missing 1 "the"]
-- Compared words must be equal character for character.
#guard diff "It doesn\u2019t" "It doesn't" = [.changed 1 "doesn\u2019t" "doesn't"]
#guard diff "Caf\u00e9" "Cafe" = [.changed 0 "Caf\u00e9" "Cafe"]
#guard diff "it" "It" = [.changed 0 "it" "It"]

/-! ## Lists that are too long to align -/

-- Past the limit of the table, the report has the first difference only.
#guard edits (List.replicate 30 "a" ++ ["b", "c"]) (List.replicate 30 "a" ++ ["x", "y"]) (limit := 3) =
  [.changed 30 "b" "x"]
#guard edits (List.replicate 30 "a" ++ ["b", "c"]) (List.replicate 30 "a" ++ ["x", "y"]) (limit := 4) =
  [.changed 30 "b" "x", .changed 31 "c" "y"]
#guard edits ["a", "b"] ["a"] (limit := 0) = [.missing 1 "b"]
#guard edits ["a"] ["a", "b"] (limit := 0) = [.extra 1 "b"]
#guard edits ["a", "b"] ["a", "b"] (limit := 0) = []
-- The words that are equal at the two ends do not count for the limit.
#guard edits (List.replicate 30 "a" ++ ["b"] ++ List.replicate 30 "z")
    (List.replicate 30 "a" ++ ["x"] ++ List.replicate 30 "z") (limit := 1) = [.changed 30 "b" "x"]

/-! ## The text of an edit -/

#guard (Edit.changed 1 "does" "do").number = 1 && (Edit.extra 5 ".").number = 5
#guard (Edit.missing 2 "not").number = 2

/-! ## The kernel evaluates the edit report -/

example : edits ["a", "b", "c"] ["a", "c", "d"] = [.missing 1 "b", .extra 3 "d"] := by
  decide +kernel

end BarocoTest.Syntax.Edit
