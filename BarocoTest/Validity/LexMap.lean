import Baroco.Validity.LexMap
import BarocoTest.Validity.Steps

/-!
# Tests for `Baroco.Validity.LexMap`
-/

namespace BarocoTest.Validity.LexMap

open Baroco
open Baroco.Read
open Baroco.Validity
open BarocoTest.Read.Wf (place)
open BarocoTest.Validity.Steps (doc parsed worked twoEvents twoCauses)

/-- The symbol, the lemma and the number of the word of each word of a list. -/
def shown (words : List LexWord) : List (String × String × Nat) :=
  words.map fun word => (word.sym, word.lemma, word.place.span.start)

/-! ## The words of the lexical map -/

-- A paragraph with no syntax annotation: each word with a letter or a digit, with the key of
-- its form. The words are in the order of the propositions, and then of the entries.
#guard shown (lexWords doc worked ["P1", "C1"]) =
  [("Event", "event", 1), ("Causes", "has", 2), ("Causes", "a", 3), ("Causes", "cause", 4),
   ("Causes", "caused", 11), ("Event", "event", 13)]
-- Each word has its own place.
#guard ((lexWords doc worked ["P1"]).map (·.place)).take 2 = [place 1 2, place 2 3]
-- The key of a form has no capital letter.
#guard shown (lexWords doc { worked with forms := { worked.forms with props :=
    [{ prop := "P1", text := none, lex := [{ sym := "Each", place := some (place 0 1) }] }] } }
    ["P1"]) = [("Each", "every", 0)]
-- A paragraph with an annotation: the lemma of each word of an open class. The other words
-- are not read.
#guard shown (lexWords parsed worked ["P1", "C1"]) =
  [("Causes", "cause", 4), ("Causes", "cause", 11)]
-- A punctuation mark is no word of the map: the entry has the full stop of the first
-- sentence.
#guard shown (lexWords doc { worked with forms := { worked.forms with props :=
    [{ prop := "P1", text := none, lex := [{ sym := "Causes", place := some (place 4 7) }] }] } }
    ["P1"]) = [("Causes", "cause", 4), ("Causes", "so", 6)]
-- An implicit symbol has no words, and a proposition with no form has no map. An entry in a
-- paragraph that the document does not have gives no word.
#guard lexWords doc { worked with forms := { worked.forms with props :=
    [{ prop := "P1", text := none, lex := [{ sym := "Causes", place := none },
                                           { sym := "Event", place := some (place 1 2 9) }] }] } }
    ["P1", "P9"] = []
#guard lexWords doc worked [] = []

/-! ## Two symbols with one word -/

/-- A word of a symbol at the word `at_` of the first paragraph. -/
def word (sym lemma : String) (at_ : Nat) : LexWord := { sym, lemma, place := place at_ (at_ + 1) }

-- The first word of the first symbol that the second symbol has too, at another place.
#guard sharedWord [word "A" "end" 1, word "B" "end" 7] "A" "B" =
  some (word "A" "end" 1, word "B" "end" 7)
#guard sharedWord [word "B" "end" 7, word "A" "aim" 0, word "A" "end" 1, word "B" "end" 9] "A" "B" =
  some (word "A" "end" 1, word "B" "end" 7)
-- Two symbols with no lemma in common.
#guard sharedWord [word "A" "end" 1, word "B" "limit" 7] "A" "B" = none
-- One word with two symbols is no word in two places.
#guard sharedWord [word "A" "bachelor" 3, word "B" "bachelor" 3] "A" "B" = none
#guard sharedWord [word "A" "bachelor" 3, word "B" "bachelor" 3, word "B" "bachelor" 8] "A" "B" =
  some (word "A" "bachelor" 3, word "B" "bachelor" 8)
-- The words of another symbol are not read.
#guard sharedWord [word "A" "end" 1, word "C" "end" 7] "A" "B" = none

-- The fixtures of the tests of the steps: one word with two symbols.
#guard (sharedWord (lexWords doc twoEvents ["P1", "C1"]) "Event" "Occurs").map
    (fun (first, second) => (first.place, second.place)) = some (place 1 2, place 13 14)
#guard (sharedWord (lexWords doc twoCauses ["P1", "C1"]) "Causes" "Makes").isNone
#guard (sharedWord (lexWords parsed twoCauses ["P1", "C1"]) "Causes" "Makes").map
    (fun (first, second) => (first.place, second.place)) = some (place 4 5, place 11 12)

/-! ## The kernel evaluates the functions -/

example : sharedWord [word "A" "end" 1, word "B" "end" 1, word "B" "end" 7] "A" "B" =
    some (word "A" "end" 1, word "B" "end" 7) := by decide +kernel
example : (lexWords doc twoEvents ["P1", "C1"]).length = 6 := by decide +kernel

end BarocoTest.Validity.LexMap
