import Baroco.Lexicon.Audit

/-!
# Tests for `Baroco.Lexicon.Audit`
-/

namespace BarocoTest.Lexicon.Audit

open Baroco
open Baroco.Source

/-- The common words of the tests. -/
def common : List String :=
  ["the", "a", "of", "is", "it", "does", "do", "not", "in", "and", "we", "read", "book", "well",
   "known", "truth", "term", "here", "o'clock", "at", "caf\u00e9"]

/-- A lexicon with a register for one word and a class with two members. -/
def lexicon : Lexicon :=
  { classes := [("stock", [.form "delve", .phrase ["it", "is", "worth", "noting"]])]
    register := [("supervenience", .technical)] }

/-- The words of a text that nobody classified: the key, the number of times, the paragraph
and the first word of the first place. -/
def undecided (text : String) : List (String × Nat × String × Nat) :=
  (audit (common.contains ·) lexicon (segment text.toList)).map fun word =>
    (word.form, word.count, word.para.toString, word.span.start)

/-! ## Words that need a decision -/

-- A word that is not common and has no register, with its first place and its count.
#guard undecided "We read the book of Kant. Kant is known." = [("kant", 2, "p01", 5)]
#guard undecided "We read Hume.\n\nHume and Kant read Hume." =
  [("hume", 3, "p01", 2), ("kant", 1, "p02", 2)]
-- The words are in the order of their first places.
#guard (undecided "Zeno read Anselm and Zeno.").map (·.1) = ["zeno", "anselm"]
-- The span of a word is one word.
#guard (audit (common.contains ·) lexicon (segment "We read Kant.".toList)).map (·.span) =
  [⟨2, 3⟩]

/-! ## Words that need no decision -/

-- A common word, in each case of its letters.
#guard undecided "The Book IS known." = []
-- A word with a register, and a member of a class of the lexicon.
#guard undecided "The supervenience of it." = [] && undecided "We delve here." = []
-- A word of a multiword member is not a member by itself.
#guard undecided "It is worth noting." = [("worth", 1, "p01", 2), ("noting", 1, "p01", 3)]
-- A compound with hyphens is known if each of its parts is known.
#guard undecided "The well-known truth-term is here." = []
#guard undecided "A well-formed book." = [("well-formed", 1, "p01", 1)]
#guard undecided "The supervenience-term and the delve-book." = []
-- The second word of a token is a part of a contraction: it needs no decision.
#guard undecided "It doesn't. Kant's book." = [("kant", 1, "p01", 4)]
-- A word with a digit, a number and a single letter are no words of the vocabulary.
#guard undecided "We read p53 in 1984 and x is here." = []
-- A punctuation mark is no word, and a word with an apostrophe can be common.
#guard undecided "It is here at 5 o'clock \u2014 in the caf\u00e9!" = []
-- A word in a quotation and a word in a heading need a decision too.
#guard undecided "# Hume\n\nWe read \"Kant\" here." = [("hume", 1, "p01", 0), ("kant", 1, "p02", 3)]
-- Code and mathematics have no words.
#guard undecided "We read `Kant` and $Hume$ here." = []
#guard undecided "" = []

/-! ## The kernel evaluates the audit -/

example : (audit (["we", "read"].contains ·) Lexicon.empty (segment "We read Kant.".toList)).map
    (·.form) = ["kant"] := by
  decide +kernel

end BarocoTest.Lexicon.Audit
