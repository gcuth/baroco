import Baroco.Style.Pack.Tropes

/-!
# Tests for the detector of duplicated text

The detector has three cases or more where it gives a hit and three cases or
more where it does not.
-/

namespace BarocoTest.Style.Duplicate

open Baroco
open Baroco.Source
open Baroco.Style

/-- `count` words that no other call gives: `w<first>`, `w<first + 1>`, and so on. -/
def fresh (first count : Nat) : String :=
  " ".intercalate ((List.range count).map fun number => s!"w{first + number}")

/-- The document of a text. -/
def doc (text : String) : Doc := Doc.of (segment text.toList) Lexicon.empty

/-- The hits of the detector in a text: the paragraph, the span and the reason. -/
def hits (text : String) : List (String × Nat × Nat × String) :=
  (duplicates (doc text)).map fun hit => (hit.para.toString, hit.span.start, hit.span.stop, hit.why)

/-! ## Runs of words -/

#guard grams 2 ["a", "b", "c"] = ["a b", "b c"]
#guard grams 3 ["a", "b", "c"] = ["a b c"]
#guard grams 5 ["a", "b"] = [] && grams 2 [] = []

-- The number of items that two sorted lists of distinct items share.
#guard shared 6 ["a", "c", "e"] ["b", "c", "e"] = 2
#guard shared 4 ["a", "b"] ["c", "d"] = 0 && shared 2 [] ["a", "b"] = 0
#guard distinctSorted ["b", "a", "b", "c", "a"] = ["a", "b", "c"]

/-! ## Two paragraphs that share half of their runs of 5 words -/

-- Hits: the later paragraph, with all its words.
#guard hits ("The first premise states a general claim about every event.\n\n" ++
    "The first premise states a general claim about every cause.") =
  [("p02", 0, 11, "shares 5 runs of 5 words with p01")]
#guard hits (fresh 0 9 ++ ".\n\nOther words are here.\n\n" ++ fresh 0 9 ++ ".") =
  [("p03", 0, 10, "shares 5 runs of 5 words with p01")]
-- Half is enough: 10 words have 6 runs, and the paragraphs share 3 of them.
#guard hits (fresh 0 7 ++ " " ++ fresh 20 3 ++ ".\n\n" ++ fresh 0 7 ++ " " ++ fresh 30 3 ++ ".") =
  [("p02", 0, 11, "shares 3 runs of 5 words with p01")]
-- The first paragraph that shares enough is named, and one paragraph gives one hit.
#guard (hits (fresh 0 9 ++ ".\n\n" ++ fresh 0 9 ++ ".\n\n" ++ fresh 0 9 ++ ".")).map (·.2.2.2) =
  ["shares 5 runs of 5 words with p01", "shares 5 runs of 5 words with p01"]

-- No hit: fewer than half of the runs of the longer paragraph.
#guard hits (fresh 0 7 ++ " " ++ fresh 20 4 ++ ".\n\n" ++ fresh 0 7 ++ " " ++ fresh 30 4 ++ ".") = []
#guard hits (fresh 0 9 ++ ".\n\n" ++ fresh 0 9 ++ " " ++ fresh 20 9 ++ ".") = []
-- No hit: paragraphs with fewer than 5 words have no run of 5 words.
#guard hits "One two three four.\n\nOne two three four." = []
#guard hits "" = []

/-! ## A run of 12 words or more that is in the text for the second time -/

/-- Two paragraphs with words of their own around `count` words that both have. -/
def twice (count : Nat) : String :=
  fresh 0 20 ++ " " ++ fresh 100 count ++ " " ++ fresh 20 20 ++ ".\n\n" ++
  fresh 40 20 ++ " " ++ fresh 100 count ++ " " ++ fresh 60 20 ++ "."

-- Hits: the words of the second place.
#guard hits (twice 12) = [("p02", 20, 32, "a run of 12 words repeats words of p01")]
#guard hits (twice 15) = [("p02", 20, 35, "a run of 15 words repeats words of p01")]
-- A run can be twice in one paragraph, and three times in a text.
#guard hits (fresh 100 12 ++ " and " ++ fresh 100 12 ++ ", then " ++ fresh 100 12 ++ ".") =
  [("p01", 13, 25, "a run of 12 words repeats words of p01"),
   ("p01", 27, 39, "a run of 12 words repeats words of p01")]
-- Punctuation marks and capital letters do not hide a run.
#guard hits (fresh 0 20 ++ " " ++ fresh 100 12 ++ " " ++ fresh 20 20 ++ ".\n\n" ++
    fresh 40 20 ++ " W100, " ++ fresh 101 11 ++ " " ++ fresh 60 20 ++ ".") =
  [("p02", 20, 33, "a run of 12 words repeats words of p01")]

-- No hit: a run of 11 words.
#guard hits (twice 11) = []
-- No hit of this kind in a paragraph that already shares half of its runs of 5 words.
#guard hits (fresh 0 14 ++ ".\n\n" ++ fresh 0 14 ++ ".") =
  [("p02", 0, 15, "shares 10 runs of 5 words with p01")]

/-! ## The rule -/

#guard (Pack.styC02.id, Pack.styC02.severity, Pack.styC02.needs, Pack.styC02.refines) =
  ("STY-C02", .ban, [.words], [])

/-! ## The kernel evaluates the detector -/

example : (duplicates (Doc.of (segment ("a b c d e f g h i j.\n\n" ++
    "a b c d e f g h i j.").toList) Lexicon.empty)).map (·.span) = [⟨0, 11⟩] := by
  decide +kernel

example : (duplicates (Doc.of (segment ("a b c d e f g h i j k l n o p q r s t u v w x y z.\n\n" ++
    "aa bb cc dd ee ff gg hh ii jj kk ll mm a b c d e f g h i j k l.").toList)
    Lexicon.empty)).map (·.span) = [⟨13, 25⟩] := by
  decide +kernel

end BarocoTest.Style.Duplicate
