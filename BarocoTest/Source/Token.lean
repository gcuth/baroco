import Baroco.Source.Token

/-!
# Tests for `Baroco.Source.Token`

Each rule of the tokenizer (specification, section 7.2) has cases where the
rule applies and cases where it does not.
-/

namespace BarocoTest.Source.Token

open Baroco.Source

/-- The forms of the tokens of a text. -/
def forms (text : String) : List String := (tokenize text.toList).map (·.form)

/-- The byte offsets of the tokens of a text. -/
def offsets (text : String) : List (Nat × Nat) :=
  (tokenize text.toList).map fun token => (token.start, token.stop)

/-! ## Rule 1: whitespace separates tokens -/

#guard forms "Every event" = ["Every", "event"]
#guard forms "  a \t\n b  " = ["a", "b"]
-- A no-break space and a thin space separate tokens.
#guard forms "a b c" = ["a", "b", "c"]
-- No whitespace, no separation; no text, no token.
#guard forms "ab" = ["ab"]
#guard forms "" = []
#guard forms " \n\t " = []

/-! ## Rule 2: a word token is a run of letters and digits -/

#guard forms "naïve café 3rd" = ["naïve", "café", "3rd"]
#guard forms "x1y2" = ["x1y2"]

-- An apostrophe between two word characters joins.
#guard forms "don't" = ["don't"]
#guard forms "O’Brien" = ["O’Brien"]
#guard forms "'quoted'" = ["'", "quoted", "'"]
#guard forms "dogs' bowls" = ["dogs", "'", "bowls"]
#guard forms "a''b" = ["a", "'", "'", "b"]

-- A hyphen between two word characters joins.
#guard forms "well-known" = ["well-known"]
#guard forms "mother-in-law's" = ["mother-in-law's"]
#guard forms "non‑breaking" = ["non‑breaking"]
#guard forms "x- y" = ["x", "-", "y"]
#guard forms "-x" = ["-", "x"]
#guard forms "a - b" = ["a", "-", "b"]

-- A full stop or a comma between two digits joins.
#guard forms "3.14" = ["3.14"]
#guard forms "1,000,000" = ["1,000,000"]
#guard forms "v2.0" = ["v2.0"]
#guard forms "3.a" = ["3", ".", "a"]
#guard forms "a.b" = ["a", ".", "b"]
#guard forms "x.5" = ["x", ".", "5"]
#guard forms "in 1999, 12" = ["in", "1999", ",", "12"]
#guard forms "e.g." = ["e", ".", "g", "."]
#guard forms "the end." = ["the", "end", "."]

/-! ## Rule 3: each other character is a token; a run of `-` or of `.` is one token -/

#guard forms "(a)" = ["(", "a", ")"]
#guard forms "!?" = ["!", "?"]
#guard forms "“a”" = ["“", "a", "”"]
#guard forms "a—b" = ["a", "—", "b"]
#guard forms ",," = [",", ","]
#guard forms "**a**" = ["*", "*", "a", "*", "*"]

#guard forms "a--b" = ["a", "--", "b"]
#guard forms "wait..." = ["wait", "..."]
#guard forms "---" = ["---"]
#guard forms "3..4" = ["3", "..", "4"]
-- A run has one kind of character.
#guard forms "-.-" = ["-", ".", "-"]
#guard forms "a-b--c" = ["a-b", "--", "c"]

/-! ## Byte offsets and indexes -/

#guard offsets "Every event has a cause." = [(0, 5), (6, 11), (12, 15), (16, 17), (18, 23), (23, 24)]
-- `é` has two bytes, `€` has three, and the emoji has four.
#guard offsets "é a" = [(0, 2), (3, 4)]
#guard offsets ("€5 " ++ String.singleton (Char.ofNat 0x1F600) ++ "!") =
  [(0, 3), (3, 4), (5, 9), (9, 10)]
#guard offsets "  x" = [(2, 3)]
#guard (tokenize "So there is.".toList).map (·.index) = [0, 1, 2, 3]

/-! ## Pieces -/

#guard pieces "a  b".toList = [['a'], [' ', ' '], ['b']]
#guard pieces [] = []
#guard pieces " ".toList = [[' ']]
-- The pieces of a text, joined, are the text.
#guard ["Every event has a cause.", "  don't -- 3.14 … ", "", "\n\n"].all fun text =>
  (pieces text.toList).flatten = text.toList

/-! ## The theorems apply to each text -/

example (text : List Char) : (pieces text).flatten = text := pieces_flatten text

example (text : List Char) :
    (tokenize text).map (·.form.toList) = (pieces text).filter (!isSpacePiece ·) :=
  tokenize_forms text

example (text : List Char) (token : Token) (member : token ∈ tokenize text) :
    slice text token.start token.stop = some token.form.toList :=
  tokenize_slice text token member

/-! ## The kernel evaluates the tokenizer -/

example : (tokenize ['S', 'o', ' ', 'i', 't', '.']).map (·.form) = ["So", "it", "."] := by decide
example : (tokenize ['3', '.', '5', ' ', '-', '-']).map (·.stop) = [3, 6] := by decide

end BarocoTest.Source.Token
