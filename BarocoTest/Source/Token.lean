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

/-! ## Rule 4: a token that ends in a listed clitic is two words -/

/-- The forms of the words of a text. -/
def wordForms (text : String) : List String := (words (tokenize text.toList)).map (·.form)

#guard wordForms "don't" = ["do", "n't"]
#guard wordForms "it's they're we've I'll he'd I'm" =
  ["it", "'s", "they", "'re", "we", "'ve", "I", "'ll", "he", "'d", "I", "'m"]
#guard wordForms "James's mother-in-law's" = ["James", "'s", "mother-in-law", "'s"]
#guard wordForms "can't won't" = ["ca", "n't", "wo", "n't"]
-- Either apostrophe character, and either case.
#guard wordForms "Don’t" = ["Do", "n’t"]
#guard wordForms "IT'S" = ["IT", "'S"]
-- `cannot` is `can` and `not`.
#guard wordForms "cannot Cannot" = ["can", "not", "Can", "not"]

-- A token that does not end in a listed clitic is one word.
#guard wordForms "o'clock ma'am d'Arcy" = ["o'clock", "ma'am", "d'Arcy"]
#guard wordForms "its dogs canner" = ["its", "dogs", "canner"]
-- A clitic with nothing before it is one word.
#guard wordForms "n't" = ["n't"]
-- A hyphenated compound stays whole.
#guard wordForms "well-known cannot-be" = ["well-known", "cannot-be"]
-- A token gives two words at most.
#guard wordForms "I'd've" = ["I'd", "'ve"]

/-! ## The key of a form -/

/-- `cutting-edge` with the non-breaking hyphen, and `well-known` with the hyphen. -/
def hyphened : List String :=
  ["Cutting" ++ String.singleton (Char.ofNat 0x2011) ++ "edge",
   "well" ++ String.singleton (Char.ofNat 0x2010) ++ "known"]

#guard formKey "Here" = "here" && formKey "IT'S" = "it's"
-- Each apostrophe is the typewriter apostrophe, and each hyphen is the hyphen-minus.
#guard formKey "’s" = "'s" && formKey "N’T" = "n't" && formKey "O’Brien" = "o'brien"
#guard hyphened.map formKey = ["cutting-edge", "well-known"]
-- Only an ASCII letter changes its case.
#guard formKey "Naïve" = "naïve" && formKey "École" = "École"
-- A form of one character keeps its character: a quotation mark alone is not an apostrophe.
#guard formKey "’" = "’" && formKey (String.singleton (Char.ofNat 0x2010)) ≠ "-"
#guard formKey "A" = "a" && formKey "I" = "i"
-- A key is its own key.
#guard ["here", "'s", "cutting-edge", "—", "3.14", "", "’", "---"].all fun form =>
  formKey form = form
#guard (words (tokenize "Don’t".toList)).map (·.key) = ["do", "n't"]

/-- The index, the token and the byte offsets of each word of a text. -/
def wordPlaces (text : String) : List (Nat × Nat × Nat × Nat) :=
  (words (tokenize text.toList)).map fun word => (word.index, word.token, word.start, word.stop)

#guard wordPlaces "It doesn't follow." =
  [(0, 0, 0, 2), (1, 1, 3, 7), (2, 1, 7, 10), (3, 2, 11, 17), (4, 3, 17, 18)]
-- The right single quotation mark has three bytes.
#guard wordPlaces "Don’t" = [(0, 0, 0, 2), (1, 0, 2, 7)]
#guard wordPlaces "cannot" = [(0, 0, 0, 3), (1, 0, 3, 6)]
#guard wordPlaces "" = []

/-- The paragraph of the worked example (specification, appendix C). -/
def workedExample : String :=
  "Every event has a cause. So there is something that caused every event. " ++
  "If something caused every event, it existed before anything else. " ++
  "Therefore something existed before anything else."

-- The words of the worked example have the ids of appendix C: 0 to 33.
#guard wordForms workedExample =
  ["Every", "event", "has", "a", "cause", ".",
   "So", "there", "is", "something", "that", "caused", "every", "event", ".",
   "If", "something", "caused", "every", "event", ",", "it", "existed", "before", "anything",
   "else", ".",
   "Therefore", "something", "existed", "before", "anything", "else", "."]
#guard (words (tokenize workedExample.toList)).map (·.index) = List.range 34

-- Each word is the slice of the text at its byte offsets.
#guard ["It doesn't follow.", "Don’t — cannot!", workedExample].all fun text =>
  (words (tokenize text.toList)).all fun word =>
    slice text.toList word.start word.stop = some word.chars

/-! ## The theorems apply to each text -/

example (text : List Char) : (pieces text).flatten = text := pieces_flatten text

example (text : List Char) :
    (tokenize text).map (·.chars) = (pieces text).filter (!isSpacePiece ·) :=
  tokenize_forms text

example (text : List Char) (token : Token) (member : token ∈ tokenize text) :
    slice text token.start token.stop = some token.chars :=
  tokenize_slice text token member

/-! ## The kernel evaluates the tokenizer -/

example : (tokenize ['S', 'o', ' ', 'i', 't', '.']).map (·.form) = ["So", "it", "."] := by decide
example : (tokenize ['3', '.', '5', ' ', '-', '-']).map (·.stop) = [3, 6] := by decide
example : (words (tokenize ['i', 't', '\'', 's'])).map (·.form) = ["it", "'s"] := by decide

/-! ## The number of a key -/

/-- The words of a text. -/
def wordsOf (text : String) : List Word := words (tokenize text.toList)

-- The form of a word is its characters as a string.
#guard (wordsOf "It doesn't.").map (·.chars) ==
  [['I', 't'], ['d', 'o', 'e', 's'], ['n', '\'', 't'], ['.']]
#guard (wordsOf "It doesn't.").map (·.form) == ["It", "does", "n't", "."]

-- Two lists of characters have one number only if they are one list: the length, the order
-- and each character count.
#guard codeOf [] == 0 && codeOf ['a'] != 0
#guard codeOf ['a', 'b'] != codeOf ['b', 'a'] && codeOf ['a'] != codeOf ['a', 'a']
#guard codeOf [Char.ofNat 0, 'a'] != codeOf ['a'] && codeOf ['a', Char.ofNat 0] != codeOf ['a']
#guard codeOf "naïve".toList != codeOf "naive".toList
#guard ((["a", "b", "ab", "ba", "aa", "é", "", "a b"].map codeOfKey).eraseDups).length == 8

-- The number of the key of a word is the number of its key as a string: capital letters,
-- apostrophes and hyphens are those of a word list.
#guard (wordsOf "It DOESN’T work").map (·.code) ==
  ["it", "does", "n't", "work"].map codeOfKey
#guard (wordsOf "It DOESN’T work").all fun word => word.code == codeOfKey word.key
#guard keyCode "Cutting‑Edge" == codeOfKey "cutting-edge"
#guard keyCode "A" == codeOfKey "a" && keyCode "’" == codeOfKey "’"
#guard formKey "Cutting‑Edge" == "cutting-edge" && formKey "’" == "’"

-- A mark is a word of one character.
#guard (wordsOf "So? \"no\".").map (fun word => (word.isMark '?', word.isMark '"', word.isMark '.')) ==
  [(false, false, false), (true, false, false), (false, true, false), (false, false, false),
   (false, true, false), (false, false, true)]

-- The kernel evaluates the number of a key, with no string.
example : (words (tokenize ['I', 't', ' ', 'i', 's'])).map (·.code) =
    [codeOf ['i', 't'], codeOf ['i', 's']] := by decide +kernel

end BarocoTest.Source.Token
