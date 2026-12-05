import Baroco.Source.Block

/-!
# Provisional sentences

Before a syntax annotation exists, the server splits a paragraph into
sentences from end marks and a list of abbreviations. A rule that uses this
split says so. The sentences of a syntax annotation replace it.

A sentence ends at `.`, `?`, `!`, `…` or a run of full stops, with two
exceptions. A full stop after an abbreviation or after a single letter other
than `I` does not end a sentence. No end mark ends a sentence before a word in
lower case or before `,`, `;` or `:`. Closing quotation marks, closing
brackets and more end marks after an end mark stay with the sentence, so `?!`
ends one sentence. The straight quotation mark `"` closes a sentence only if
the sentence has an open quotation; if not, it opens the next sentence.

A code span, mathematics and a citation key with no brackets have no words,
and each stands for a word of its sentence: `@smith2020 says no.` is a
sentence. The split reads such a span as a stand-in. A stand-in can start a
sentence after an end mark, also before a word in lower case.

The split is a heuristic, and a wrong split is possible. For example, an
abbreviation at the end of a sentence hides the end.
-/

namespace Baroco.Source

/-- Are the characters `form` a mark that can end a sentence?

Each test of this module reads the characters of a word as a list: the kernel of Lean
compares characters fast, and it compares strings slowly. -/
def isEndMark (form : List Char) : Bool :=
  form == ['?'] || form == ['!'] || form == ['…'] || (!form.isEmpty && form.all (· == '.'))

/-- Are the characters `form` a closing quotation mark or a closing bracket? -/
def isCloser (form : List Char) : Bool :=
  match form with
  | [mark] => ['"', '\'', '”', '’', ')', ']'].contains mark
  | _ => false

/-- Does the word `form` stay with a sentence that an end mark closed? A closing mark and
one more end mark do. -/
def joinsEnd (form : List Char) : Bool := isCloser form || isEndMark form

/-- Is `form` a single letter that takes a full stop, as in `J.` or in `e.g.`? The word `I`
is not: it can end a sentence. -/
private def isInitial (form : List Char) : Bool :=
  match form with
  | [c] => c.isAlpha && c != 'I'
  | _ => false

/-- Can a sentence start with the word `form`? A word in lower case, and a comma, a semicolon
or a colon, continue the sentence before them. -/
private def canStart (form : List Char) : Bool :=
  !([[','], [';'], [':']].contains form) && !(form.head?.any Char.isLower)

/-- What the split reads at one place of a paragraph. -/
inductive Piece where
  /-- A word with the characters `form`. -/
  | word (form : List Char)
  /-- A span with no words that stands for a word. It has no word number. -/
  | standIn
  deriving DecidableEq, Repr

/-- Does the piece stay with a sentence that an end mark closed? -/
private def Piece.joinsEnd : Piece → Bool
  | .word form => Source.joinsEnd form
  | .standIn => false

/-- Can a sentence start with the piece? -/
private def Piece.canStart : Piece → Bool
  | .word form => Source.canStart form
  | .standIn => true

/--
Does the word `form` end a sentence?

`before` is the form of the word before it, if a word is directly before it,
and `after` are the pieces after it. The first piece of `after` that does not
stay with the sentence decides: a sentence must can start with it.
`isAbbreviation` gets the number of the key of a word (`keyCode`).
-/
def endsSentence (isAbbreviation : Nat → Bool) (before : Option (List Char))
    (form : List Char) (after : List Piece) : Bool :=
  isEndMark form &&
  !(form == ['.'] &&
    before.any fun word => isAbbreviation (codeOf (keyChars word)) || isInitial word) &&
  ((after.dropWhile Piece.joinsEnd).head?.all Piece.canStart)

/-- The straight quotation mark. It opens a quotation and it closes one. -/
def straightQuote : List Char := ['"']

/--
The sentences of some pieces from the word number `index` on.

`start` is the number of the first word of the current sentence, `before` is
the form of the word directly before the piece, and `ended` says that an end
mark closed the current sentence, so that only closing marks and end marks can
still join it. `quoted` says that the current sentence has a straight
quotation mark with no partner: only then does the next straight quotation
mark close the sentence. If not, the mark opens the next sentence.

A stand-in has no word number. After an end mark, it starts the next sentence.
-/
private def sentencesFrom (isAbbreviation : Nat → Bool) (start index : Nat)
    (before : Option (List Char)) (ended quoted : Bool) : List Piece → List Span
  | [] => if start < index then [⟨start, index⟩] else []
  | .standIn :: rest =>
    if ended then
      ⟨start, index⟩ :: sentencesFrom isAbbreviation index index none false false rest
    else sentencesFrom isAbbreviation start index none ended quoted rest
  | .word form :: rest =>
    let ends := endsSentence isAbbreviation before form rest
    let isQuote := form == straightQuote
    let joins := if isQuote then quoted else joinsEnd form
    if ended && !joins then
      ⟨start, index⟩ ::
        sentencesFrom isAbbreviation index (index + 1) (some form) ends isQuote rest
    else
      sentencesFrom isAbbreviation start (index + 1) (some form) (ended || ends)
        (quoted != isQuote) rest

/-- Does the mark of a block stand for a word: is it a code span, mathematics, or a citation
key with no brackets? -/
private def standsForWord (block : Block) (mark : Mark) : Bool :=
  match mark.kind with
  | .code | .math => true
  | .cite => ((dropBytes mark.start block.text).bind List.head?) != some '['
  | _ => false

/-- The numbers of the words of a block that follow a stand-in: for each span of the block
that stands for a word, the number of the first word after it. A stand-in after the last
word has the number after the last word. `words` are the words of the block. -/
def standIns (block : Block) (words : List Word) : List Nat :=
  (block.marks.filter (standsForWord block)).map fun mark =>
    ((words.find? (·.start ≥ mark.stop)).map (·.index)).getD words.length

/-- The provisional sentences of the words of a paragraph: spans that cover the words in
order. `isAbbreviation` says whether the key with a number is an abbreviation (`keyCode`).
`standIns` are the numbers of the words that follow a stand-in. -/
def sentences (isAbbreviation : Nat → Bool) (words : List Word)
    (standIns : List Nat := []) : List Span :=
  sentencesFrom isAbbreviation 0 0 none false false <| words.flatMap fun word =>
    (if standIns.contains word.index then [Piece.standIn] else []) ++ [.word word.chars]

end Baroco.Source
