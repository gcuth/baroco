import Baroco.Source.Block

/-!
# Provisional sentences

Before a syntax annotation exists, the server splits a paragraph into
sentences using end marks and a list of abbreviations. A rule that relies on
this split says so. Once a syntax annotation exists, its sentences replace the
split.

A sentence ends at `.`, `?`, `!`, `…` or a run of full stops, with two
exceptions. A full stop after an abbreviation, or after a single letter other
than `I`, does not end a sentence. No end mark ends a sentence before a
lower-case word or before `,`, `;` or `:`. Closing quotation marks, closing
brackets and further end marks that follow an end mark stay with the sentence,
so `?!` ends one sentence. The straight quotation mark `"` closes a sentence
only if the sentence has an open quotation; otherwise it opens the next
sentence.

Code spans, mathematics and citation keys without brackets contain no words,
but each stands for a word of its sentence: `@smith2020 says no.` is a
sentence. The split treats such a span as a stand-in. After an end mark, a
stand-in starts a new sentence, even before a lower-case word.

The split is a heuristic and can be wrong. For example, an abbreviation at the
end of a sentence hides the end of the sentence.
-/

namespace Baroco.Source

/-- Whether `form` is a mark that can end a sentence.

Every test in this module takes the characters of a word as a list, because the Lean kernel
compares characters quickly and strings slowly. -/
def isEndMark (form : List Char) : Bool :=
  form == ['?'] || form == ['!'] || form == ['…'] || (!form.isEmpty && form.all (· == '.'))

/-- Whether `form` is a closing quotation mark or a closing bracket. -/
def isCloser (form : List Char) : Bool :=
  match form with
  | [mark] => ['"', '\'', '”', '’', ')', ']'].contains mark
  | _ => false

/-- Whether the word `form` stays with a sentence that an end mark has closed, as closing
marks and further end marks do. -/
def joinsEnd (form : List Char) : Bool := isCloser form || isEndMark form

/-- Whether `form` is a single letter that takes a full stop, as in `J.` or `e.g.`. The word
`I` does not count, because it can end a sentence. -/
private def isInitial (form : List Char) : Bool :=
  match form with
  | [c] => c.isAlpha && c != 'I'
  | _ => false

/-- Whether a sentence can start with the word `form`. A lower-case word, a comma, a semicolon
or a colon continues the sentence before it. -/
private def canStart (form : List Char) : Bool :=
  !([[','], [';'], [':']].contains form) && !(form.head?.any Char.isLower)

/-- One item that the split reads in a paragraph. -/
inductive Piece where
  /-- A word whose characters are `form`. -/
  | word (form : List Char)
  /-- A span without words that stands for a word. It has no word number. -/
  | standIn
  deriving DecidableEq, Repr

/-- Whether the piece stays with a sentence that an end mark has closed. -/
private def Piece.joinsEnd : Piece → Bool
  | .word form => Source.joinsEnd form
  | .standIn => false

/-- Whether a sentence can start with the piece. -/
private def Piece.canStart : Piece → Bool
  | .word form => Source.canStart form
  | .standIn => true

/--
Whether the word `form` ends a sentence.

`before` is the form of the word directly before it, if there is one, and
`after` holds the pieces after it. The first piece in `after` that does not
stay with the sentence decides: a sentence must be able to start with it.
`isAbbreviation` takes the number of a word's key (`keyCode`).
-/
def endsSentence (isAbbreviation : Nat → Bool) (before : Option (List Char))
    (form : List Char) (after : List Piece) : Bool :=
  isEndMark form &&
  !(form == ['.'] &&
    before.any fun word => isAbbreviation (codeOf (keyChars word)) || isInitial word) &&
  ((after.dropWhile Piece.joinsEnd).head?.all Piece.canStart)

/-- The straight quotation mark, which both opens and closes a quotation. -/
def straightQuote : List Char := ['"']

/--
Splits pieces into sentences, starting at word number `index`.

`start` is the number of the first word of the current sentence, and `before`
is the form of the word directly before the next piece. `ended` records that
an end mark has closed the current sentence, so only closing marks and end
marks can still join it. `quoted` records that the current sentence has an
unpaired straight quotation mark: only then does the next straight quotation
mark close the sentence; otherwise the mark opens the next sentence.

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

/-- Whether a mark of a block stands for a word, that is, whether it is a code span,
mathematics, or a citation key without brackets. -/
private def standsForWord (block : Block) (mark : Mark) : Bool :=
  match mark.kind with
  | .code | .math => true
  | .cite => ((dropBytes mark.start block.text).bind List.head?) != some '['
  | _ => false

/-- For every span of a block that stands for a word, the number of the first word after it.
A stand-in after the last word gets the number one past the last word. `words` are the
words of the block. -/
def standIns (block : Block) (words : List Word) : List Nat :=
  (block.marks.filter (standsForWord block)).map fun mark =>
    ((words.find? (·.start ≥ mark.stop)).map (·.index)).getD words.length

/-- Splits the words of a paragraph into provisional sentences: spans that cover the words in
order. `isAbbreviation` tells whether the key with a given number (`keyCode`) is an
abbreviation. `standIns` holds the numbers of the words that follow a stand-in. -/
def sentences (isAbbreviation : Nat → Bool) (words : List Word)
    (standIns : List Nat := []) : List Span :=
  sentencesFrom isAbbreviation 0 0 none false false <| words.flatMap fun word =>
    (if standIns.contains word.index then [Piece.standIn] else []) ++ [.word word.chars]

end Baroco.Source
