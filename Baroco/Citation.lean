import Baroco.Doc

/-!
# Citations

A citation in pandoc form names a source by its key, as in `[@smith2020]`. A
locator says where in the source the reader finds the words: a page, a
chapter or a section, as in `[@smith2020, p. 12]`.

The test for a locator is simple. A citation has a locator if its text
outside its keys has a digit, a section sign or a paragraph sign. A key with
no brackets has its locator in brackets after it, as in `@smith2020 [p. 12]`.
A locator with no digit, for example a page in Roman numerals, is not seen.

A citation has no words: its place is between two words. `sentenceOf` gives
the sentence of a citation. The obligations of the kind `CITE` and the rule
`STY-Q03` read it.
-/

namespace Baroco

open Baroco.Source

/-- A citation of a block. -/
structure Citation where
  /-- The offset of the first byte in the block. -/
  start : Nat
  /-- The offset after the last byte in the block. -/
  stop : Nat
  /-- The first key of the citation, without `@`. -/
  key : String
  /-- Is the citation in square brackets? A key with no brackets is a part of its sentence. -/
  bracketed : Bool
  /-- Has the citation a locator? -/
  located : Bool
  deriving DecidableEq, Repr

/-- The text without its citation keys: without each `@` and the key after it. `inKey` says
that a key goes on. -/
private def withoutKeys (inKey : Bool) : List Char → List Char
  | [] => []
  | c :: rest =>
    if c == '@' || (inKey && isKeyChar c) then withoutKeys true rest
    else c :: withoutKeys false rest

/-- Has the text a mark of a locator: a digit, a section sign or a paragraph sign? -/
private def hasLocator (text : List Char) : Bool :=
  text.any fun c => c.isDigit || c == '§' || c == '¶'

/-- Has the text after a key with no brackets a locator: after spaces, a pair of square
brackets with a mark of a locator? -/
private def locatorAfter (after : List Char) : Bool :=
  match after.dropWhile (· == ' ') with
  | '[' :: rest => rest.contains ']' && hasLocator (rest.takeWhile (· != ']'))
  | _ => false

/-- The citations of a block, in text order. -/
def citations (block : Block) : List Citation :=
  block.marks.filterMap fun mark =>
    match mark.kind with
    | .cite => (slice block.text mark.start mark.stop).map fun text =>
        let bracketed := text.head? == some '['
        { start := mark.start, stop := mark.stop, bracketed
          key := String.ofList (((text.dropWhile (· != '@')).drop 1).takeWhile isKeyChar)
          located :=
            if bracketed then hasLocator (withoutKeys false text)
            else locatorAfter ((dropBytes mark.stop block.text).getD []) }
    | _ => none

/-- The number of the sentence of a paragraph that has the word with the number `word`. -/
def sentenceWith (para : Para) (word : Nat) : Option Nat :=
  para.sentences.findIdx? fun sentence => sentence.start ≤ word && word < sentence.stop

/--
The number of the sentence of a citation. A citation has no words, so its
place is between two words.

Between two words of one sentence, the citation is of that sentence. Between
two sentences, a citation in brackets is of the sentence before it, because it
follows the words that it supports. A key with no brackets is of the sentence
after it, because it is the subject of that sentence.
-/
def sentenceOf (para : Para) (cite : Citation) : Option Nat :=
  let before := ((para.words.filter (·.start < cite.start)).getLast?).bind fun word =>
    sentenceWith para word.index
  let after := (para.words.find? (·.start ≥ cite.stop)).bind fun word =>
    sentenceWith para word.index
  if cite.bracketed then before <|> after else after <|> before

end Baroco
