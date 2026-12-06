import Baroco.Doc

/-!
# Citations

A pandoc citation names a source by its key, as in `[@smith2020]`. A locator
says where in the source the cited words are: a page, chapter or section, as
in `[@smith2020, p. 12]`.

The locator test is deliberately simple. A bracketed citation has a locator
if its text outside the keys contains a digit, a section sign or a paragraph
sign. A bare key takes its locator from brackets right after it, as in
`@smith2020 [p. 12]`. A locator without a digit, such as a page in Roman
numerals, goes undetected.

A citation contains no words: it sits between two words. `sentenceOf` finds
the sentence it belongs to, for the `CITE` obligations and the rule `STY-Q03`.
-/

namespace Baroco

open Baroco.Source

/-- A citation of a block. -/
structure Citation where
  /-- Byte offset of the start, within the block. -/
  start : Nat
  /-- Byte offset just past the end, within the block. -/
  stop : Nat
  /-- First key of the citation, without `@`. -/
  key : String
  /-- Whether the citation is in square brackets. A bare key is part of its sentence. -/
  bracketed : Bool
  /-- Whether the citation has a locator. -/
  located : Bool
  deriving DecidableEq, Repr

/-- Removes every `@` and the key that follows it. `inKey` is true while inside a key. -/
private def withoutKeys (inKey : Bool) : List Char → List Char
  | [] => []
  | c :: rest =>
    if c == '@' || (inKey && isKeyChar c) then withoutKeys true rest
    else c :: withoutKeys false rest

/-- Whether the text contains a locator mark: a digit, a section sign or a paragraph sign. -/
private def hasLocator (text : List Char) : Bool :=
  text.any fun c => c.isDigit || c == '§' || c == '¶'

/-- Whether the text after a bare key starts, after any spaces, with square brackets that
contain a locator mark. -/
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

/-- Index of the sentence in the paragraph that contains word number `word`. -/
def sentenceWith (para : Para) (word : Nat) : Option Nat :=
  para.sentences.findIdx? fun sentence => sentence.start ≤ word && word < sentence.stop

/--
Index of the sentence a citation belongs to. A citation contains no words, so
it sits between two words.

Between two words of one sentence, it belongs to that sentence. Between two
sentences, a bracketed citation belongs to the sentence before it, because it
follows the words it supports; a bare key belongs to the sentence after it,
because it is that sentence's subject. With no word on the preferred side, the
other side decides.
-/
def sentenceOf (para : Para) (cite : Citation) : Option Nat :=
  let before := ((para.words.filter (·.start < cite.start)).getLast?).bind fun word =>
    sentenceWith para word.index
  let after := (para.words.find? (·.start ≥ cite.stop)).bind fun word =>
    sentenceWith para word.index
  if cite.bracketed then before <|> after else after <|> before

end Baroco
