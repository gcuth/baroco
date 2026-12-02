import Baroco.Lexicon.Lex
import Baroco.Source.Block

/-!
# The audit of the words of a document

A rule cannot flag a word that nobody classified. The audit lists the words
of a document that need a decision: a word that is not in the list of common
words, has no register in the lexicon and is in no class of the lexicon. The
owner or a reader gives such a word a register: `technical`, `proper`, `rare`
or `plain`.

A word is compared by the key of its form. These need no decision:

* a word with a digit, and a word of one character: they are no words of the
  vocabulary;
* the second word of a token, such as `n't`: it is a part of a contraction;
* a compound with hyphens, if each of its parts needs no decision.

Before a syntax annotation gives lemmas, the audit reads forms. The list of
common words has the forms of each word.
-/

namespace Baroco

open Baroco.Source

/-- A word of a document that nobody classified. -/
structure Undecided where
  /-- The key of the form of the word. -/
  form : String
  /-- The number of places of the word in the document. -/
  count : Nat
  /-- The paragraph of the first place. -/
  para : ParaId
  /-- The span of the first place: one word. -/
  span : Span
  deriving DecidableEq, Repr

/-- Is the key `key` a word of the vocabulary: two characters or more, with a letter and
with no digit? -/
private def isVocabulary (key : String) : Bool :=
  let chars := key.toList
  chars.length ≥ 2 && chars.any isWordChar && !chars.any Char.isDigit

/-- Is the key `key` a member of a class of the lexicon, as a form? -/
private def isMember (lexicon : Lexicon) (key : String) : Bool :=
  lexicon.classes.any fun (_, members) => members.contains (.form key)

/-- The parts of a key between its hyphens. `part` holds the characters of the current part,
last character first. The kernel evaluates this function; it does not evaluate
`String.splitOn`. -/
private def hyphenParts (part : List Char) : List Char → List String
  | [] => [String.ofList part.reverse]
  | c :: rest =>
    if c == '-' then String.ofList part.reverse :: hyphenParts [] rest
    else hyphenParts (c :: part) rest

/-- Did somebody classify the word with the key `key`? The word is common, it has a register,
or it is in a class of the lexicon. A compound with hyphens is also classified if each of
its parts is. -/
private def isDecided (isCommon : String → Bool) (lexicon : Lexicon) (key : String) : Bool :=
  let known (part : String) : Bool :=
    isCommon part || (lexicon.register.lookup part).isSome || isMember lexicon part
  known key || (key.toList.contains '-' && (hyphenParts [] key.toList).all known)

/-- The keys of the words of a block that the audit reads, each with the number of the word.
The second word of a token is a part of a contraction, so the audit does not read it. -/
private def auditedKeys (block : Block) : List (Nat × String) :=
  let words := block.words
  (words.zip (none :: words.map fun word => some word.token)).filterMap fun (word, before) =>
    let key := word.key
    if before != some word.token && isVocabulary key then some (word.index, key) else none

/-- The undecided words with one more place: the word with the key `key` at the word `index`
of the paragraph `para`. A word that is in the list has one more place. -/
private def note (found : List Undecided) (para : ParaId) (index : Nat) (key : String) :
    List Undecided :=
  if found.any (·.form == key) then
    found.map fun word => if word.form == key then { word with count := word.count + 1 } else word
  else found ++ [{ form := key, count := 1, para, span := ⟨index, index + 1⟩ }]

/-- The words of some blocks that nobody classified, in the order of their first places.
`isCommon` says whether a key is in the list of common words. -/
def audit (isCommon : String → Bool) (lexicon : Lexicon) (blocks : List Block) : List Undecided :=
  blocks.foldl (init := []) fun found block =>
    (auditedKeys block).foldl (init := found) fun found (index, key) =>
      if isDecided isCommon lexicon key then found else note found block.id index key

end Baroco
