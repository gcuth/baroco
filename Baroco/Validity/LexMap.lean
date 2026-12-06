import Baroco.Doc

/-!
# Words of the lexical map

The lexical map of a form links each symbol to the words that express it. Tier T4 reads the
map to find a word that carries two symbols at two places: the step can then be valid only if
the word means the same thing in both places (`Baroco.Validity.identifiedOf`).

`lexWords` lists the words in the maps of some propositions, each with its symbol and lemma.
Two forms of the same word share a lemma:

* in a paragraph with a syntax annotation in force, a word's lemma is the lemma of its row.
  Only words of an open class count: adjectives, adverbs, interjections, nouns, proper nouns
  and verbs. A word such as `a` or `of` turns up in the words of many symbols and has no sense
  that can shift;
* in a paragraph without an annotation, a word's lemma is the key of its form, and every word
  that contains a letter or a digit counts. `cause` and `caused` are then two different words.

`sharedWord` finds a lemma that two symbols share at two different places in the text.
-/

namespace Baroco.Validity

open Baroco.Source
open Baroco.Read

/-- A word in the lexical map of a symbol. -/
structure LexWord where
  /-- The symbol: a predicate or a constant of the signature. -/
  sym : String
  /-- The lemma of the word, as a key. -/
  lemma : String
  /-- The place of the word. -/
  place : Place
  deriving DecidableEq, Repr

/-- The lemma of a paragraph word for the lexical map, as a key. A punctuation mark has none,
and so does a word outside the open classes when a syntax annotation is in force. -/
def lemmaOf? (para : Para) (word : Word) : Option String :=
  if !word.isLexical then none else
    match para.rowOf word.index with
    | some row => if row.upos.isOpen then some (formKey row.lemma) else none
    | none => some word.key

/-- The words in the lexical maps of the reading's propositions `props`, ordered by
proposition, then by map entry, then by word. An implicit symbol has no words. -/
def lexWords (doc : Doc) (reading : Reading) (props : List String) : List LexWord :=
  props.flatMap fun prop =>
    (((reading.forms.of? prop).map (·.lex)).getD []).flatMap fun entry =>
      match entry.place.bind fun place =>
        (doc.paras.find? (·.block.id == place.para)).map fun para => (place, para) with
      | none => []
      | some (place, para) =>
        (para.words.filter fun word =>
          place.span.start ≤ word.index && word.index < place.span.stop).filterMap fun word =>
          (lemmaOf? para word).map fun lemma =>
            { sym := entry.sym, lemma, place := ⟨place.para, ⟨word.index, word.index + 1⟩⟩ }

/-- A lemma that the symbols `first` and `second` share at two places: the first word of
`first`, in the order of `words`, for which `second` has a word with the same lemma at another
place, paired with the first such word of `second`. A single word that carries both symbols
is not such a pair. -/
def sharedWord (words : List LexWord) (first second : String) : Option (LexWord × LexWord) :=
  (words.filter (·.sym == first)).findSome? fun one =>
    ((words.filter (·.sym == second)).find? fun other =>
      other.lemma == one.lemma && other.place != one.place).map fun other => (one, other)

end Baroco.Validity
