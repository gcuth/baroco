import Baroco.Doc

/-!
# The words of the lexical map

The lexical map of a form links a symbol to the words that express it (the
specification, section 11.4). Tier T4 reads the map to find one word with two
symbols: a step can be valid only if the word means one thing in its two
places (section 11.6, step 7).

`lexWords` gives the words of the maps of some propositions, each with its
symbol and its lemma. Two forms of one word have one lemma:

* in a paragraph with a syntax annotation in force, the lemma of a word is
  the lemma of its row. Only a word of an open class is read: an adjective,
  an adverb, an interjection, a noun, a proper noun or a verb. A word such
  as `a` or `of` is in the words of many symbols, and it has no sense that
  can change;
* in a paragraph with no annotation, the lemma of a word is the key of its
  form, and each word with a letter or a digit is read. The words `cause`
  and `caused` are then two words.

`sharedWord` finds a lemma that two symbols have in two places of the text.
-/

namespace Baroco.Validity

open Baroco.Source
open Baroco.Read

/-- A word of the lexical map of a symbol. -/
structure LexWord where
  /-- The symbol: a predicate or a constant of the signature. -/
  sym : String
  /-- The lemma of the word, as a key. -/
  lemma : String
  /-- The word. -/
  place : Place
  deriving DecidableEq, Repr

/-- The lemma of a word of a paragraph for the lexical map, as a key. A punctuation mark has
none. With a syntax annotation in force, a word of no open class has none. -/
def lemmaOf? (para : Para) (word : Word) : Option String :=
  if !word.isLexical then none else
    match para.rowOf word.index with
    | some row => if row.upos.isOpen then some (formKey row.lemma) else none
    | none => some word.key

/-- The words of the lexical maps of the propositions `props` of a reading, in the order of
the propositions, of the entries of a map and of the words of an entry. An implicit symbol
has no word. -/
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

/-- A lemma that the symbols `first` and `second` have in two places: the first word of
`first`, in the order of `words`, for which `second` has a word with this lemma at another
place, and the first such word of `second`. One word with two symbols is no such pair. -/
def sharedWord (words : List LexWord) (first second : String) : Option (LexWord × LexWord) :=
  (words.filter (·.sym == first)).findSome? fun one =>
    ((words.filter (·.sym == second)).find? fun other =>
      other.lemma == one.lemma && other.place != one.place).map fun other => (one, other)

end Baroco.Validity
