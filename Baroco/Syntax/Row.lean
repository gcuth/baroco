import Baroco.Syntax.UD

/-!
# Annotation rows

A syntax annotation of a paragraph is a list of sentences, and a sentence is a
list of rows, one for each word. This module defines rows in two forms.

A raw row holds what the annotation text says: the ids of the word and of its
head count from 1 within each sentence, and the part of speech and the
relation are strings. The CoNLL-U reader (`Baroco/Wire/Conllu.lean`) produces
raw rows.

A typed row carries the number of its word in the paragraph, counting from 0
as in the word table of the paragraph. Its head is the number of a word of the
paragraph, and its part of speech and relation come from the closed lists of
Universal Dependencies. A raw row with a label outside these lists has no
typed form.
-/

namespace Baroco.Syntax

/-- An alternative analysis of a word: another head and another relation. -/
structure RawAlt where
  /-- The id of the head in the sentence, or 0 for the root. -/
  head : Nat
  /-- The relation label. -/
  relation : String
  /-- Whether the alternative is live (a careful reader could take it) rather than remote. -/
  live : Bool
  deriving DecidableEq, Repr

/-- A row of an annotation file: one word of a sentence, with its columns as strings. -/
structure RawRow where
  /-- Line number in the text, counting from 1. -/
  line : Nat
  /-- Id of the word in its sentence, counting from 1. -/
  id : Nat
  /-- The column FORM. -/
  form : String
  /-- The column LEMMA. -/
  lemma : String
  /-- The column UPOS. -/
  upos : String
  /-- The features from the column FEATS. -/
  features : Features
  /-- The column HEAD: the id of the head in the sentence, or 0 for the root. -/
  head : Nat
  /-- The column DEPREL. -/
  deprel : String
  /-- The alternatives from the column MISC. -/
  alts : List RawAlt
  deriving DecidableEq, Repr

/-- A range line: a token that spans the words with ids `first` to `last`. -/
structure RawRange where
  /-- Line number in the text. -/
  line : Nat
  /-- The id of the first word. -/
  first : Nat
  /-- The id of the last word. -/
  last : Nat
  /-- The form of the token. -/
  form : String
  deriving DecidableEq, Repr

/-- A sentence of an annotation file. -/
structure RawSentence where
  /-- The rows in order, with ids 1, 2, and so on. -/
  rows : List RawRow
  /-- The range lines. -/
  ranges : List RawRange
  deriving DecidableEq, Repr

/-- A raw row with its place in the paragraph. -/
structure Placed where
  /-- Number of the sentence in the paragraph, counting from 0. -/
  sentence : Nat
  /-- Number of the sentence's first word in the paragraph. -/
  first : Nat
  /-- The row. -/
  row : RawRow
  deriving DecidableEq, Repr

/-- The paragraph number of the word with id `id` in a sentence whose first word has number
`first`. The id 0 is not a word: it is the head of the root. -/
def wordNumber (first id : Nat) : Option Nat := if id == 0 then none else some (first + id - 1)

/-- Number of the row's word in the paragraph. -/
def Placed.word (placed : Placed) : Nat := placed.first + placed.row.id - 1

/-- Places the rows of some sentences, numbering the sentences from `sentence` on. `first` is
the number of the first word of the first sentence. -/
private def placeFrom (sentence first : Nat) : List RawSentence → List Placed
  | [] => []
  | current :: rest =>
    current.rows.map (fun row => { sentence, first, row }) ++
    placeFrom (sentence + 1) (first + current.rows.length) rest

/-- Places the rows of the sentences of a paragraph. The words of all sentences are numbered
consecutively, from 0. -/
def place (sentences : List RawSentence) : List Placed := placeFrom 0 0 sentences

/-- An alternative analysis of a word. -/
structure Alt where
  /-- Number of the head in the paragraph. The root has no head. -/
  head : Option Nat
  /-- The relation. -/
  relation : Relation
  /-- Whether the alternative is live, that is, a careful reader could take it. -/
  live : Bool
  deriving DecidableEq, Repr

/-- A typed row: one word of a paragraph with its analysis. -/
structure Row where
  /-- Number of the word in the paragraph, counting from 0. -/
  word : Nat
  /-- Number of the sentence in the paragraph. -/
  sentence : Nat
  /-- The form of the word. -/
  form : String
  /-- The lemma of the word. -/
  lemma : String
  /-- The part of speech. -/
  upos : Upos
  /-- The features. -/
  features : Features
  /-- Number of the head in the paragraph. The root of a sentence has no head. -/
  head : Option Nat
  /-- The relation of the word to its head. -/
  relation : Relation
  /-- The subtype of the relation label, if the label has a subtype that is not in the list.
  The relation is then the universal relation of the label. -/
  unknownSubtype : Option String := none
  /-- The alternative analyses of the word. -/
  alts : List Alt := []
  deriving DecidableEq, Repr

/-- A label of a raw row that is in none of the closed lists. -/
inductive LabelFault where
  /-- The column UPOS is not a part of speech. -/
  | tag (text : String)
  /-- The column DEPREL is not a relation. -/
  | relation (text : String)
  /-- The relation of an alternative is not a relation. -/
  | altRelation (text : String)
  deriving DecidableEq, Repr

/-- Converts a row to its typed form, or reports the first label that is in no list. The
part of speech is checked first, then the relation, then the relations of the
alternatives. -/
def Placed.typed (placed : Placed) : Except LabelFault Row := do
  let raw := placed.row
  let some upos := Upos.parse raw.upos | throw (.tag raw.upos)
  let label := readLabel raw.deprel
  let some relation := label.relation | throw (.relation raw.deprel)
  let alts ← raw.alts.mapM fun alt =>
    match (readLabel alt.relation).relation with
    | some other => pure { head := wordNumber placed.first alt.head, relation := other, live := alt.live }
    | none => throw (.altRelation alt.relation)
  pure {
    word := placed.word
    sentence := placed.sentence
    form := raw.form
    lemma := raw.lemma
    upos
    features := raw.features
    head := wordNumber placed.first raw.head
    relation
    unknownSubtype := match label with
      | .unknownSubtype _ subtype => some subtype
      | _ => none
    alts }

end Baroco.Syntax
