import Baroco.Syntax.UD

/-!
# The rows of a syntax annotation

A syntax annotation of a paragraph is a list of sentences, and a sentence is
a list of rows: one row for each word. This module has the rows in two
forms.

A raw row is a row as the text of the annotation gives it: the id of the word
and the id of its head count from 1 in each sentence, and the part of speech
and the relation are text. The reader of CoNLL-U text makes raw rows
(`Baroco/Wire/Conllu.lean`).

A typed row has the number of its word in the paragraph, where the first word
has the number 0, as in the word table of the paragraph. Its head is the
number of a word of the paragraph, and its part of speech and its relation
are of the closed lists of Universal Dependencies. A raw row with a label
that is in no list has no typed form.
-/

namespace Baroco.Syntax

/-- A second analysis of a word: another head and another relation. -/
structure RawAlt where
  /-- The id of the head in the sentence, or 0 for the root. -/
  head : Nat
  /-- The label of the relation. -/
  relation : String
  /-- Is the analysis live: could a careful reader take it? If not, it is remote. -/
  live : Bool
  deriving DecidableEq, Repr

/-- A row of a file: one word of a sentence, with its columns as text. -/
structure RawRow where
  /-- The number of the line in the text. The first line has the number 1. -/
  line : Nat
  /-- The id of the word in its sentence. The first word has the id 1. -/
  id : Nat
  /-- The column FORM. -/
  form : String
  /-- The column LEMMA. -/
  lemma : String
  /-- The column UPOS. -/
  upos : String
  /-- The features of the column FEATS. -/
  features : Features
  /-- The column HEAD: the id of the head in the sentence, or 0 for the root. -/
  head : Nat
  /-- The column DEPREL. -/
  deprel : String
  /-- The alternatives of the column MISC. -/
  alts : List RawAlt
  deriving DecidableEq, Repr

/-- A range line: a token that is the words with the ids `first` to `last`. -/
structure RawRange where
  /-- The number of the line in the text. -/
  line : Nat
  /-- The id of the first word. -/
  first : Nat
  /-- The id of the last word. -/
  last : Nat
  /-- The form of the token. -/
  form : String
  deriving DecidableEq, Repr

/-- A sentence of a file. -/
structure RawSentence where
  /-- The rows, in order: the ids are 1, 2, and so on. -/
  rows : List RawRow
  /-- The range lines. -/
  ranges : List RawRange
  deriving DecidableEq, Repr

/-- A raw row with its place in the paragraph. -/
structure Placed where
  /-- The number of the sentence in the paragraph. The first sentence has the number 0. -/
  sentence : Nat
  /-- The number of the first word of the sentence in the paragraph. -/
  first : Nat
  /-- The row. -/
  row : RawRow
  deriving DecidableEq, Repr

/-- The number in the paragraph of the word with the id `id` of a sentence whose first word
has the number `first`. The id 0 is no word: it is the head of the root. -/
def wordNumber (first id : Nat) : Option Nat := if id == 0 then none else some (first + id - 1)

/-- The number of the word of a row in the paragraph. -/
def Placed.word (placed : Placed) : Nat := placed.first + placed.row.id - 1

/-- The rows of some sentences from the sentence number `sentence` on, each with its place.
`first` is the number of the first word of the first of these sentences. -/
private def placeFrom (sentence first : Nat) : List RawSentence → List Placed
  | [] => []
  | current :: rest =>
    current.rows.map (fun row => { sentence, first, row }) ++
    placeFrom (sentence + 1) (first + current.rows.length) rest

/-- The rows of the sentences of a paragraph, each with its place: the words of the
sentences follow each other, and the first word of the first sentence has the number 0. -/
def place (sentences : List RawSentence) : List Placed := placeFrom 0 0 sentences

/-- A second analysis of a word. -/
structure Alt where
  /-- The number of the head in the paragraph. The root has no head. -/
  head : Option Nat
  /-- The relation. -/
  relation : Relation
  /-- Is the analysis live: could a careful reader take it? -/
  live : Bool
  deriving DecidableEq, Repr

/-- A typed row: one word of a paragraph with its analysis. -/
structure Row where
  /-- The number of the word in the paragraph. The first word has the number 0. -/
  word : Nat
  /-- The number of the sentence in the paragraph. -/
  sentence : Nat
  /-- The form of the word. -/
  form : String
  /-- The lemma of the word. -/
  lemma : String
  /-- The part of speech. -/
  upos : Upos
  /-- The features. -/
  features : Features
  /-- The number of the head in the paragraph. The root of a sentence has no head. -/
  head : Option Nat
  /-- The relation of the word to its head. -/
  relation : Relation
  /-- The subtype of the label of the relation, if the label has a subtype that is not in
  the list. The relation is then the universal relation of the label. -/
  unknownSubtype : Option String := none
  /-- The second analyses of the word. -/
  alts : List Alt := []
  deriving DecidableEq, Repr

/-- A label of a raw row that is in no list. -/
inductive LabelFault where
  /-- The column UPOS is no part of speech. -/
  | tag (text : String)
  /-- The column DEPREL is no relation. -/
  | relation (text : String)
  /-- The relation of an alternative is no relation. -/
  | altRelation (text : String)
  deriving DecidableEq, Repr

/-- The typed form of a row, or the first label of the row that is in no list: the part of
speech, then the relation, then the relations of the alternatives. -/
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
