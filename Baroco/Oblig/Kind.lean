import Baroco.Source.Block

/-!
# The kinds of obligation

An obligation is a question that the server puts to the reader of a text, at
a place in the text: a pronoun asks what it refers to, and a connective asks
which relation it signals. The specification, section 8.2, gives the kinds.
This build has the kinds of milestone M3, and the kinds `SCOPE`, `MODAL`,
`QUANT`, `NEGC` and `TERM` of milestone M4. It has the kind `RANGE` too,
which is not in that section: the rule `STY-S08` of the specification,
appendix A, reads the answer of a reader about the scale of a range, and a
reader gives an answer to an obligation. Of the kinds of milestone M7, it
has the kinds `DEF`, `CMP`, `EX`, `QUOTE` and `CITE`.

This module holds the closed lists that the obligations, the triggers of the
lexicon and the answers of a reading share: the kinds, the relations that a
connective can signal, and the reasons with which a reader says that a
question does not apply. It also holds the record of an obligation.

A reading discharges an obligation with an answer of the form of its kind, or
with a reason from the closed list of the kind (section 8.1). The lists are
short. A form with another sense, such as `such` as a word of degree, raises
no real question (`other-sense`). A form in quoted words is a question for the
author of those words (`quoted`). Each sentence has a unit, so the kind `UNIT`
has no reason. A connective with another sense has the relation `none`, which
is an answer, so the kind `CONN` has only the reason `quoted`. A sentence
raises the kind `SCOPE` for its scope-bearing words: the reason `other-sense`
says that fewer than two of them bear scope there. For the kind `NEGC`, the
same reason says that the words after the negation do not correct a denial,
as in `not only ... but also`. For the kind `TERM`, it says that the word is
not the technical term there. For the kind `RANGE`, it says that the words
give no range, as in `from here it is easy to see`. For the kind `DEF`, it
says that the phrase names no one thing, as in `on the other hand`. For the
kind `CMP`, it
says that the word makes no comparison, as in `more or less`. For the kind
`EX`, it says that the form introduces no example, as in `consider the
offer`. For the kind `QUOTE`, it says that the marks quote the words of no
speaker, as for a word that the text mentions. For the kind `CITE`, it says
that the mark is no citation of a source.
-/

namespace Baroco.Oblig

open Baroco.Source

/-- A kind of obligation. -/
inductive Kind where
  /-- What is said here, with what force, by whom? Each sentence raises it. -/
  | unit
  /-- What does it refer to? -/
  | ref
  /-- Which relation, between which units? -/
  | conn
  /-- Whose view is this, how far does it extend, and does the author endorse it? -/
  | attr
  /-- What in the text supports the marked claim? -/
  | stance
  /-- Is it a real question, and where is it answered? Each sentence that ends in a question
  mark raises it. -/
  | quest
  /-- What is promised, and where is it delivered? -/
  | prom
  /-- What does it point at? -/
  | back
  /-- Which takes scope over which? A sentence with two scope-bearing words or more raises
  it. -/
  | scope
  /-- Which kind of modality? -/
  | modal
  /-- How many, of which domain? -/
  | quant
  /-- Was the denied claim put forward, and where? A negation with a correction after it
  raises it: `not ..., but ...`. -/
  | negc
  /-- Which sense? The first use of a word with the register `technical` raises it, and each
  use of such a word that has senses in the lexicon. -/
  | term
  /-- What makes it definite? A singular noun phrase with the determiner `the` raises it, if
  no earlier word of the document mentions its noun. Only a paragraph with a syntax
  annotation has such obligations. -/
  | definite
  /-- What does it compare with? A comparative with no end form after it raises it: `the
  new tool is faster`, with no `than`. -/
  | cmp
  /-- Which general claim does it give an example of? -/
  | ex
  /-- Who is quoted? Each quotation raises it. -/
  | quote
  /-- Which claim does the citation support? Each sentence with a citation raises it. -/
  | cite
  /-- Which scale joins the two ends of the range? The start form of a range with its end
  form after it raises it: `from ... to ...`. -/
  | range
  deriving DecidableEq, Repr

namespace Kind

/-- Each kind of this build, in the order of the specification. The kind `RANGE` is the last
one: the specification does not have it. -/
def all : List Kind :=
  [.unit, .ref, .conn, .attr, .stance, .quest, .prom, .back, .scope, .modal, .quant, .negc,
   .term, .definite, .cmp, .ex, .quote, .cite, .range]

/-- The name of a kind, as the id of an obligation has it. -/
def name : Kind → String
  | .unit => "UNIT"
  | .ref => "REF"
  | .conn => "CONN"
  | .attr => "ATTR"
  | .stance => "STANCE"
  | .quest => "QUEST"
  | .prom => "PROM"
  | .back => "BACK"
  | .scope => "SCOPE"
  | .modal => "MODAL"
  | .quant => "QUANT"
  | .negc => "NEGC"
  | .term => "TERM"
  | .definite => "DEF"
  | .cmp => "CMP"
  | .ex => "EX"
  | .quote => "QUOTE"
  | .cite => "CITE"
  | .range => "RANGE"

/-- The kind with the name `name`. -/
def parse (name : String) : Option Kind := all.find? (·.name == name)

/-- The place of a kind in the order of the kinds. -/
def rank (kind : Kind) : Nat := (all.takeWhile (· != kind)).length

/-- Has the lexicon forms for the kind? A sentence raises the kinds `UNIT` and `QUEST`, so
these two have no forms. A word with the register `technical` raises the kind `TERM`: the
registers of the lexicon are no forms of a kind. A noun phrase of a syntax annotation raises
the kind `DEF`, a quotation raises the kind `QUOTE`, and a citation raises the kind `CITE`. -/
def hasTriggers : Kind → Bool
  | .unit | .quest | .term | .definite | .quote | .cite => false
  | _ => true

/-- Does a form of the kind raise an obligation at each place where it matches the words?
The forms of the kind `SCOPE` do not: they are scope-bearing forms, and a sentence with two
scope-bearing items or more raises one obligation. The forms of the kinds `NEGC` and `RANGE`
do not: a negation with a correction form after it raises one obligation, and so does the
start form of a range with its end form after it. The forms of the kind `CMP` do not: a
comparative raises an obligation only if no end form follows it. -/
def raisesAtTrigger : Kind → Bool
  | .unit | .quest | .scope | .negc | .term | .definite | .cmp | .quote | .cite | .range => false
  | _ => true

/-- The kinds whose forms are scope-bearing (the specification, appendix B): the forms of
the kind `SCOPE`, the modal words and the quantifiers. -/
def scopeBearing : List Kind := [.scope, .modal, .quant]

/-- The name of the form of answer that discharges an obligation of the kind. -/
def answerType : Kind → String
  | .unit => "units"
  | .ref => "reference"
  | .conn => "relation"
  | .attr => "attribution"
  | .stance => "support"
  | .quest => "question"
  | .prom => "promise"
  | .back => "pointer"
  | .scope => "order"
  | .modal => "modality"
  | .quant => "quantity"
  | .negc => "denial"
  | .term => "sense"
  | .definite => "definiteness"
  | .cmp => "standard"
  | .ex => "instance"
  | .quote => "source"
  | .cite => "claim"
  | .range => "scale"

end Kind

/-- A reason with which a reader says that the question of an obligation does not apply. -/
inductive NaReason where
  /-- The form has another sense here, and this sense raises no such question. -/
  | otherSense
  /-- The form is in quoted words: the question is for the author of those words. -/
  | quoted
  deriving DecidableEq, Repr

namespace NaReason

/-- Each reason. -/
def all : List NaReason := [.otherSense, .quoted]

/-- The name of a reason on the wire. -/
def name : NaReason → String
  | .otherSense => "other-sense"
  | .quoted => "quoted"

/-- The reason with the name `name`. -/
def parse (name : String) : Option NaReason := all.find? (·.name == name)

end NaReason

/-- The closed list of the reasons of a kind. -/
def Kind.naReasons : Kind → List NaReason
  | .unit => []
  | .conn | .quest => [.quoted]
  | .ref | .attr | .stance | .prom | .back | .scope | .modal | .quant | .negc | .term
  | .definite | .cmp | .ex | .quote | .cite | .range =>
    [.otherSense, .quoted]

/-- The relation that a connective signals between two units of a text (the specification,
section 7.4). -/
inductive Link where
  /-- The text offers the first unit as a reason to accept the second. -/
  | inference
  /-- The text says why the second unit is so, and takes it as given. -/
  | explanation
  /-- The first unit is a condition of the second. -/
  | condition
  /-- The text grants the first unit and holds to the second. -/
  | concession
  /-- The two units are in contrast. -/
  | contrast
  /-- The two units are in an order in time. -/
  | temporal
  /-- The first unit is the purpose of the second. -/
  | purpose
  /-- The second unit says more about the first. -/
  | elaboration
  /-- The second unit is an instance of the first. -/
  | instance
  /-- The second unit says the first again. -/
  | restatement
  /-- The two units are alternatives. -/
  | alternative
  /-- The second unit adds to the first. -/
  | addition
  /-- The word signals no relation between units here. -/
  | unrelated
  deriving DecidableEq, Repr

namespace Link

/-- Each relation, in the order of the specification. -/
def all : List Link :=
  [.inference, .explanation, .condition, .concession, .contrast, .temporal, .purpose,
   .elaboration, .instance, .restatement, .alternative, .addition, .unrelated]

/-- The name of a relation on the wire. -/
def name : Link → String
  | .inference => "inference"
  | .explanation => "explanation"
  | .condition => "condition"
  | .concession => "concession"
  | .contrast => "contrast"
  | .temporal => "temporal"
  | .purpose => "purpose"
  | .elaboration => "elaboration"
  | .instance => "instance"
  | .restatement => "restatement"
  | .alternative => "alternative"
  | .addition => "addition"
  | .unrelated => "none"

/-- The relation with the name `name`. -/
def parse (name : String) : Option Link := all.find? (·.name == name)

end Link

/-- What raised an obligation. -/
inductive Origin where
  /-- A sentence of the paragraph. -/
  | sentence
  /-- A clause of the syntax annotation of the paragraph. -/
  | clause
  /-- The subject of a clause of the syntax annotation of the paragraph. -/
  | subject
  /-- A word that the syntax annotation of the paragraph gives the comparative degree. -/
  | comparative
  /-- A noun phrase of the syntax annotation of the paragraph. -/
  | phrase
  /-- A quotation: the words between two quotation marks, or a block quotation. -/
  | quotation
  /-- A citation of a source, or the citations of one sentence. -/
  | citation
  /-- A trigger of the lexicon, with its text. -/
  | trigger (text : String)
  /-- A word with the register `technical` in the lexicon, with the key of the term: the
  word of the lexicon that has the register. `senses` has the ids of the senses that the
  lexicon gives to the term, if the text uses it in more than one sense. -/
  | term (key : String) (senses : List String := [])
  deriving DecidableEq, Repr

namespace Origin

/-- The name of an origin on the wire. -/
def name : Origin → String
  | .sentence => "sentence"
  | .clause => "clause"
  | .subject => "subject"
  | .comparative => "comparative"
  | .phrase => "phrase"
  | .quotation => "quotation"
  | .citation => "citation"
  | .trigger _ => "trigger"
  | .term .. => "term"

/-- The text of the trigger, if a trigger raised the obligation. -/
def triggerText : Origin → Option String
  | .trigger text => some text
  | _ => none

/-- The key of the term, if a technical term raised the obligation. -/
def termKey : Origin → Option String
  | .term key _ => some key
  | _ => none

/-- The ids of the senses of the term, if a technical term with senses raised the
obligation. -/
def senses : Origin → List String
  | .term _ found => found
  | _ => []

end Origin

/-- The key of an obligation: its paragraph, its kind and its first word. A paragraph has
one obligation of a kind at a word, at most. -/
structure Key where
  /-- The paragraph. -/
  para : ParaId
  /-- The kind. -/
  kind : Kind
  /-- The number of the first word. -/
  word : Nat
  deriving DecidableEq, Repr

namespace Key

/-- The text of a key: `O`, the paragraph, the kind and the first word, as in
`O:p01:CONN:6`. -/
def toString (key : Key) : String := s!"O:{key.para}:{key.kind.name}:{key.word}"

/-- The parts of some characters between the colons. -/
private def parts (text : List Char) : List (List Char) :=
  text.foldr (init := [[]]) fun char found =>
    match found with
    | part :: rest => if char == ':' then [] :: part :: rest else (char :: part) :: rest
    | [] => [[char]]

/-- The key with the text `text`, if `text` is the text of a key. -/
def parse (text : String) : Option Key :=
  match parts text.toList with
  | [['O'], para, kind, word] =>
    match ParaId.parse (String.ofList para), Kind.parse (String.ofList kind) with
    | some para, some kind =>
      let key : Key := { para, kind, word := numberOf word }
      if key.toString == text then some key else none
    | _, _ => none
  | _ => none

/-- Is the key `first` before the key `second`: by the paragraph, then by the word, then by
the kind? This is the order of the obligations of a document whose paragraphs are in the
order of their ids. -/
def isBefore (first second : Key) : Bool :=
  first.para.number < second.para.number ||
  (first.para == second.para &&
    (first.word < second.word ||
     (first.word == second.word && first.kind.rank < second.kind.rank)))

end Key

/-- An obligation: a question at some words of a paragraph. -/
structure Obligation where
  /-- The kind. -/
  kind : Kind
  /-- The paragraph. -/
  para : ParaId
  /-- The words that raise the question. -/
  span : Span
  /-- The question, as text for a reader. -/
  question : String
  /-- What raised the obligation. -/
  origin : Origin
  /-- For the kind `SCOPE`: the words of each scope-bearing item, in text order. An answer
  names an item by its first word. -/
  items : List Span := []
  deriving DecidableEq, Repr

namespace Obligation

/-- The key of an obligation. -/
def key (obligation : Obligation) : Key :=
  { para := obligation.para, kind := obligation.kind, word := obligation.span.start }

/-- The id of an obligation: the text of its key, as in `O:p01:CONN:6`. The id does not
change when another paragraph changes. -/
def id (obligation : Obligation) : String := obligation.key.toString

/-- The name of the form of answer that discharges the obligation. -/
def answerType (obligation : Obligation) : String := obligation.kind.answerType

end Obligation

/-- A place where a narrow trigger matches the words and raises no obligation. -/
structure Silent where
  /-- The kind of obligation of the trigger. -/
  kind : Kind
  /-- The paragraph. -/
  para : ParaId
  /-- The words that the trigger matches. -/
  span : Span
  /-- The text of the trigger. -/
  trigger : String
  deriving DecidableEq, Repr

/-- The obligations of a document, and the silent places of its narrow triggers. -/
structure Raised where
  /-- The obligations, in text order. -/
  obligations : List Obligation := []
  /-- The places where a narrow trigger raised no obligation, in text order. -/
  silent : List Silent := []
  deriving DecidableEq, Repr

end Baroco.Oblig
