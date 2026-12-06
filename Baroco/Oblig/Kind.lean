import Baroco.Source.Block

/-!
# Obligation kinds

An obligation is a question that the server puts to the reader of a text, at
a place in the text: a pronoun asks what it refers to, and a connective asks
which relation it signals. `Kind` lists the kinds. Among them, `RANGE` exists
because the rule `STY-S08` needs a reader's answer about the scale of a range,
and a reader answers only through obligations.

This module holds the closed lists that obligations, lexicon triggers and
reading answers share: the kinds, the relations a connective can signal, and
the reasons a reader can give for saying that a question does not apply. It
also holds the obligation record.

A reading discharges an obligation either with an answer of the form its kind
requires, or with a reason from the kind's closed list. The lists are short.
A form used in another sense, such as `such` as a word of degree, raises no
real question (`other-sense`). A form inside quoted words is a question for
the author of those words (`quoted`). Every sentence has a unit, so `UNIT`
takes no reason. A connective used in another sense has the relation `none`,
which is an answer, so `CONN` takes only `quoted`.

Some kinds give `other-sense` a specific meaning:

* `SCOPE`: fewer than two of the sentence's scope-bearing words bear scope
  there;
* `NEGC`: the words after the negation do not correct a denial, as in
  `not only ... but also`;
* `TERM`: the word is not the technical term there;
* `RANGE`: the words give no range, as in `from here it is easy to see`;
* `DEF`: the phrase names no one thing, as in `on the other hand`;
* `CMP`: the word makes no comparison, as in `more or less`;
* `EX`: the form introduces no example, as in `consider the offer`;
* `QUOTE`: the marks quote no speaker's words, as for a word that the text
  mentions;
* `CITE`: the mark is not a citation of a source.
-/

namespace Baroco.Oblig

open Baroco.Source

/-- A kind of obligation. -/
inductive Kind where
  /-- Asks what is said here, with what force and by whom. Every sentence raises it. -/
  | unit
  /-- Asks what the words refer to. -/
  | ref
  /-- Asks which relation a connective signals, and between which units. -/
  | conn
  /-- Asks whose view this is, how far it extends, and whether the author endorses it. -/
  | attr
  /-- Asks what in the text supports the marked claim. -/
  | stance
  /-- Asks whether a question is real, and where it is answered. Every sentence that ends in a
  question mark raises it. -/
  | quest
  /-- Asks what is promised, and where it is delivered. -/
  | prom
  /-- Asks what the words point at. -/
  | back
  /-- Asks which item takes scope over which. A sentence with two or more scope-bearing words
  raises it. -/
  | scope
  /-- Asks which kind of modality is meant. -/
  | modal
  /-- Asks how many, and over which domain. -/
  | quant
  /-- Asks whether the denied claim was put forward, and where. A negation followed by a
  correction raises it: `not ..., but ...`. -/
  | negc
  /-- Asks which sense is meant. The first use of a word with the register `technical` raises
  it, and so does every use of such a word that has senses in the lexicon. -/
  | term
  /-- Asks what makes a phrase definite. A singular noun phrase with the determiner `the`
  raises it if no earlier word of the document mentions its noun. Only paragraphs with a
  syntax annotation have these obligations. -/
  | definite
  /-- Asks what something is compared with. A comparative with no end form after it raises
  it: `the new tool is faster`, with no `than`. -/
  | cmp
  /-- Asks which general claim an example illustrates. -/
  | ex
  /-- Asks who is quoted. Every quotation raises it. -/
  | quote
  /-- Asks which claim a citation supports. Every sentence with a citation raises it. -/
  | cite
  /-- Asks which scale joins the two ends of a range. The start form of a range followed by
  its end form raises it: `from ... to ...`. -/
  | range
  deriving DecidableEq, Repr

namespace Kind

/-- All kinds, in the order that `rank` follows. -/
def all : List Kind :=
  [.unit, .ref, .conn, .attr, .stance, .quest, .prom, .back, .scope, .modal, .quant, .negc,
   .term, .definite, .cmp, .ex, .quote, .cite, .range]

/-- Name of a kind, as it appears in an obligation id. -/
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

/-- Parses a kind from its name. -/
def parse (name : String) : Option Kind := all.find? (·.name == name)

/-- Position of a kind in `all`. -/
def rank (kind : Kind) : Nat := (all.takeWhile (· != kind)).length

/-- Whether the lexicon has forms for the kind. Sentences raise `UNIT` and `QUEST`, so these
have no forms. A word with the register `technical` raises `TERM`, and registers are not forms
of a kind. A noun phrase of a syntax annotation raises `DEF`, a quotation raises `QUOTE`, and
a citation raises `CITE`. -/
def hasTriggers : Kind → Bool
  | .unit | .quest | .term | .definite | .quote | .cite => false
  | _ => true

/-- Whether a form of the kind raises an obligation at every place where it matches the words.
`SCOPE` forms do not: they are scope-bearing, and a sentence with two or more scope-bearing
items raises one obligation. `NEGC` and `RANGE` forms do not: a negation followed by a
correction form raises one obligation, and so does the start form of a range followed by its
end form. `CMP` forms do not: a comparative raises an obligation only if no end form follows
it. -/
def raisesAtTrigger : Kind → Bool
  | .unit | .quest | .scope | .negc | .term | .definite | .cmp | .quote | .cite | .range => false
  | _ => true

/-- Kinds whose forms are scope-bearing: `SCOPE` forms, modal words and quantifiers. -/
def scopeBearing : List Kind := [.scope, .modal, .quant]

/-- Name of the answer form that discharges an obligation of the kind. -/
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

/-- A reason a reader gives for saying that an obligation's question does not apply. -/
inductive NaReason where
  /-- The form has another sense here, which raises no such question. -/
  | otherSense
  /-- The form is inside quoted words, so the question is for the author of those words. -/
  | quoted
  deriving DecidableEq, Repr

namespace NaReason

/-- All reasons. -/
def all : List NaReason := [.otherSense, .quoted]

/-- Name of a reason on the wire. -/
def name : NaReason → String
  | .otherSense => "other-sense"
  | .quoted => "quoted"

/-- Parses a reason from its name. -/
def parse (name : String) : Option NaReason := all.find? (·.name == name)

end NaReason

/-- The closed list of reasons that a kind accepts. -/
def Kind.naReasons : Kind → List NaReason
  | .unit => []
  | .conn | .quest => [.quoted]
  | .ref | .attr | .stance | .prom | .back | .scope | .modal | .quant | .negc | .term
  | .definite | .cmp | .ex | .quote | .cite | .range =>
    [.otherSense, .quoted]

/-- Relation that a connective signals between two units of a text. -/
inductive Link where
  /-- The text offers the first unit as a reason to accept the second. -/
  | inference
  /-- The text says why the second unit is so, and takes it as given. -/
  | explanation
  /-- The first unit is a condition of the second. -/
  | condition
  /-- The text grants the first unit and holds to the second. -/
  | concession
  /-- The two units contrast. -/
  | contrast
  /-- The two units are ordered in time. -/
  | temporal
  /-- The first unit is the purpose of the second. -/
  | purpose
  /-- The second unit says more about the first. -/
  | elaboration
  /-- The second unit is an instance of the first. -/
  | instance
  /-- The second unit restates the first. -/
  | restatement
  /-- The two units are alternatives. -/
  | alternative
  /-- The second unit adds to the first. -/
  | addition
  /-- The word signals no relation between units here. -/
  | unrelated
  deriving DecidableEq, Repr

namespace Link

/-- All relations. -/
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

/-- Parses a relation from its name. -/
def parse (name : String) : Option Link := all.find? (·.name == name)

end Link

/-- What raised an obligation. -/
inductive Origin where
  /-- A sentence of the paragraph. -/
  | sentence
  /-- A clause in the paragraph's syntax annotation. -/
  | clause
  /-- The subject of a clause in the paragraph's syntax annotation. -/
  | subject
  /-- A word that the paragraph's syntax annotation marks with the comparative degree. -/
  | comparative
  /-- A noun phrase in the paragraph's syntax annotation. -/
  | phrase
  /-- A quotation: the words between two quotation marks, or a block quotation. -/
  | quotation
  /-- A citation of a source, or all citations of one sentence. -/
  | citation
  /-- A lexicon trigger, with its text. -/
  | trigger (text : String)
  /-- A word with the register `technical`, with the key of the term (the lexicon word that
  has the register). `senses` holds the sense ids that the lexicon assigns to the term, if the
  text uses it in more than one sense. -/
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

/-- Text of the trigger, if a trigger raised the obligation. -/
def triggerText : Origin → Option String
  | .trigger text => some text
  | _ => none

/-- Key of the term, if a technical term raised the obligation. -/
def termKey : Origin → Option String
  | .term key _ => some key
  | _ => none

/-- Sense ids of the term, if a technical term with senses raised the obligation. -/
def senses : Origin → List String
  | .term _ found => found
  | _ => []

end Origin

/-- Key of an obligation: its paragraph, kind and first word. A paragraph has at most one
obligation of a kind at a word. -/
structure Key where
  /-- The paragraph. -/
  para : ParaId
  /-- The kind. -/
  kind : Kind
  /-- Number of the first word. -/
  word : Nat
  deriving DecidableEq, Repr

namespace Key

/-- Text of a key: `O`, the paragraph, the kind and the first word, as in `O:p01:CONN:6`. -/
def toString (key : Key) : String := s!"O:{key.para}:{key.kind.name}:{key.word}"

/-- Splits characters at the colons. -/
private def parts (text : List Char) : List (List Char) :=
  text.foldr (init := [[]]) fun char found =>
    match found with
    | part :: rest => if char == ':' then [] :: part :: rest else (char :: part) :: rest
    | [] => [[char]]

/-- Parses a key from its text. Returns `none` unless `text` is exactly the text of a key. -/
def parse (text : String) : Option Key :=
  match parts text.toList with
  | [['O'], para, kind, word] =>
    match ParaId.parse (String.ofList para), Kind.parse (String.ofList kind) with
    | some para, some kind =>
      let key : Key := { para, kind, word := numberOf word }
      if key.toString == text then some key else none
    | _, _ => none
  | _ => none

/-- Whether key `first` comes before key `second`: by paragraph, then word, then kind. This is
the order of a document's obligations when its paragraphs are in id order. -/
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
  /-- For `SCOPE`: the words of every scope-bearing item, in text order. An answer names an
  item by its first word. -/
  items : List Span := []
  deriving DecidableEq, Repr

namespace Obligation

/-- The key of an obligation. -/
def key (obligation : Obligation) : Key :=
  { para := obligation.para, kind := obligation.kind, word := obligation.span.start }

/-- Id of an obligation: the text of its key, as in `O:p01:CONN:6`. The id does not change
when another paragraph changes. -/
def id (obligation : Obligation) : String := obligation.key.toString

/-- Name of the answer form that discharges the obligation. -/
def answerType (obligation : Obligation) : String := obligation.kind.answerType

end Obligation

/-- A place where a narrow trigger matches the words but raises no obligation. -/
structure Silent where
  /-- Kind of obligation of the trigger. -/
  kind : Kind
  /-- The paragraph. -/
  para : ParaId
  /-- Words that the trigger matches. -/
  span : Span
  /-- Text of the trigger. -/
  trigger : String
  deriving DecidableEq, Repr

/-- A document's obligations, and the silent places of its narrow triggers. -/
structure Raised where
  /-- The obligations, in text order. -/
  obligations : List Obligation := []
  /-- Places where a narrow trigger raised no obligation, in text order. -/
  silent : List Silent := []
  deriving DecidableEq, Repr

end Baroco.Oblig
