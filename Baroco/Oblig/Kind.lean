import Baroco.Source.Block

/-!
# The kinds of obligation

An obligation is a question that the server puts to the reader of a text, at
a place in the text: a pronoun asks what it refers to, and a connective asks
which relation it signals. The specification, section 8.2, gives the kinds.
This build has the kinds of milestone M3.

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
is an answer, so the kind `CONN` has only the reason `quoted`.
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
  deriving DecidableEq, Repr

namespace Kind

/-- Each kind of this build, in the order of the specification. -/
def all : List Kind := [.unit, .ref, .conn, .attr, .stance, .quest, .prom, .back]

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

/-- The kind with the name `name`. -/
def parse (name : String) : Option Kind := all.find? (·.name == name)

/-- Do forms of the lexicon raise the kind? A sentence raises the kinds `UNIT` and `QUEST`,
so these two have no trigger forms. -/
def hasTriggers : Kind → Bool
  | .unit | .quest => false
  | _ => true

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
  | .ref | .attr | .stance | .prom | .back => [.otherSense, .quoted]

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
  /-- A trigger of the lexicon, with its text. -/
  | trigger (text : String)
  deriving DecidableEq, Repr

namespace Origin

/-- The name of an origin on the wire. -/
def name : Origin → String
  | .sentence => "sentence"
  | .clause => "clause"
  | .trigger _ => "trigger"

/-- The text of the trigger, if a trigger raised the obligation. -/
def triggerText : Origin → Option String
  | .trigger text => some text
  | _ => none

end Origin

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
  deriving DecidableEq, Repr

namespace Obligation

/-- The id of an obligation: `O`, the paragraph, the kind and the first word, as in
`O:p01:CONN:6`. The id does not change when another paragraph changes. -/
def id (obligation : Obligation) : String :=
  s!"O:{obligation.para}:{obligation.kind.name}:{obligation.span.start}"

/-- The name of the form of answer that discharges the obligation. -/
def answerType (obligation : Obligation) : String := obligation.kind.answerType

end Obligation

end Baroco.Oblig
