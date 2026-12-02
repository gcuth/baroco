/-!
# The kinds of obligation

An obligation is a question that the server puts to the reader of a text, at
a place in the text: a pronoun asks what it refers to, and a connective asks
which relation it signals. The specification, section 8.2, gives the kinds.
This build has the kinds of milestone M3.

This module holds the closed lists that the obligations, the triggers of the
lexicon and the answers of a reading share: the kinds, and the relations that
a connective can signal.
-/

namespace Baroco.Oblig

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

end Kind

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

end Baroco.Oblig
