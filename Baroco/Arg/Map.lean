import Baroco.Oblig.Kind
import Baroco.Read.Answer
import Baroco.Read.Ctx

/-!
# The argument map of a reading

The argument map is layer L5 of a reading (the specification, sections 7.4
and 11.1). It says what the text argues, in the words of the reader:

* a proposition is something that the text says or needs. It has a gloss and
  a kind. A unit of the reading can express propositions;
* a step offers premises as reasons to accept a conclusion. The premises and
  the conclusion are propositions. A step has a mode, as an inference has. Its
  marker is the connective that signals it in the text: the obligation of the
  kind `CONN` that the reader answers with an inference. A step that the text
  does not signal has no marker. A step is in a context, as a unit is;
* an attack says that one step attacks another one, in one of the three ways
  of ASPIC+: it rebuts the conclusion, it undercuts the inference, or it
  undermines a premise. An attack that undermines names the premise;
* the thesis is one proposition.

The specification gives an attack no id. An attack has one here, so that a
reader can send and remove each item of a map by its id.

This module has the data. The checks of the form of a map are with the
checks of the form of a reading (`Baroco/Read/Wf.lean`).
-/

namespace Baroco.Arg

open Baroco.Oblig
open Baroco.Read

/-- The kind of a proposition. -/
inductive PropKind where
  /-- Something that can be true or false, and that the text argues for or from. -/
  | claim
  /-- What a term means. -/
  | definition
  /-- Something that somebody saw or measured. -/
  | observation
  /-- Something is good, bad, right or wrong. -/
  | value
  /-- A proposition of no other kind. -/
  | other
  deriving DecidableEq, Repr

namespace PropKind

/-- Each kind, in the order of the specification. -/
def all : List PropKind := [.claim, .definition, .observation, .value, .other]

/-- The name of a kind on the wire. -/
def name : PropKind → String
  | .claim => "claim"
  | .definition => "definition"
  | .observation => "observation"
  | .value => "value"
  | .other => "other"

/-- The kind with the name `name`. -/
def parse (name : String) : Option PropKind := all.find? (·.name == name)

end PropKind

/-- A proposition of a map. -/
structure Proposition where
  /-- The id of the proposition, such as `P1`. -/
  id : String
  /-- What the proposition says, in the words of the reader. -/
  gloss : String
  /-- The kind of the proposition. -/
  kind : PropKind := .claim
  deriving DecidableEq, Repr

/-- A step of a map: the text offers the premises as reasons to accept the conclusion. -/
structure Step where
  /-- The id of the step, such as `s1`. -/
  id : String
  /-- The premises, each by the id of its proposition. -/
  prems : List String
  /-- The conclusion, by the id of its proposition. -/
  concl : String
  /-- Does the text present the conclusion as necessary, or as supported? -/
  mode : Mode
  /-- The obligation of the kind `CONN` whose connective signals the step, if the text
  signals the step. -/
  marker : Option Key
  /-- The context of the step. -/
  ctx : Ctx
  deriving DecidableEq, Repr

/-- The way in which a step attacks another step (ASPIC+). -/
inductive How where
  /-- The conclusion of the attacker denies the conclusion of the target. -/
  | rebut
  /-- The conclusion of the attacker denies that the premises of the target support its
  conclusion. -/
  | undercut
  /-- The conclusion of the attacker denies a premise of the target. -/
  | undermine
  deriving DecidableEq, Repr

namespace How

/-- Each way. -/
def all : List How := [.rebut, .undercut, .undermine]

/-- The name of a way on the wire. -/
def name : How → String
  | .rebut => "rebut"
  | .undercut => "undercut"
  | .undermine => "undermine"

/-- The way with the name `name`. -/
def parse (name : String) : Option How := all.find? (·.name == name)

end How

/-- An attack of a map: one step attacks another step. -/
structure Attack where
  /-- The id of the attack, such as `a1`. -/
  id : String
  /-- The step that attacks, by its id. -/
  src : String
  /-- The step that the attack is on, by its id. -/
  tgt : String
  /-- The way of the attack. -/
  how : How
  /-- For an attack that undermines: the premise that it denies, by the id of the
  proposition. -/
  on : Option String := none
  deriving DecidableEq, Repr

/-- The argument map of a reading. -/
structure ArgMap where
  /-- The propositions. -/
  props : List Proposition := []
  /-- The steps. -/
  steps : List Step := []
  /-- The attacks. -/
  attacks : List Attack := []
  /-- The thesis, by the id of its proposition, if the reader names one. -/
  thesis : Option String := none
  deriving DecidableEq, Repr

namespace ArgMap

/-- Has the map no item and no thesis? A reading with such a map has no layer L5. -/
def isEmpty (map : ArgMap) : Bool :=
  map.props.isEmpty && map.steps.isEmpty && map.attacks.isEmpty && map.thesis.isNone

/-- The ids of the propositions, of the steps and of the attacks of a map. -/
def ids (map : ArgMap) : List String :=
  map.props.map (·.id) ++ map.steps.map (·.id) ++ map.attacks.map (·.id)

/-- The proposition with the id `id`, if the map has one. -/
def prop? (map : ArgMap) (id : String) : Option Proposition := map.props.find? (·.id == id)

/-- The step with the id `id`, if the map has one. -/
def step? (map : ArgMap) (id : String) : Option Step := map.steps.find? (·.id == id)

/-- The steps that have the obligation with the key `key` as their marker. -/
def markedBy (map : ArgMap) (key : Key) : List Step :=
  map.steps.filter (·.marker == some key)

end ArgMap

end Baroco.Arg
