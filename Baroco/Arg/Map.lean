import Baroco.Arg.Scheme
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
  does not signal has no marker. A step is in a context, as a unit is. A step
  can have a scheme, and then each premise fills a slot of the scheme
  (`Baroco/Arg/Scheme.lean`). The reader can raise critical questions of
  the scheme: the questions that the text leaves open;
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
  /-- The scheme of the step, if the reader gave one. -/
  scheme : Option Scheme := none
  /-- The slot of the scheme that each premise fills: the id of the premise, and the slot. -/
  slots : List (String × Slot) := []
  /-- The critical questions of the scheme that the reader raises: the text leaves them
  open, and the answer matters to the conclusion. Each is the number of a question in the
  list of the scheme, and the first question has the number 1. -/
  raised : List Nat := []
  deriving DecidableEq, Repr

/-- The critical question with the number `number` of the scheme of a step, with the way of
the attack that it brings. The first question has the number 1. A step with no scheme has no
question. -/
def Step.question? (step : Step) (number : Nat) : Option (String × How) :=
  if number == 0 then none else step.scheme.bind fun scheme => scheme.questions[number - 1]?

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

/-- A proposition as text: its id and its gloss, as in `P1 "Each event has some cause."`. A
proposition that the map does not have has its id only. -/
def propText (map : ArgMap) (id : String) : String :=
  id ++ (((map.prop? id).map fun found => s!" \"{found.gloss}\"").getD "")

/-- The step with the id `id`, if the map has one. -/
def step? (map : ArgMap) (id : String) : Option Step := map.steps.find? (·.id == id)

/-- The steps that have the obligation with the key `key` as their marker. -/
def markedBy (map : ArgMap) (key : Key) : List Step :=
  map.steps.filter (·.marker == some key)

/-- The steps that argue for a proposition: the steps with a premise that conclude it. A
step with no premise is a position of a holder, and no argument. -/
def arguing (map : ArgMap) (prop : String) : List Step :=
  map.steps.filter fun step => step.concl == prop && !step.prems.isEmpty

/-- The propositions under the propositions `todo`, with those of `seen`: each of them, and
the premises of each step that argues for one of them. Each round takes one proposition, and
a step gives its premises one time, so the search ends before `fuel` does if `fuel` is not
smaller than the number of the propositions of `todo` and of the premises of the steps. -/
private def below (map : ArgMap) : Nat → List String → List String → List String
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, prop :: rest, seen =>
    if seen.contains prop then below map fuel rest seen
    else below map fuel ((map.arguing prop).flatMap (·.prems) ++ rest) (prop :: seen)

/-- The leaves under a step: the propositions that the step rests on and that no step argues
for. A leaf is a premise of the step, or a premise of a step that argues for a proposition
that the step rests on. -/
def leaves (map : ArgMap) (step : Step) : List String :=
  let fuel := step.prems.length + (map.steps.map (·.prems.length)).sum
  (below map fuel step.prems []).reverse.filter fun prop => (map.arguing prop).isEmpty

end ArgMap

end Baroco.Arg
