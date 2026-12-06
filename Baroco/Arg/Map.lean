import Baroco.Arg.Scheme
import Baroco.Oblig.Kind
import Baroco.Read.Answer
import Baroco.Read.Ctx

/-!
# Argument map

The argument map is layer L5 of a reading. It records what the text argues, in the reader's
words:

* A proposition is something the text says or needs. It has a gloss and a kind. A unit of the
  reading can express propositions.
* A step offers premises as reasons to accept a conclusion; both are propositions. Like an
  inference, a step has a mode. Its marker is the connective that signals it in the text: the
  `CONN` obligation that the reader answers with an inference. A step the text does not signal
  has no marker. Like a unit, a step sits in a context. A step can name a scheme
  (`Baroco/Arg/Scheme.lean`), and then each premise fills a slot of the scheme. The reader can
  raise those critical questions of the scheme that the text leaves open.
* An attack says that one step attacks another, in one of the three ASPIC+ ways: it rebuts
  the conclusion, undercuts the inference, or undermines a premise. An attack that undermines
  names the premise.
* The thesis is one proposition.

Every item, attacks included, has an id, so that a reader can send and remove each item of a
map by its id.

This module holds only the data. The well-formedness checks of a map live with those of a
reading (`Baroco/Read/Wf.lean`).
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
  /-- That something is good, bad, right or wrong. -/
  | value
  /-- Any other proposition. -/
  | other
  deriving DecidableEq, Repr

namespace PropKind

/-- All kinds. -/
def all : List PropKind := [.claim, .definition, .observation, .value, .other]

/-- Wire name of a kind. -/
def name : PropKind → String
  | .claim => "claim"
  | .definition => "definition"
  | .observation => "observation"
  | .value => "value"
  | .other => "other"

/-- Parses a kind from its wire name. -/
def parse (name : String) : Option PropKind := all.find? (·.name == name)

end PropKind

/-- A proposition of an argument map. -/
structure Proposition where
  /-- Id of the proposition, such as `P1`. -/
  id : String
  /-- What the proposition says, in the reader's words. -/
  gloss : String
  /-- The kind of the proposition. -/
  kind : PropKind := .claim
  deriving DecidableEq, Repr

/-- A step of a map: the text offers the premises as reasons to accept the conclusion. -/
structure Step where
  /-- Id of the step, such as `s1`. -/
  id : String
  /-- Premises, by proposition id. -/
  prems : List String
  /-- Conclusion, by proposition id. -/
  concl : String
  /-- Whether the text presents the conclusion as necessary or as merely supported. -/
  mode : Mode
  /-- The `CONN` obligation whose connective signals the step, if the text signals it. -/
  marker : Option Key
  /-- Context of the step. -/
  ctx : Ctx
  /-- Scheme of the step, if the reader gave one. -/
  scheme : Option Scheme := none
  /-- The scheme slot that each premise fills, as pairs of premise id and slot. -/
  slots : List (String × Slot) := []
  /-- Critical questions of the scheme that the reader raises: the text leaves them open, and
  their answer matters to the conclusion. Each is a 1-based index into the scheme's list of
  questions. -/
  raised : List Nat := []
  deriving DecidableEq, Repr

/-- The critical question with the given 1-based number in the step's scheme, with the way it
attacks. Returns `none` for 0, for a number past the end of the list, and for a step with no
scheme. -/
def Step.question? (step : Step) (number : Nat) : Option (String × How) :=
  if number == 0 then none else step.scheme.bind fun scheme => scheme.questions[number - 1]?

/-- An attack in a map: one step attacks another. -/
structure Attack where
  /-- Id of the attack, such as `a1`. -/
  id : String
  /-- Id of the attacking step. -/
  src : String
  /-- Id of the attacked step. -/
  tgt : String
  /-- How the step attacks. -/
  how : How
  /-- For an attack that undermines: the proposition id of the premise it denies. -/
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
  /-- Proposition id of the thesis, if the reader names one. -/
  thesis : Option String := none
  deriving DecidableEq, Repr

namespace ArgMap

/-- Whether the map has no items and no thesis. A reading with such a map has no layer L5. -/
def isEmpty (map : ArgMap) : Bool :=
  map.props.isEmpty && map.steps.isEmpty && map.attacks.isEmpty && map.thesis.isNone

/-- Ids of all propositions, steps and attacks of a map. -/
def ids (map : ArgMap) : List String :=
  map.props.map (·.id) ++ map.steps.map (·.id) ++ map.attacks.map (·.id)

/-- The proposition with the given id, if the map has one. -/
def prop? (map : ArgMap) (id : String) : Option Proposition := map.props.find? (·.id == id)

/-- Renders a proposition as its id and gloss, as in `P1 "Each event has some cause."`. An id
that the map does not contain renders as the bare id. -/
def propText (map : ArgMap) (id : String) : String :=
  id ++ (((map.prop? id).map fun found => s!" \"{found.gloss}\"").getD "")

/-- The step with the given id, if the map has one. -/
def step? (map : ArgMap) (id : String) : Option Step := map.steps.find? (·.id == id)

/-- Steps whose marker is the obligation with the given key. -/
def markedBy (map : ArgMap) (key : Key) : List Step :=
  map.steps.filter (·.marker == some key)

/-- Steps that argue for a proposition: those with at least one premise that conclude it. A
step with no premises records a holder's position, not an argument. -/
def arguing (map : ArgMap) (prop : String) : List Step :=
  map.steps.filter fun step => step.concl == prop && !step.prems.isEmpty

/-- Adds to `seen` every proposition reachable from `todo`: each proposition in `todo` and,
recursively, the premises of every step that argues for one of them. Each round pops one
proposition, and the premises of a step are pushed at most once, so the search finishes
before the fuel runs out when `fuel` is at least the length of `todo` plus the number of
premises over all steps. -/
private def below (map : ArgMap) : Nat → List String → List String → List String
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, prop :: rest, seen =>
    if seen.contains prop then below map fuel rest seen
    else below map fuel ((map.arguing prop).flatMap (·.prems) ++ rest) (prop :: seen)

/-- Leaves under a step: the propositions it rests on that no step argues for. A leaf is a
premise of the step, or a premise of a step that argues for a proposition the step rests on. -/
def leaves (map : ArgMap) (step : Step) : List String :=
  let fuel := step.prems.length + (map.steps.map (·.prems.length)).sum
  (below map fuel step.prems []).reverse.filter fun prop => (map.arguing prop).isEmpty

end ArgMap

end Baroco.Arg
