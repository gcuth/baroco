import Baroco.State.Step
import Baroco.Validity.Steps

/-!
# Restatements and drift

A text says some things twice: its thesis appears in the introduction and again in the
conclusion, and a sentence can restate an earlier one. The second place can say more than the
first, less, or something else. `driftsOf` finds the pairs of units in a reading that are held
to say the same thing, and uses the reading's forms to test whether they do (`LOG-DRIFT`).

Two units of a reading form a pair in two cases:

* the reading marks one as a restatement of the other: its answer to a connective has the
  relation `restatement` from the first unit to the second;
* another reader gives the units at both places one proposition. The pairs are then the
  reading's units at the place of the other reader's first unit that expresses the
  proposition, and at the place of each later one.

The content of a unit is the forms of its propositions. The tier passes both directions to the
verdict procedure (`Baroco.Logic.resultOf`): the first unit entails the second, and the second
entails the first. A pair of units with the same propositions is not tested, and neither is a
pair where a unit has a proposition without a form.

A pair with modal forms goes to the procedure as the reading's signature poses it
(`Baroco.Logic.Signature.pose`). The frame conditions of the modalities in its forms are the
assumptions of both results (`Drift.frames`).
-/

namespace Baroco.Validity

open Baroco.Read
open Baroco.Logic (Form Runs Result)

/-- What both directions together say about a pair of units. -/
inductive Relation where
  /-- Each unit entails the other. -/
  | same
  /-- The second unit entails the first, but not the other way round: the second unit says
  more. -/
  | stronger
  /-- The first unit entails the second, but not the other way round: the second unit says
  less. -/
  | weaker
  /-- Neither unit entails the other. -/
  | unrelated
  /-- The checks cannot tell: a direction has no verdict, or a unit's forms are
  inconsistent. -/
  | unknown
  deriving DecidableEq, Repr

/-- The wire name of a relation. -/
def Relation.name : Relation → String
  | .same => "same"
  | .stronger => "stronger"
  | .weaker => "weaker"
  | .unrelated => "unrelated"
  | .unknown => "unknown"

/-- Joins a list of forms into one conjunction; the empty list becomes `Form.tru`. -/
def conjOf : List Form → Form
  | [] => Form.tru
  | [only] => only
  | first :: rest => .and first (conjOf rest)

/-- A pair of units in a reading that are held to say the same thing, with what tier T4 knows
of both directions. -/
structure Drift where
  /-- The first unit: the one that the second restates. -/
  first : TextUnit
  /-- The second unit: the restatement. -/
  second : TextUnit
  /-- Whether the reading marks the second unit as a restatement of the first. -/
  marked : Bool
  /-- The other readers who give both places one proposition. -/
  readers : List String
  /-- The forms of the first unit's propositions. -/
  firstForms : List Form
  /-- The forms of the second unit's propositions. -/
  secondForms : List Form
  /-- The result for the step from the first unit to the second. -/
  forward : Result
  /-- The result for the step from the second unit to the first. -/
  backward : Result
  /-- For forms with a modal operator that the checks read: the assumptions of both results,
  namely the name and frame condition of every modality in the forms. -/
  frames : List (String × Logic.Frame) := []
  deriving DecidableEq, Repr

namespace Drift

/-- What both directions together say about the pair. -/
def relation (drift : Drift) : Relation :=
  match drift.forward.verdict, drift.backward.verdict with
  | .valid _, .valid _ => .same
  | .invalid _, .valid _ => .stronger
  | .valid _, .invalid _ => .weaker
  | .invalid _, .invalid _ => .unrelated
  | _, _ => .unknown

/-- The proof files that the pair waits for, each given as its premises and conclusion. `sig`
is the reading's signature; a file holds the forms as the signature poses them. -/
def awaited (sig : Logic.Signature) (drift : Drift) : List (List Form × Form) :=
  (sig.awaits drift.firstForms (conjOf drift.secondForms) drift.forward).toList ++
    (sig.awaits drift.secondForms (conjOf drift.firstForms) drift.backward).toList

end Drift

/-- The pairs of units that a reading marks: for every answer with the relation
`restatement`, each unit on its first side paired with the unit on its second side. A side
given as words, or a unit that the reading lacks, yields no pair. -/
def markedPairs (reading : Reading) : List (TextUnit × TextUnit) :=
  let unitOf (id : String) : Option TextUnit := reading.units.find? (·.id == id)
  reading.answers.flatMap fun (_, answer) =>
    match answer.body with
    | some (.relation .restatement sources (.unit target)) =>
      (unitOf target).toList.flatMap fun second =>
        sources.filterMap fun
          | .unit source => (unitOf source).map fun first => (first, second)
          | .words _ => none
    | _ => []

/-- The pairs of units in `reading` whose places the reading `other` gives one proposition:
for every proposition of `other`, the first unit that expresses it (in text order) paired
with each later one, taken as the units of `reading` at those places. -/
def sharedPairs (doc : Doc) (reading other : Reading) : List (TextUnit × TextUnit) :=
  let frame : State.Frame := { reading := other, obligations := [], order := doc.blocks.map (·.id) }
  let unitAt (place : Source.Place) : Option TextUnit := reading.units.find? (·.place == place)
  (frame.units.flatMap (·.props)).eraseDups.flatMap fun prop =>
    match frame.units.filter (·.props.contains prop) with
    | first :: later =>
      later.filterMap fun unit => do
        let one ← unitAt first.place
        let two ← unitAt unit.place
        pure (one, two)
    | [] => []

/-- The pairs of units in a reading that are held to say the same thing, each with what tier
T4 knows of both directions, given the runs of proof files that the server holds. `others`
holds the other readers' readings. Pairs that the reading marks come first, and no pair
appears twice. -/
def driftsOf (runs : Runs) (limits : Logic.Search.Limits) (doc : Doc) (reading : Reading)
    (others : List Reading) : List Drift :=
  let own := markedPairs reading
  let shared := others.map fun other => (other.reader.id, sharedPairs doc reading other)
  let ids (pair : TextUnit × TextUnit) : String × String := (pair.1.id, pair.2.id)
  let pairs := (own ++ shared.flatMap (·.2)).foldl
    (fun found pair => if found.any (ids · == ids pair) then found else found ++ [pair]) []
  pairs.filterMap fun (first, second) =>
    let sameProps := first.props.all second.props.contains && second.props.all first.props.contains
    match first.props.eraseDups.mapM (formOf? reading),
          second.props.eraseDups.mapM (formOf? reading) with
    | some firstForms, some secondForms =>
      if first.id == second.id || sameProps || firstForms.isEmpty || secondForms.isEmpty then none
      else some {
        first, second, firstForms, secondForms
        marked := own.any (ids · == (first.id, second.id))
        readers := (shared.filter fun (_, found) =>
          found.any (ids · == (first.id, second.id))).map (·.1)
        forward := reading.forms.sig.resultOf runs firstForms (conjOf secondForms) limits
        backward := reading.forms.sig.resultOf runs secondForms (conjOf firstForms) limits
        frames := framesOf reading.forms.sig firstForms (conjOf secondForms) }
    | _, _ => none

end Baroco.Validity
