import Baroco.State.Step
import Baroco.Validity.Steps

/-!
# Two units that say one thing

A text says some things two times: its thesis is in the introduction and in
the conclusion, and a sentence can say an earlier sentence again. The second
place can say more than the first one, or less, or another thing. `driftsOf`
finds the pairs of units of a reading that are held to say one thing, and
tests with the forms of the reading if they do (the specification, section
11.7, `LOG-DRIFT`).

Two units of a reading are a pair in two cases:

* the reading marks one as a restatement of the other: its answer to a
  connective has the relation `restatement` from the first unit to the
  second one;
* another reader gives one proposition to the units at the two places. The
  pair is then the two units of the reading at the places of the first unit
  of the other reader that expresses the proposition, and of each later one.

The content of a unit is the forms of its propositions. The tier gives the
two directions to the verdict procedure (`Baroco.Logic.resultOf`): the first
unit entails the second one, and the second one entails the first one. A
pair of units with the same propositions has no test, and a unit with a
proposition that has no form has none.

A pair with modal forms goes to the procedure as the signature of the
reading poses it (`Baroco.Logic.Signature.pose`; the specification, section
11.9). The frame conditions of the modalities of its forms are the
assumptions of its two results (`Drift.frames`).
-/

namespace Baroco.Validity

open Baroco.Read
open Baroco.Logic (Form Runs Result)

/-- What the two directions say of a pair of units. -/
inductive Relation where
  /-- Each unit entails the other one. -/
  | same
  /-- The second unit entails the first one, and the first one does not entail it: the
  second unit says more. -/
  | stronger
  /-- The first unit entails the second one, and the second one does not entail it: the
  second unit says less. -/
  | weaker
  /-- No unit entails the other one. -/
  | unrelated
  /-- The checks do not know: a direction has no verdict, or the forms of a unit are
  inconsistent. -/
  | unknown
  deriving DecidableEq, Repr

/-- The name of a relation on the wire. -/
def Relation.name : Relation → String
  | .same => "same"
  | .stronger => "stronger"
  | .weaker => "weaker"
  | .unrelated => "unrelated"
  | .unknown => "unknown"

/-- The forms of a list as one form: the conjunction of the forms. -/
def conjOf : List Form → Form
  | [] => Form.tru
  | [only] => only
  | first :: rest => .and first (conjOf rest)

/-- A pair of units of a reading that are held to say one thing, with what tier T4 knows of
the two directions. -/
structure Drift where
  /-- The first unit: the unit that the second one says again. -/
  first : TextUnit
  /-- The second unit: the restatement. -/
  second : TextUnit
  /-- Does the reading mark the second unit as a restatement of the first one? -/
  marked : Bool
  /-- The other readers who give one proposition to the two places. -/
  readers : List String
  /-- The forms of the propositions of the first unit. -/
  firstForms : List Form
  /-- The forms of the propositions of the second unit. -/
  secondForms : List Form
  /-- The result for the step from the first unit to the second one. -/
  forward : Result
  /-- The result for the step from the second unit to the first one. -/
  backward : Result
  /-- For forms with a modal operator that the checks read: the assumptions of the two
  results. They are the name and the frame condition of each modality of the forms. -/
  frames : List (String × Logic.Frame) := []
  deriving DecidableEq, Repr

namespace Drift

/-- What the two directions say of the pair. -/
def relation (drift : Drift) : Relation :=
  match drift.forward.verdict, drift.backward.verdict with
  | .valid _, .valid _ => .same
  | .invalid _, .valid _ => .stronger
  | .valid _, .invalid _ => .weaker
  | .invalid _, .invalid _ => .unrelated
  | _, _ => .unknown

/-- The proof files that the pair waits for, each as the premises and the conclusion of the
file. `sig` is the signature of the reading: a file has the forms as the signature poses
them. -/
def awaited (sig : Logic.Signature) (drift : Drift) : List (List Form × Form) :=
  (sig.awaits drift.firstForms (conjOf drift.secondForms) drift.forward).toList ++
    (sig.awaits drift.secondForms (conjOf drift.firstForms) drift.backward).toList

end Drift

/-- The pairs of units that a reading marks: for each answer with the relation
`restatement`, each unit of its first side with the unit of its second side. A side that is
some words, and a unit that the reading does not have, give no pair. -/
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

/-- The pairs of units of `reading` to whose places the reading `other` gives one
proposition: for each proposition of `other`, the first unit that expresses it in the order
of the text with each later one, as the units of `reading` at these places. -/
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

/-- The pairs of units of a reading that are held to say one thing, each with what tier T4
knows of its two directions, with the runs of proof files that the server has. `others` has
the readings of the other readers. The pairs that the reading marks come first, and each
pair is in the list one time. -/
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
