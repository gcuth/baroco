import Baroco.State.Inferences

/-!
# The checks of the schemes

A step of the argument map can have a scheme, and then each premise fills a
slot of the scheme (`Baroco/Arg/Scheme.lean`). The checks (the specification,
section 11.2):

* `ARG-SHAPE`, a warning: the form of a step is not the form of its scheme.
  A premise has no slot, or a slot that the scheme does not have. A step with
  more than six premises has this finding too, with or without a scheme: such
  a step is more than one step.
* `ARG-SLOT-OPEN`, a warning: no premise fills a slot that the scheme needs.
  The argument needs a premise that the text does not state. This check
  reads the steps of the author: a position of an opponent is not the
  argument of the text.

A step with no scheme has no finding of its slots: the reader gave no scheme
to compare it with.

A finding is at the unit that draws the conclusion of the step, or at the
first unit of one of its premises, or about the document as a whole.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Read
open Baroco.Report

namespace Walk

/-- Is a step a position of an opponent: does a unit of another holder than the author
express its conclusion, and no unit of the author? -/
def isOpposed (walk : Walk) (step : Arg.Step) : Bool :=
  let stating := walk.stating step.concl
  stating.any (·.holder != .author) && !stating.any (·.holder == .author)

end Walk

/-- Some names in a message: `a and b`, or `a, b and c`. -/
private def joined (names : List String) : String :=
  match names.reverse with
  | [] => ""
  | [only] => only
  | last :: before => s!"{", ".intercalate before.reverse} and {last}"

/-- The faults of the form of a step, as parts of a sentence: a premise with no slot or with
a slot that the scheme does not have, and more premises than a step can have. -/
private def shapeFaults (step : Arg.Step) : List String :=
  (match step.scheme with
   | some scheme =>
     step.prems.eraseDups.filterMap fun prop =>
       match step.slots.lookup prop with
       | none => some s!"the premise {prop} has no slot of the scheme {scheme.name}"
       | some slot =>
         if scheme.allowed.contains slot then none
         else
           some <| s!"the premise {prop} has the slot {slot.name}, and the scheme " ++
             s!"{scheme.name} has no such slot"
   | none => []) ++
  (if step.prems.length > Arg.maxPremises then
    [s!"the step has {step.prems.length} premises, and a step has {Arg.maxPremises} at most"]
   else [])

/-- The findings of `ARG-SHAPE`: a step whose form is not the form of its scheme, or a step
with too many premises. -/
def shapeFindings (walk : Walk) : List Finding :=
  walk.frame.reading.map.steps.filterMap fun step =>
    match shapeFaults step with
    | [] => none
    | faults =>
      some <| walk.fault "ARG-SHAPE" .warn (walk.placeOf step)
        s!"The form of the step {step.id} is not correct: {"; ".intercalate faults}."
        [("step", .text step.id)] (walk.annotators (walk.markerOf step).toList)

/-- The findings of `ARG-SLOT-OPEN`: a step of the author with a scheme, where no premise
fills a slot that the scheme needs. -/
def slotFindings (walk : Walk) : List Finding :=
  walk.frame.reading.map.steps.filterMap fun step =>
    match step.scheme with
    | none => none
    | some scheme =>
      let filled := step.prems.filterMap fun prop => step.slots.lookup prop
      match scheme.required.filter (!filled.contains ·) with
      | [] => none
      | missing =>
        if walk.isOpposed step then none else
          let names := missing.map (·.name)
          some <| walk.fault "ARG-SLOT-OPEN" .warn (walk.placeOf step)
            (s!"The step {step.id} has the scheme {scheme.name}, and no premise fills the " ++
             s!"slot{if names.length == 1 then "" else "s"} {joined names}: the argument " ++
             "needs a premise that the text does not state.")
            [("step", .text step.id), ("slots", .texts names)]
            (walk.annotators (walk.markerOf step).toList)

/-- The findings of the checks of the schemes. -/
def schemeFindings (walk : Walk) : List Finding :=
  shapeFindings walk ++ slotFindings walk

end Baroco.State
