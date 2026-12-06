import Baroco.State.Inferences

/-!
# Scheme checks

A step of the argument map can name a scheme, and then each premise fills a slot of the
scheme (`Baroco/Arg/Scheme.lean`). The checks:

* `ARG-SHAPE`, a warning: the step does not fit its scheme. A premise has no slot, or a slot
  that the scheme does not have. A step with more than six premises gets this finding too,
  with or without a scheme, because such a step is really several steps.
* `ARG-SLOT-OPEN`, a warning: no premise fills a slot that the scheme requires, so the
  argument needs a premise that the text does not state. This check skips an opponent's
  position, which is not the text's own argument.

A step with no scheme gets no slot findings: the reader gave no scheme to compare it with.

A finding is placed at the unit that draws the step's conclusion, or at the first unit of one
of its premises, or else it is about the document as a whole.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Read
open Baroco.Report

namespace Walk

/-- Whether a step is an opponent's position: some unit whose holder is not the author
expresses its conclusion, and no unit of the author does. -/
def isOpposed (walk : Walk) (step : Arg.Step) : Bool :=
  let stating := walk.stating step.concl
  stating.any (·.holder != .author) && !stating.any (·.holder == .author)

end Walk

/-- Faults in the shape of a step, as parts of a sentence: a premise with no slot or with a
slot that the scheme does not have, and more premises than a step may have. -/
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

/-- Findings of `ARG-SHAPE`: a step that does not fit its scheme, or a step with too many
premises. -/
def shapeFindings (walk : Walk) : List Finding :=
  walk.frame.reading.map.steps.filterMap fun step =>
    match shapeFaults step with
    | [] => none
    | faults =>
      some <| walk.fault "ARG-SHAPE" .warn (walk.placeOf step)
        s!"The form of the step {step.id} is not correct: {"; ".intercalate faults}."
        [("step", .text step.id)] (walk.annotators (walk.markerOf step).toList)

/-- Findings of `ARG-SLOT-OPEN`: a step with a scheme, other than an opponent's position,
where no premise fills a slot that the scheme requires. -/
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

/-- Findings of all scheme checks. -/
def schemeFindings (walk : Walk) : List Finding :=
  shapeFindings walk ++ slotFindings walk

end Baroco.State
