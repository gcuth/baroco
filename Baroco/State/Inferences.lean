import Baroco.State.Render
import Baroco.State.Walk

/-!
# Inference checks

A step of the argument map offers premises as reasons for a conclusion. A connective in the
text can signal it, and the step then takes the connective's obligation as its marker. The
checks:

* `READ-INFER-UNMARKED`, a note: a step with at least one premise and no marker. The text does
  not signal the inference.
* `READ-MARK-NOINFER`, a warning: the reader takes a connective to signal an inference but
  finds no premise for it in the text.
* `READ-PREM-LATE`, a note: the text first states a premise of a step only after the sentence
  that draws the step's conclusion.

A step draws its conclusion at one unit. For a step with a marker, this is the conclusion unit
of the answer to the marker. For a step without one, it is the last unit that expresses the
conclusion, so that a thesis stated at the start of a text and restated in its last sentence
has its premises in time.

A premise in the same sentence as the conclusion is in time: `C, because P` is a single move.
A premise that no unit expresses is not in the text, so it cannot be late.

A step with no premises is a position, not an inference, so it needs no marker.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report

namespace Walk

/-- Units that express a proposition, in text order. -/
def stating (walk : Walk) (prop : String) : List TextUnit :=
  (walk.steps.map (·.1)).filter (·.props.contains prop)

/-- Obligation of a step's marker, if the step has one. -/
def markerOf (walk : Walk) (step : Arg.Step) : Option Obligation :=
  step.marker.bind fun key => walk.frame.obligations.find? (·.key == key)

/-- Unit at which a step draws its conclusion: the conclusion unit of the answer to its
marker or, for a step with no marker, the last unit that expresses its conclusion. -/
def drawnAt (walk : Walk) (step : Arg.Step) : Option TextUnit :=
  let signalled := (walk.markerOf step).bind fun obligation =>
    match walk.frame.answer obligation with
    | some (.inference _ conclusion _) => walk.frame.reading.units.find? (·.id == conclusion)
    | _ => none
  signalled.orElse fun _ => (walk.stating step.concl).getLast?

/-- Place of a step: the unit that draws its conclusion or, if none does, the first unit that
expresses one of its premises. A step with neither has no place. -/
def placeOf (walk : Walk) (step : Arg.Step) : Option Place :=
  ((walk.drawnAt step).orElse fun _ =>
    (walk.steps.map (·.1)).find? fun unit => step.prems.any unit.props.contains).map (·.place)

/-- The place just past the last word of a unit's sentence: any place that starts here or
later is after the sentence. A unit that starts in no sentence of its paragraph counts as its
own sentence. -/
private def afterSentence (walk : Walk) (unit : TextUnit) : Place :=
  let sentences := ((walk.doc.paras.find? (·.block.id == unit.place.para)).map
    (·.sentences)).getD []
  let own := (sentences.find? fun sentence =>
    sentence.start ≤ unit.place.span.start && unit.place.span.start < sentence.stop).getD
    unit.place.span
  ⟨unit.place.para, ⟨own.stop, own.stop + 1⟩⟩

end Walk

/-- Findings of `READ-INFER-UNMARKED`: a step with at least one premise and no marker, placed
at the unit that draws its conclusion. A step whose conclusion no unit expresses is placed at
the first unit of one of its premises, and a step with no unit at all is about the document
as a whole. -/
def unmarkedFindings (walk : Walk) : List Finding :=
  (walk.frame.reading.map.steps.filter fun step =>
    step.marker.isNone && !step.prems.isEmpty).map fun step =>
      walk.fault "READ-INFER-UNMARKED" .note (walk.placeOf step)
        (s!"The text does not signal {stepSummary walk.frame.reading step}: the step has no " ++
         "marker.")
        [("step", .text step.id)]

/-- Findings of `READ-MARK-NOINFER`: an answer that a connective signals an inference with no
premises. -/
def noPremiseFindings (walk : Walk) : List Finding :=
  walk.frame.obligations.filterMap fun obligation =>
    match walk.frame.answer obligation with
    | some (.inference [] conclusion _) =>
      some <| walk.fault "READ-MARK-NOINFER" .warn (some ⟨obligation.para, obligation.span⟩)
        (s!"The connective signals an inference to the unit {conclusion}, and the reader " ++
         "found no premise of it in the text.")
        [("obligation", .text obligation.id)] (walk.annotators [obligation])
    | _ => none

/-- Findings of `READ-PREM-LATE`: a premise of a step whose first unit starts after the
sentence of the unit that draws the step's conclusion. -/
def lateFindings (walk : Walk) : List Finding :=
  walk.frame.reading.map.steps.flatMap fun step =>
    match walk.drawnAt step with
    | none => []
    | some drawn =>
      step.prems.eraseDups.filterMap fun prop =>
        match (walk.stating prop).head? with
        | none => none
        | some first =>
          if first.place.startsBefore walk.frame.order (walk.afterSentence drawn) then none
          else
            some <| walk.fault "READ-PREM-LATE" .note (some first.place)
              (s!"The premise {propText walk.frame prop} of the step {step.id} is first in " ++
               s!"the text here, after the unit {drawn.id} that draws the conclusion of the " ++
               s!"step: {placeText walk.doc.blocks drawn.place}.")
              [("step", .text step.id), ("prop", .text prop)]
              (walk.annotators (walk.markerOf step).toList)

/-- Findings of all inference checks. -/
def inferenceFindings (walk : Walk) : List Finding :=
  unmarkedFindings walk ++ noPremiseFindings walk ++ lateFindings walk

end Baroco.State
