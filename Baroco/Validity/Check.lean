import Baroco.Counted
import Baroco.Oblig.Discharge
import Baroco.Read.Flag
import Baroco.Read.Wf
import Baroco.Validity.Steps

/-!
# The checks of the validity of the steps: tier T4

Tier T4 reads the reading of one reader: the steps of its argument map that
the text presents as necessary, and the forms of their propositions.
`validityOf` gives what the tier knows of one reading, and `validity` gives
it for each reading of a version.

* A reading that is not well-formed has no part in the tier.
* An obligation with no answer blocks the tier for its paragraph, as it
  blocks tier T3 (the specification, section 8.3): the tier gives no finding
  at the words of such a paragraph. The result has the verdict of each step.
* A finding is at the words of the marker of its step: the connective that
  signals the step. A step with no marker has its findings at the last unit
  that expresses its conclusion (the specification, section 11.6, step 5).
* A finding has the flag for the independence of its readers
  (`Baroco.Read.Flag`).

The checks of this build:

* `LOG-INCONSISTENT`, an error: the premises of a step are inconsistent. The
  step is valid for a trivial reason, and it gives no support to its
  conclusion.
* `LOG-UNKNOWN`, a note: a step that the text presents as necessary has no
  verdict. The message says at which stage the procedure stopped: a
  proposition has no form, a form has a modal operator, the proof file of
  the step has no run, or the search and the run gave no answer.

Each check has its repairs in one table (`repairs`), as the checks of tier
T3 have.
-/

namespace Baroco.Validity

open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report

/-- The repairs of each check of tier T4: the id of the check, and what an author or a
reader can do about a finding of it. -/
def repairs : List (String × List String) :=
  [("LOG-INCONSISTENT",
    ["Find the premises that contradict each other, and remove one of them or state it again.",
     "If a form says more than its sentence says, correct the form with reading_put."]),
   ("LOG-UNKNOWN",
    ["If a proposition of the step has no form, give its form with reading_put.",
     "If the step is too large for the checks, state the steps between its premises and " ++
       "its conclusion.",
     "If the text does not present the conclusion as necessary, give the step the mode " ++
       "defeasible."])]

/-- The repairs of a check of tier T4. -/
def repairsOf (check : String) : List String := (repairs.lookup check).getD []

/-- The ids of the checks of tier T4, in the order of the table of repairs. -/
def checks : List String := repairs.map (·.1)

/-- What tier T4 knows of the reading of one reader. -/
structure Known where
  /-- The reader. -/
  reader : String
  /-- The findings of the checks, without those at the words of a blocked paragraph. -/
  findings : List Finding
  /-- What the tier knows of each step that the text presents as necessary, in the order of
  the map. -/
  steps : List StepResult
  deriving DecidableEq, Repr

/-- The obligation of the marker of a step, if the step has a marker and the document has
its obligation. -/
def markerOf (found : Asked) (step : Arg.Step) : Option Obligation :=
  step.marker.bind fun key => found.obligations.find? (·.key == key)

/-- The words of a step for a finding of the logic: the words of its marker or, for a step
with no marker, the last unit that expresses its conclusion, in the order of the text. A
step with no marker and no such unit has no words. -/
def placeOf (doc : Doc) (found : Asked) (reading : Reading) (step : Arg.Step) : Option Place :=
  match markerOf found step with
  | some obligation => some ⟨obligation.para, obligation.span⟩
  | none =>
    ((doc.blocks.flatMap fun block => reading.units.filter fun unit =>
      unit.place.para == block.id && unit.props.contains step.concl).getLast?).map (·.place)

/-- A finding of a check of tier T4 about a step: it rests on the reading and, if only a
syntax annotation raises the obligation of the marker of the step, on the reader of this
annotation. It has the repairs of its check. -/
private def fault (doc : Doc) (found : Asked) (reading : Reading) (step : Arg.Step)
    (check : String) (severity : Severity) (message : String)
    (evidence : List (String × Datum)) : Finding :=
  let reader := reading.reader.id
  let others := annotators doc found.bySyntax (markerOf found step).toList
  { check, severity, message
    place := placeOf doc found reading step
    evidence := ("step", .text step.id) :: evidence
    repairs := repairsOf check
    readers := reader :: sortBy (· < ·) (others.filter (· != reader)) }

/-- Some propositions as a part of a sentence: `the proposition P1`, or `the propositions P1
and P2`. -/
private def named (props : List String) : String :=
  s!"the proposition{if props.length == 1 then "" else "s"} {joined props}"

/-- What the search for a countermodel gave, as a part of a sentence. `exhausted` says if
the search read each domain to its end. -/
private def searchText (limits : Logic.Search.Limits) (exhausted : Bool) : String :=
  if exhausted then s!"no model with {counted limits.maxDomain "thing"} or less is a countermodel"
  else "the search for a countermodel used its budget"

/-- Why a step has no verdict, as the end of a sentence, with the evidence for it. A step
with a verdict has no such reason. -/
private def unknownReason (reading : Reading) (limits : Logic.Search.Limits)
    (result : StepResult) : Option (String × List (String × Datum)) :=
  let noProof (exhausted : Bool) (last : String) : String :=
    "the truth table does not show that the step is valid, " ++
    s!"{searchText limits exhausted}, and {last}"
  match result.judged with
  | .unformalised props =>
    let stated := props.filter fun prop => (reading.forms.of? prop).any (·.text.isNone)
    let absent := props.filter (!stated.contains ·)
    some (" and ".intercalate <|
      (if absent.isEmpty then [] else [s!"the reading has no form of {named absent}"]) ++
      (if stated.isEmpty then [] else
        [s!"the reader cannot state {named stated} in the language of the forms"]),
      [("props", .texts props)])
  | .judged _ _ found =>
    match found.verdict with
    | .unknown .modal =>
      let props := ((result.step.prems ++ [result.step.concl]).eraseDups.filter fun prop =>
        (formOf? reading prop).any (·.isModal))
      some (s!"the form of {named props} has a modal operator, and this build has no check " ++
            "for a modal step", [("props", .texts props)])
    | .unknown (.pending exhausted) =>
      some (noProof exhausted "Lean did not run the proof of the step", [])
    | .unknown (.unproved exhausted stopped) =>
      some (noProof exhausted <|
        if stopped then "the run of the proof used its time"
        else "the tactic set found no proof of the step", [])
    | _ => none

/-- The finding of `LOG-UNKNOWN` for a step with no verdict. -/
private def unknownFinding (doc : Doc) (found : Asked) (reading : Reading)
    (limits : Logic.Search.Limits) (result : StepResult) : Option Finding :=
  (unknownReason reading limits result).map fun (reason, evidence) =>
    fault doc found reading result.step "LOG-UNKNOWN" .note
      s!"The step {result.step.id} has no verdict: {reason}."
      (("stage", .text (result.stage?.getD "")) :: evidence)

/-- The finding of `LOG-INCONSISTENT` for a step with premises that are inconsistent. -/
private def inconsistentFinding (doc : Doc) (found : Asked) (reading : Reading)
    (result : StepResult) : Option Finding :=
  match result.judged with
  | .judged _ _ { consistency := .inconsistent how, .. } =>
    let premises := result.step.prems.eraseDups
    let one := premises.length == 1
    some <| fault doc found reading result.step "LOG-INCONSISTENT" .error
      (s!"The premise{if one then "" else "s"} {joined premises} of the step " ++
       s!"{result.step.id} {if one then "is" else "are"} inconsistent: no situation makes " ++
       s!"{if one then "it" else "each of them"} true. So the step is valid for a trivial " ++
       "reason, and it gives no support to its conclusion.")
      [("props", .texts premises),
       ("by", .text (match how with | .table => "table" | .script => "script"))]
  | _ => none

/-- The findings of the checks of tier T4 for the result of a step. -/
def findingsOf (doc : Doc) (found : Asked) (reading : Reading) (limits : Logic.Search.Limits)
    (result : StepResult) : List Finding :=
  (inconsistentFinding doc found reading result).toList ++
    (unknownFinding doc found reading limits result).toList

/-- What tier T4 knows of a well-formed reading of a document, with the runs of proof files
that the server has. `found` has the obligations of the document. -/
def validityOf (doc : Doc) (found : Asked) (runs : Logic.Runs) (reading : Reading)
    (limits : Logic.Search.Limits := {}) : Known :=
  let blocked := blockedParas doc found reading
  let steps := resultsOf runs reading limits
  { reader := reading.reader.id
    steps
    findings := (steps.flatMap (findingsOf doc found reading limits)).filter fun finding =>
      !finding.place.any fun place => blocked.any (·.1 == place.para) }

/-- What tier T4 knows of a version of a document: the result of each well-formed reading,
in the order of `readings`. Each finding has the flag for the independence of its readers. -/
def validity (doc : Doc) (found : Asked) (runs : Logic.Runs) (readings : List Reading)
    (limits : Logic.Search.Limits := {}) : List Known :=
  let each := (wellFormed doc.blocks readings).map (validityOf doc found runs · limits)
  (each.zip (flaggedEach readings (each.map (·.findings)))).map fun (one, findings) =>
    { one with findings }

end Baroco.Validity
