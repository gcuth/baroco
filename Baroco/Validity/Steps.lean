import Baroco.Logic.Parse
import Baroco.Logic.Verdict
import Baroco.Read.Reading

/-!
# The steps of tier T4: their forms and their verdicts

Tier T4 reads the steps of the argument map that the text presents as
necessary (`mode: deductive`), and the forms of their propositions (layer
L6). `resultsOf` gives what the tier knows of each such step (the
specification, section 11.6):

* a step with a form of each of its propositions has the result of the
  verdict procedure (`Baroco.Logic.resultOf`) for the forms of its premises
  and of its conclusion;
* a step with a proposition that has no form has no verdict: the reading has
  no form of the proposition, or the reader cannot state the proposition in
  the language of the forms (`"form": null`).

A step that the text presents as probable (`mode: defeasible`) has no
verdict: the text does not say that its conclusion follows of necessity.

A result has the liberties of the forms of its step: each verdict lists the
simplifications that it rests on (the specification, section 11.4).

The functions read a well-formed reading: each text of a form is a form of
the language for the signature of the reading (`READ-WF-FORM`).
-/

namespace Baroco.Validity

open Baroco.Read
open Baroco.Logic (Form FinModel Runs Result)

/-- The form of a proposition of a reading: the form of the text that the reading gives,
for the signature of the reading. A proposition with no text has no form, and a text that
is no form of the language has none: a well-formed reading has no such text. -/
def formOf? (reading : Reading) (prop : String) : Option Form :=
  ((reading.forms.of? prop).bind (·.text)).bind fun text =>
    (Logic.parse reading.forms.sig text).toOption

/-- What tier T4 knows of the forms of a step. -/
inductive Judged where
  /-- Some propositions of the step have no form, so the step has no verdict: these
  propositions, in the order of the step, each one time. -/
  | unformalised (props : List String)
  /-- The result of the verdict procedure for the forms of the premises and the form of the
  conclusion. -/
  | judged (premises : List Form) (conclusion : Form) (result : Result)
  deriving DecidableEq, Repr

/-- What tier T4 knows of a step that the text presents as necessary. -/
structure StepResult where
  /-- The step. -/
  step : Arg.Step
  /-- The forms of the step and their result, or the propositions with no form. -/
  judged : Judged
  /-- The liberties of the forms of the propositions of the step, in the order of the step,
  each one time. -/
  liberties : List Liberty
  deriving DecidableEq, Repr

namespace StepResult

/-- The proof file that the result waits for, as the premises and the conclusion of the
file. -/
def awaits (result : StepResult) : Option (List Form × Form) :=
  match result.judged with
  | .judged premises conclusion found => found.awaits premises conclusion
  | .unformalised _ => none

/-- The verdict of the step, if the step has a form of each proposition. -/
def verdict? (result : StepResult) : Option Logic.Verdict :=
  match result.judged with
  | .judged _ _ found => some found.verdict
  | .unformalised _ => none

/-- The countermodel of a step that is not valid. -/
def countermodel? (result : StepResult) : Option FinModel :=
  match result.verdict? with
  | some (.invalid model) => some model
  | _ => none

/-- The name of the verdict: `valid`, `invalid` or `unknown`. A step with a proposition that
has no form has the verdict `unknown`. -/
def verdictName (result : StepResult) : String :=
  match result.verdict? with
  | some (.valid _) | some .trivial => "valid"
  | some (.invalid _) => "invalid"
  | some (.unknown _) | none => "unknown"

/-- The name of the certificate of a verdict: `table` for the truth table, `script` for a
proof of the tactic set that Lean checked, `trivial` for premises that are inconsistent, and
`model` for a countermodel. A step with no verdict has no certificate. -/
def certificate? (result : StepResult) : Option String :=
  match result.verdict? with
  | some (.valid .table) => some "table"
  | some (.valid .script) => some "script"
  | some .trivial => some "trivial"
  | some (.invalid _) => some "model"
  | some (.unknown _) | none => none

/-- The name of the stage at which the procedure stopped with no verdict: `unformalised` for
a proposition with no form, `unsupported` for a modal operator, `pending` for a proof file
with no run, and `budget` for a search and a run that gave no answer. -/
def stage? (result : StepResult) : Option String :=
  match result.judged with
  | .unformalised _ => some "unformalised"
  | .judged _ _ found =>
    match found.verdict with
    | .unknown .modal => some "unsupported"
    | .unknown (.pending _) => some "pending"
    | .unknown (.unproved ..) => some "budget"
    | _ => none

/-- The name of what the checks know of the consistency of the premises: `consistent`,
`inconsistent` or `unknown`. A step with a proposition that has no form has none. -/
def consistency? (result : StepResult) : Option String :=
  match result.judged with
  | .unformalised _ => none
  | .judged _ _ found =>
    match found.consistency with
    | .consistent _ => some "consistent"
    | .inconsistent _ => some "inconsistent"
    | .unknown _ => some "unknown"

end StepResult

/-- What tier T4 knows of a step of a reading, with the runs of proof files that the server
has. -/
def resultOf (runs : Runs) (reading : Reading) (step : Arg.Step)
    (limits : Logic.Search.Limits := {}) : StepResult :=
  let props := (step.prems ++ [step.concl]).eraseDups
  let liberties := (props.flatMap fun prop =>
    ((reading.forms.of? prop).map (·.liberties)).getD []).eraseDups
  let judged :=
    match step.prems.mapM (formOf? reading), formOf? reading step.concl with
    | some premises, some conclusion =>
      .judged premises conclusion (Logic.resultOf runs premises conclusion limits)
    | _, _ => .unformalised (props.filter fun prop => (formOf? reading prop).isNone)
  { step, judged, liberties }

/-- What tier T4 knows of each step that the text presents as necessary, in the order of
the map. -/
def resultsOf (runs : Runs) (reading : Reading) (limits : Logic.Search.Limits := {}) :
    List StepResult :=
  (reading.map.steps.filter (·.mode == .deductive)).map (resultOf runs reading · limits)

end Baroco.Validity
