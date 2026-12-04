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
  and of its conclusion. A premise that the step names two times is one
  premise;
* a step with a proposition that has no form has no verdict: the reading has
  no form of the proposition, or the reader cannot state the proposition in
  the language of the forms (`"form": null`).

A step that the text presents as probable (`mode: defeasible`) has no
verdict: the text does not say that its conclusion follows of necessity.

A result has the liberties of the forms of its step: each verdict lists the
simplifications that it rests on (the specification, section 11.4).

For a valid step, the result says two more things (the specification,
section 11.6, step 4):

* the premises that the conclusion repeats: a premise that is the conclusion,
  or a premise with the form of the conclusion. A form has no names of bound
  variables, so two texts that differ only in these names have one form;
* for each premise, if the conclusion needs it (`Baroco.Logic.needOf`). A
  step whose conclusion repeats a premise has no such answer: this premise
  is enough. A step with premises that are inconsistent has none: each
  premise is then idle for a trivial reason.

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

/-- What tier T4 knows of the need for one premise of a valid step. -/
structure PremiseNeed where
  /-- The premise. -/
  prop : String
  /-- The forms of the other premises of the step. -/
  rest : List Form
  /-- Does the conclusion need the premise? -/
  need : Logic.Need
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
  /-- For a valid step: the premises that the conclusion repeats, in the order of the step.
  Such a premise is the conclusion, or it has the form of the conclusion. -/
  repeats : List String := []
  /-- For a valid step whose conclusion repeats no premise: what the tier knows of the need
  for each premise, in the order of the step. -/
  needs : List PremiseNeed := []
  deriving DecidableEq, Repr

namespace StepResult

/-- The proof files that the result waits for, each as the premises and the conclusion of
the file: the file of the verdict, and the files of the answers about the premises. -/
def awaited (result : StepResult) : List (List Form × Form) :=
  match result.judged with
  | .judged premises conclusion found =>
    (found.awaits premises conclusion).toList ++
      result.needs.filterMap fun item => item.need.awaits item.rest conclusion
  | .unformalised _ => []

/-- The premises that the conclusion of the step does not need: the other premises entail
it. -/
def idle (result : StepResult) : List String :=
  result.needs.filterMap fun item =>
    match item.need with
    | .idle _ => some item.prop
    | _ => none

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
  let premises := step.prems.eraseDups
  let judged : Judged :=
    match premises.mapM (formOf? reading), formOf? reading step.concl with
    | some forms, some conclusion =>
      .judged forms conclusion (Logic.resultOf runs forms conclusion limits)
    | _, _ => .unformalised (props.filter fun prop => (formOf? reading prop).isNone)
  match judged with
  | .judged _ conclusion { verdict := .valid _, .. } =>
    let repeats := premises.filter fun prop =>
      prop == step.concl || formOf? reading prop == some conclusion
    let needs := if !repeats.isEmpty then [] else
      premises.map fun prop =>
        let rest := (premises.filter (· != prop)).filterMap (formOf? reading)
        { prop, rest, need := Logic.needOf runs rest conclusion limits }
    { step, judged, liberties, repeats, needs }
  | _ => { step, judged, liberties }

/-- What tier T4 knows of each step that the text presents as necessary, in the order of
the map. -/
def resultsOf (runs : Runs) (reading : Reading) (limits : Logic.Search.Limits := {}) :
    List StepResult :=
  (reading.map.steps.filter (·.mode == .deductive)).map (resultOf runs reading · limits)

end Baroco.Validity
