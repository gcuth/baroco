import Baroco.Logic.Parse
import Baroco.Logic.Verdict
import Baroco.Validity.LexMap

/-!
# Tier T4 steps: forms and verdicts

Tier T4 reads the steps of the argument map that the text presents as necessary
(`mode: deductive`), together with the forms of their propositions (layer L6). `resultsOf`
reports what the tier knows of each such step:

* if every proposition of the step has a form, the result is that of the verdict procedure
  (`Baroco.Logic.resultOf`) on the forms of its premises and conclusion. A premise that the
  step names twice counts once;
* if some proposition has no form, the step has no verdict. Either the reading gives no form
  for the proposition, or the reader cannot state it in the language of forms
  (`"form": null`).

A step that the text presents as probable (`mode: defeasible`) gets no verdict: the text does
not claim that its conclusion follows of necessity.

A result carries the liberties of its step's forms, so every verdict lists the simplifications
it rests on.

For a valid step, the result also reports (`stepFour`):

* the premises that the conclusion repeats: a premise that is the conclusion, or one that has
  the conclusion's form. Forms carry no names of bound variables, so two texts that differ
  only in those names have the same form;
* for each premise, whether the conclusion needs it (`Baroco.Logic.needOf`). There is no such
  answer when the conclusion repeats a premise, since that premise is enough on its own, nor
  when the premises are inconsistent, since every premise is then idle for a trivial reason.

The result includes the live alternatives of the step's forms. The tier passes the step to the
verdict procedure with one proposition in its alternative form and every other proposition in
its first form. An alternative that makes an invalid step valid also gets the answers about
repeated and needed premises.

For an invalid step, the result reports what each bridge premise of the reading does to the
gap. A bridge premise is one that the text does not state and that the reader proposes for the
step. The tier runs the verdict procedure on the step with that premise added: the premise
closes the gap if the step becomes valid and its premises are not inconsistent. A bridge
premise that is the conclusion, or the conditional from the premises to the conclusion,
closes every gap: it is the step itself restated as a premise (`isStepItself`), and the tier
asks nothing more about it.

For an invalid step, the result also reports whether the step becomes valid when two symbols
for one word are merged into one. The tier considers every pair of symbols in the step's forms
that the lexical maps of its propositions tie to the same lemma at two places
(`Baroco.Validity.sharedWord`). Both must be predicates of the same arity, or both constants.
The tier puts the first symbol in place of every occurrence of the second, and runs the
verdict procedure again.

A step with a modal operator is a modal step. The verdict procedure reads it as a first-order
step (`Baroco.Logic.Signature.pose`), with the frame condition of every modality in the
reading's signature as a premise. The frame conditions of the modalities in a step are
assumptions of its verdict (`StepResult.frames`). Modal forms are read only when they use
letters alone: a step with a modal operator and a term, an equality or a quantifier gets no
verdict.

These functions expect a well-formed reading: every form text is a form of the language for
the reading's signature (`READ-WF-FORM`).
-/

namespace Baroco.Validity

open Baroco.Read
open Baroco.Logic (Form FinModel Runs Result)

/-- The form of a proposition: the reading's text for it, parsed with the reading's
signature. A proposition without a text has no form, and neither does a text that does not
parse; a well-formed reading contains no such text. -/
def formOf? (reading : Reading) (prop : String) : Option Form :=
  ((reading.forms.of? prop).bind (·.text)).bind fun text =>
    (Logic.parse reading.forms.sig text).toOption

/-- The forms of a step's premises (each premise once) and of its conclusion, if `formOf`
returns a form for every one of these propositions. -/
def formsBy (formOf : String → Option Form) (step : Arg.Step) : Option (List Form × Form) := do
  let premises ← step.prems.eraseDups.mapM formOf
  let conclusion ← formOf step.concl
  pure (premises, conclusion)

/-- The forms of the reading's step `id`, with every proposition in its first form. -/
def stepForms (reading : Reading) (id : String) : Option (List Form × Form) :=
  (reading.map.steps.find? (·.id == id)).bind (formsBy (formOf? reading))

/-- The form of a proposition's alternative `number` (counted from 1), if that alternative is
live. -/
def alternativeForm? (reading : Reading) (prop : String) (number : Nat) : Option Form := do
  let alt ← (((reading.forms.of? prop).map (·.alts)).getD [])[number - 1]?
  if number == 0 || alt.status != .live then none
  else (Logic.parse reading.forms.sig alt.text).toOption

/-- The forms of the reading's step `id`, with `prop` in its live alternative `number` and
every other proposition in its first form. -/
def alternativeForms (reading : Reading) (id prop : String) (number : Nat) :
    Option (List Form × Form) := do
  let step ← reading.map.steps.find? (·.id == id)
  let form ← alternativeForm? reading prop number
  formsBy (fun other => if other == prop then some form else formOf? reading other) step

/-- What tier T4 knows of the forms of a step. -/
inductive Judged where
  /-- Some propositions of the step have no form, so the step has no verdict. Lists those
  propositions in step order, each once. -/
  | unformalised (props : List String)
  /-- The result of the verdict procedure on the forms of the premises and of the
  conclusion. -/
  | judged (premises : List Form) (conclusion : Form) (result : Result)
  deriving DecidableEq, Repr

/-- What tier T4 knows about whether a valid step needs one of its premises. -/
structure PremiseNeed where
  /-- The premise. -/
  prop : String
  /-- The forms of the step's other premises. -/
  rest : List Form
  /-- Whether the conclusion needs the premise. -/
  need : Logic.Need
  deriving DecidableEq, Repr

/-- The parts of a form joined by `and`, in order, with nested conjunctions flattened. -/
def conjuncts : Form → List Form
  | .and first second => conjuncts first ++ conjuncts second
  | form => [form]

/-- Whether a bridge premise is the step itself restated as a premise: either the step's
conclusion, or the conditional from all the step's premises to its conclusion. Such a premise
closes every gap. The antecedent may list the premises in any order. -/
def isStepItself (premises : List Form) (conclusion bridge : Form) : Bool :=
  bridge == conclusion ||
  match bridge with
  | .imp given concluded =>
    let needed := premises.flatMap conjuncts
    concluded == conclusion && !needed.isEmpty &&
      (conjuncts given).all needed.contains && needed.all (conjuncts given).contains
  | _ => false

/-- What tier T4 knows about a bridge premise for a step's gap. -/
inductive Closing where
  /-- The bridge premise is the step itself restated as a premise (`isStepItself`). -/
  | trivial
  /-- The result of the verdict procedure on the step with the bridge premise added. -/
  | judged (result : Result)
  deriving DecidableEq, Repr

/-- What a bridge premise does to its step's gap. -/
inductive BridgeOutcome where
  /-- With the bridge premise, the step is valid and its premises are consistent. -/
  | closes
  /-- The bridge premise is the step itself restated as a premise. -/
  | trivial
  /-- The bridge premise is inconsistent with the step's premises. -/
  | clashes
  /-- With the bridge premise, the step is still invalid. -/
  | stays
  /-- The checks cannot tell. -/
  | unknown
  deriving DecidableEq, Repr

/-- A bridge premise that the reader proposes for an invalid step. -/
structure Bridge where
  /-- The text of the form, as the reader wrote it. -/
  text : String
  /-- The parsed form. -/
  form : Form
  /-- What the tier knows of the step with this premise added. -/
  closing : Closing
  deriving DecidableEq, Repr

/-- What the bridge premise does to its step's gap. -/
def Bridge.outcome (bridge : Bridge) : BridgeOutcome :=
  match bridge.closing with
  | .trivial => .trivial
  | .judged found =>
    match found.verdict with
    | .valid _ => .closes
    | .trivial => .clashes
    | .invalid _ => .stays
    | .unknown _ => .unknown

/-- A live alternative form of one of a step's propositions, with what tier T4 knows of the
step when that proposition takes this form and every other proposition keeps its first
form. -/
structure Alternative where
  /-- The proposition. -/
  prop : String
  /-- Position of the alternative among the proposition's alternatives, counted from 1. -/
  number : Nat
  /-- The text of the form, as the reader wrote it. -/
  text : String
  /-- The parsed form. -/
  form : Form
  /-- The forms of the step's premises when the proposition takes this form. -/
  premises : List Form
  /-- The form of the step's conclusion when the proposition takes this form. -/
  conclusion : Form
  /-- The result of the verdict procedure on these forms. -/
  result : Result
  /-- If the alternative makes an invalid step valid: the premises that the conclusion then
  repeats. -/
  repeats : List String := []
  /-- If the alternative makes an invalid step valid and the conclusion then repeats no
  premise: what the tier knows about the need for each premise. -/
  needs : List PremiseNeed := []
  deriving DecidableEq, Repr

/-- Two symbols of a step that the reading ties to the same word at two places, with what
tier T4 knows of the step when both are merged into one symbol. -/
structure Identified where
  /-- The symbol that stays, with its word. -/
  first : LexWord
  /-- The symbol that the first replaces, with its word, which has the same lemma as the
  first symbol's word. -/
  second : LexWord
  /-- The forms of the step's premises after the merge, each once. -/
  premises : List Form
  /-- The form of the step's conclusion after the merge. -/
  conclusion : Form
  /-- The result of the verdict procedure on these forms. -/
  result : Result
  deriving DecidableEq, Repr

/-- The name of a verdict: `valid`, `invalid` or `unknown`. -/
def verdictName : Logic.Verdict → String
  | .valid _ | .trivial => "valid"
  | .invalid _ => "invalid"
  | .unknown _ => "unknown"

/-- The name of a verdict's certificate: `table` for a truth table, `script` for a proof by
the tactic set that Lean checked, `trivial` for inconsistent premises, and `model` for a
countermodel. An `unknown` verdict has no certificate. -/
def certificateOf? : Logic.Verdict → Option String
  | .valid .table => some "table"
  | .valid .script => some "script"
  | .trivial => some "trivial"
  | .invalid _ => some "model"
  | .unknown _ => none

/-- The name of the stage at which the procedure stopped without a verdict: `unsupported` for
a modal step that the checks do not read, `pending` for a proof file that has not been run,
and `budget` for a search and a run that found no answer. -/
def stageOf? : Logic.Verdict → Option String
  | .unknown .modal => some "unsupported"
  | .unknown (.pending _) => some "pending"
  | .unknown (.unproved ..) => some "budget"
  | _ => none

/-- What tier T4 knows of a step that the text presents as necessary. -/
structure StepResult where
  /-- The step. -/
  step : Arg.Step
  /-- The forms of the step and their result, or the propositions with no form. -/
  judged : Judged
  /-- The liberties of the forms of the step's propositions, in step order, each once. -/
  liberties : List Liberty
  /-- For a valid step: the premises that the conclusion repeats, in step order. Such a
  premise is either the conclusion itself or has the conclusion's form. -/
  repeats : List String := []
  /-- For a valid step whose conclusion repeats no premise: what the tier knows about the
  need for each premise, in step order. -/
  needs : List PremiseNeed := []
  /-- For an invalid step: the bridge premises that the reader proposes for it, in reading
  order. -/
  bridges : List Bridge := []
  /-- For a step whose propositions all have forms: the live alternatives of those forms, in
  step order, each with the step's result under it. -/
  alternatives : List Alternative := []
  /-- For an invalid step: every pair of symbols in its forms that the reading ties to the
  same word at two places, in form order, with the step's result when both are merged into
  one symbol. -/
  identified : List Identified := []
  /-- For a modal step that the checks read: the assumptions of the verdict, namely the name
  and frame condition of every modality in the step's forms, in signature order. -/
  frames : List (String × Logic.Frame) := []
  deriving DecidableEq, Repr

/-- The assumptions of a step's verdict, given its forms under the signature `sig`: for a
modal step that the checks read, the name and frame condition of every modality its forms
use, in signature order. Any other step has none. -/
def framesOf (sig : Logic.Signature) (premises : List Form) (conclusion : Form) :
    List (String × Logic.Frame) :=
  if !Logic.isModalStep premises conclusion then [] else
    let used := (conclusion :: premises).flatMap (·.modalities)
    sig.modals.zipIdx.filterMap fun (modality, index) =>
      if used.contains index then some (modality.name, modality.frame) else none

namespace StepResult

/-- The proof files that the result waits for, each given as its premises and conclusion: the
file for the verdict, the files for the answers about the premises, the files for the step
with each bridge premise and with each live alternative, and the files for the step with two
symbols of one word merged. `sig` is the reading's signature; a file holds the step's forms
as the signature poses them. -/
def awaited (sig : Logic.Signature) (result : StepResult) : List (List Form × Form) :=
  match result.judged with
  | .judged premises conclusion found =>
    (sig.awaits premises conclusion found).toList ++
      (result.needs.filterMap fun item => sig.needAwaits item.rest conclusion item.need) ++
      (result.bridges.filterMap fun bridge =>
        match bridge.closing with
        | .judged with_ => sig.awaits (premises ++ [bridge.form]) conclusion with_
        | .trivial => none) ++
      (result.alternatives.flatMap fun alt =>
        (sig.awaits alt.premises alt.conclusion alt.result).toList ++
          alt.needs.filterMap fun item => sig.needAwaits item.rest alt.conclusion item.need) ++
      result.identified.filterMap fun pair =>
        sig.awaits pair.premises pair.conclusion pair.result
  | .unformalised _ => []

/-- Whether the step is a modal step that the checks read: at least one of its forms has a
modal operator, and all of its forms use letters only. -/
def isModal (result : StepResult) : Bool :=
  match result.judged with
  | .judged premises conclusion _ => Logic.isModalStep premises conclusion
  | .unformalised _ => false


/-- The premises that the step's conclusion does not need, because the other premises entail
it. -/
def idle (result : StepResult) : List String :=
  result.needs.filterMap fun item =>
    match item.need with
    | .idle _ => some item.prop
    | _ => none

/-- The step's verdict, if every proposition of the step has a form. -/
def verdict? (result : StepResult) : Option Logic.Verdict :=
  match result.judged with
  | .judged _ _ found => some found.verdict
  | .unformalised _ => none

/-- The countermodel of an invalid step. -/
def countermodel? (result : StepResult) : Option FinModel :=
  match result.verdict? with
  | some (.invalid model) => some model
  | _ => none

/-- The name of the step's verdict: `valid`, `invalid` or `unknown`. A step with a
proposition that has no form is `unknown`. -/
def verdictName (result : StepResult) : String :=
  (result.verdict?.map Validity.verdictName).getD "unknown"

/-- The name of the certificate for the step's verdict (`certificateOf?`). -/
def certificate? (result : StepResult) : Option String :=
  result.verdict?.bind certificateOf?

/-- The name of the stage at which the procedure stopped without a verdict: `unformalised`
when a proposition has no form, otherwise the verdict's stage (`stageOf?`). -/
def stage? (result : StepResult) : Option String :=
  match result.verdict? with
  | some verdict => stageOf? verdict
  | none => some "unformalised"

/-- What the checks know of the consistency of the premises, by name: `consistent`,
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

/-- Computes the further answers for a valid step whose propositions have the forms `formOf`:
the premises that the conclusion repeats and, if it repeats none, what the tier knows about
the need for each premise. -/
def stepFour (sig : Logic.Signature) (runs : Runs) (limits : Logic.Search.Limits)
    (step : Arg.Step) (formOf : String → Option Form) (conclusion : Form) :
    List String × List PremiseNeed :=
  let premises := step.prems.eraseDups
  let repeats := premises.filter fun prop =>
    prop == step.concl || formOf prop == some conclusion
  let needs := if !repeats.isEmpty then [] else
    premises.map fun prop =>
      let rest := (premises.filter (· != prop)).filterMap formOf
      { prop, rest, need := sig.needOf runs rest conclusion limits }
  (repeats, needs)

/-- The live alternatives of the forms of a step's propositions, each with the step's result
under it. One proposition takes its alternative and every other proposition keeps its first
form. `deep` tells whether the step is invalid in its first forms; if so, an alternative that
makes it valid also gets the answers of `stepFour`. -/
def alternativesOf (runs : Runs) (limits : Logic.Search.Limits) (reading : Reading)
    (step : Arg.Step) (deep : Bool) : List Alternative :=
  let premises := step.prems.eraseDups
  (premises ++ [step.concl]).eraseDups.flatMap fun prop =>
    (((reading.forms.of? prop).map (·.alts)).getD []).zipIdx.filterMap fun (alt, index) =>
      (alternativeForm? reading prop (index + 1)).bind fun form =>
        let formOf (other : String) : Option Form :=
          if other == prop then some form else formOf? reading other
        (formsBy formOf step).map fun (forms, conclusion) =>
          let result := reading.forms.sig.resultOf runs forms conclusion limits
          let (repeats, needs) :=
            match deep, result.verdict with
            | true, .valid _ => stepFour reading.forms.sig runs limits step formOf conclusion
            | _, _ => ([], [])
          { prop, number := index + 1, text := alt.text, form, premises := forms
            conclusion, result, repeats, needs }

/-- The pairs of symbols in a step's forms that the reading ties to the same word at two
places, each with the step's result when both are merged into one symbol. Symbols come in
form order. Both symbols of a pair are predicates of the same arity, or both are constants;
the first then replaces every occurrence of the second. `doc` supplies the lemma of every
word. -/
def identifiedOf (runs : Runs) (limits : Logic.Search.Limits) (doc : Doc) (reading : Reading)
    (step : Arg.Step) (premises : List Form) (conclusion : Form) : List Identified :=
  let sig := reading.forms.sig
  let words := lexWords doc reading (step.prems ++ [step.concl]).eraseDups
  let symbols := ((premises ++ [conclusion]).flatMap (Form.symbols sig)).eraseDups
  let asOne (first second : String) : Option (Form → Form) :=
    match sig.predIndex? first, sig.predIndex? second with
    | some stays, some goes =>
      if (sig.preds[stays]?.map (·.arity)) == (sig.preds[goes]?.map (·.arity)) then
        some (Form.rename (fun pred => if pred == goes then stays else pred) id)
      else none
    | _, _ =>
      match sig.constIndex? first, sig.constIndex? second with
      | some stays, some goes =>
        some (Form.rename id fun const => if const == goes then stays else const)
      | _, _ => none
  symbols.zipIdx.flatMap fun (first, index) =>
    (symbols.drop (index + 1)).filterMap fun second => do
      let (one, other) ← sharedWord words first second
      let rename ← asOne first second
      let forms := (premises.map rename).eraseDups
      let goal := rename conclusion
      pure { first := one, second := other, premises := forms, conclusion := goal
             result := sig.resultOf runs forms goal limits }

/-- What tier T4 knows of one step of a reading, given the runs of proof files that the
server holds. -/
def resultOf (runs : Runs) (doc : Doc) (reading : Reading) (step : Arg.Step)
    (limits : Logic.Search.Limits := {}) : StepResult :=
  let props := (step.prems ++ [step.concl]).eraseDups
  let liberties := (props.flatMap fun prop =>
    ((reading.forms.of? prop).map (·.liberties)).getD []).eraseDups
  let judged : Judged :=
    match formsBy (formOf? reading) step with
    | some (forms, conclusion) =>
      .judged forms conclusion (reading.forms.sig.resultOf runs forms conclusion limits)
    | none => .unformalised (props.filter fun prop => (formOf? reading prop).isNone)
  let frames := match judged with
    | .judged forms conclusion _ => framesOf reading.forms.sig forms conclusion
    | .unformalised _ => []
  match judged with
  | .judged _ conclusion { verdict := .valid _, .. } =>
    let (repeats, needs) :=
      stepFour reading.forms.sig runs limits step (formOf? reading) conclusion
    { step, judged, liberties, repeats, needs, frames
      alternatives := alternativesOf runs limits reading step false }
  | .judged forms conclusion { verdict := .invalid _, .. } =>
    let bridges := (reading.forms.bridgesOf step.id).filterMap fun text =>
      (Logic.parse reading.forms.sig text).toOption.map fun form =>
        { text, form
          closing :=
            if isStepItself forms conclusion form then .trivial
            else .judged (reading.forms.sig.resultOf runs (forms ++ [form]) conclusion
              limits) }
    { step, judged, liberties, bridges, frames
      alternatives := alternativesOf runs limits reading step true
      identified := identifiedOf runs limits doc reading step forms conclusion }
  | .judged .. =>
    { step, judged, liberties, frames
      alternatives := alternativesOf runs limits reading step false }
  | .unformalised _ => { step, judged, liberties }

/-- What tier T4 knows of every step that the text presents as necessary, in map order. -/
def resultsOf (runs : Runs) (doc : Doc) (reading : Reading)
    (limits : Logic.Search.Limits := {}) : List StepResult :=
  (reading.map.steps.filter (·.mode == .deductive)).map (resultOf runs doc reading · limits)

end Baroco.Validity
