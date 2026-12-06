import Baroco.Logic.Parse
import Baroco.Logic.Verdict
import Baroco.Validity.LexMap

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

The result has the live alternatives of the forms of the step (step 6). The
tier gives the step to the verdict procedure with one proposition in its
alternative form, and each other proposition in its first form. An
alternative that makes valid a step that is not valid has the answers of
step 4 for its forms.

For a step that is not valid, the result says what each bridge premise of the
reading does to the gap (the specification, section 11.6, step 5). A bridge
premise is a premise that the text does not state, and that the reader
proposes for the step. The tier gives the step with this premise to the
verdict procedure: the premise closes the gap if the step is then valid, with
premises that are not inconsistent. A bridge premise that is the conclusion,
or the conditional from the premises to the conclusion, closes each gap: it
is the step itself as a premise (`isStepItself`), and the tier asks nothing
more about it.

For a step that is not valid, the result says too if the step is valid with
one symbol for two symbols of one word (step 7). The tier reads each pair of
symbols of the forms of the step that the lexical maps of its propositions
give to one lemma in two places (`Baroco.Validity.sharedWord`). The two are
two predicates with one number of arguments, or two constants. The tier puts
the first symbol in each place of the second one, and gives the step to the
verdict procedure.

A step with a modal operator is a modal step (the specification, section
11.9). The verdict procedure reads such a step as a first-order step
(`Baroco.Logic.Signature.pose`), with the frame condition of each modality
of the signature of the reading as a premise. The frame conditions of the
modalities of a step are assumptions of its verdict
(`StepResult.frames`). This build reads modal forms with letters only: a
step with a modal operator and with a term, an equality or a quantifier has
no verdict.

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

/-- The forms of the premises of a step, each premise one time, and the form of its
conclusion, if `formOf` gives a form for each of these propositions. -/
def formsBy (formOf : String → Option Form) (step : Arg.Step) : Option (List Form × Form) := do
  let premises ← step.prems.eraseDups.mapM formOf
  let conclusion ← formOf step.concl
  pure (premises, conclusion)

/-- The forms of the step with the id `id` of a reading: each proposition has its first
form. -/
def stepForms (reading : Reading) (id : String) : Option (List Form × Form) :=
  (reading.map.steps.find? (·.id == id)).bind (formsBy (formOf? reading))

/-- The form of the alternative `number` of the form of a proposition, from 1, if the
alternative is live. -/
def alternativeForm? (reading : Reading) (prop : String) (number : Nat) : Option Form := do
  let alt ← (((reading.forms.of? prop).map (·.alts)).getD [])[number - 1]?
  if number == 0 || alt.status != .live then none
  else (Logic.parse reading.forms.sig alt.text).toOption

/-- The forms of the step with the id `id` of a reading, where the proposition `prop` has
its live alternative `number` and each other proposition has its first form. -/
def alternativeForms (reading : Reading) (id prop : String) (number : Nat) :
    Option (List Form × Form) := do
  let step ← reading.map.steps.find? (·.id == id)
  let form ← alternativeForm? reading prop number
  formsBy (fun other => if other == prop then some form else formOf? reading other) step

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

/-- The parts of a form that the connective `and` joins, in the order of the form. -/
def conjuncts : Form → List Form
  | .and first second => conjuncts first ++ conjuncts second
  | form => [form]

/-- Is a bridge premise the step itself as a premise: the conclusion of the step, or the
conditional from each premise of the step to its conclusion? Such a premise closes each
gap. The premises of the conditional can be in each order. -/
def isStepItself (premises : List Form) (conclusion bridge : Form) : Bool :=
  bridge == conclusion ||
  match bridge with
  | .imp given concluded =>
    let needed := premises.flatMap conjuncts
    concluded == conclusion && !needed.isEmpty &&
      (conjuncts given).all needed.contains && needed.all (conjuncts given).contains
  | _ => false

/-- What tier T4 knows of a bridge premise for the gap of a step. -/
inductive Closing where
  /-- The bridge premise is the step itself as a premise (`isStepItself`). -/
  | trivial
  /-- The result of the verdict procedure for the step with the bridge premise as one more
  premise. -/
  | judged (result : Result)
  deriving DecidableEq, Repr

/-- What a bridge premise does to the gap of its step. -/
inductive BridgeOutcome where
  /-- With the bridge premise, the step is valid, and its premises are consistent. -/
  | closes
  /-- The bridge premise is the step itself as a premise. -/
  | trivial
  /-- The bridge premise is inconsistent with the premises of the step. -/
  | clashes
  /-- With the bridge premise, the step is not valid. -/
  | stays
  /-- The checks do not know. -/
  | unknown
  deriving DecidableEq, Repr

/-- A bridge premise that the reader proposes for a step that is not valid. -/
structure Bridge where
  /-- The text of the form, as the reader gave it. -/
  text : String
  /-- The form. -/
  form : Form
  /-- What the tier knows of the step with this premise. -/
  closing : Closing
  deriving DecidableEq, Repr

/-- What the bridge premise does to the gap of its step. -/
def Bridge.outcome (bridge : Bridge) : BridgeOutcome :=
  match bridge.closing with
  | .trivial => .trivial
  | .judged found =>
    match found.verdict with
    | .valid _ => .closes
    | .trivial => .clashes
    | .invalid _ => .stays
    | .unknown _ => .unknown

/-- A live alternative of the form of a proposition of a step, with what tier T4 knows of
the step if the proposition has this form and each other proposition has its first form. -/
structure Alternative where
  /-- The proposition. -/
  prop : String
  /-- The number of the alternative among the alternatives of the form of the proposition,
  from 1. -/
  number : Nat
  /-- The text of the form, as the reader gave it. -/
  text : String
  /-- The form. -/
  form : Form
  /-- The forms of the premises of the step with this form of the proposition. -/
  premises : List Form
  /-- The form of the conclusion of the step with this form of the proposition. -/
  conclusion : Form
  /-- The result of the verdict procedure for these forms. -/
  result : Result
  /-- If the alternative makes valid a step that is not valid: the premises that the
  conclusion then repeats. -/
  repeats : List String := []
  /-- If the alternative makes valid a step that is not valid, and the conclusion then
  repeats no premise: what the tier knows of the need for each premise. -/
  needs : List PremiseNeed := []
  deriving DecidableEq, Repr

/-- Two symbols of a step that the reading gives to one word in two places, with what tier
T4 knows of the step if the two are one symbol. -/
structure Identified where
  /-- The symbol that stays, with its word. -/
  first : LexWord
  /-- The symbol that becomes the first symbol, with its word: the word has the lemma of
  the word of the first symbol. -/
  second : LexWord
  /-- The forms of the premises of the step with one symbol for the two, each one time. -/
  premises : List Form
  /-- The form of the conclusion of the step with one symbol for the two. -/
  conclusion : Form
  /-- The result of the verdict procedure for these forms. -/
  result : Result
  deriving DecidableEq, Repr

/-- The name of a verdict: `valid`, `invalid` or `unknown`. -/
def verdictName : Logic.Verdict → String
  | .valid _ | .trivial => "valid"
  | .invalid _ => "invalid"
  | .unknown _ => "unknown"

/-- The name of the certificate of a verdict: `table` for the truth table, `script` for a
proof of the tactic set that Lean checked, `trivial` for premises that are inconsistent, and
`model` for a countermodel. A step with no verdict has no certificate. -/
def certificateOf? : Logic.Verdict → Option String
  | .valid .table => some "table"
  | .valid .script => some "script"
  | .trivial => some "trivial"
  | .invalid _ => some "model"
  | .unknown _ => none

/-- The name of the stage at which the procedure stopped with no verdict: `unsupported` for a
modal step that this build does not read, `pending` for a proof file with no run, and `budget` for a search and a run
that gave no answer. -/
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
  /-- The liberties of the forms of the propositions of the step, in the order of the step,
  each one time. -/
  liberties : List Liberty
  /-- For a valid step: the premises that the conclusion repeats, in the order of the step.
  Such a premise is the conclusion, or it has the form of the conclusion. -/
  repeats : List String := []
  /-- For a valid step whose conclusion repeats no premise: what the tier knows of the need
  for each premise, in the order of the step. -/
  needs : List PremiseNeed := []
  /-- For a step that is not valid: the bridge premises that the reader proposes for it, in
  the order of the reading. -/
  bridges : List Bridge := []
  /-- For a step with a form of each proposition: the live alternatives of these forms, in
  the order of the step, each with the result of the step with it. -/
  alternatives : List Alternative := []
  /-- For a step that is not valid: each pair of symbols of its forms that the reading gives
  to one word in two places, in the order of the forms, with the result of the step if the
  two are one symbol. -/
  identified : List Identified := []
  /-- For a modal step that the checks read: the assumptions of the verdict. They are the
  name and the frame condition of each modality of the forms of the step, in the order of
  the signature. -/
  frames : List (String × Logic.Frame) := []
  deriving DecidableEq, Repr

/-- The assumptions of the verdict of a step with some forms of the signature `sig`: for a
modal step that the checks read, the name and the frame condition of each modality of the
forms, in the order of the signature. Each other step has none. -/
def framesOf (sig : Logic.Signature) (premises : List Form) (conclusion : Form) :
    List (String × Logic.Frame) :=
  if !Logic.isModalStep premises conclusion then [] else
    let used := (conclusion :: premises).flatMap (·.modalities)
    sig.modals.zipIdx.filterMap fun (modality, index) =>
      if used.contains index then some (modality.name, modality.frame) else none

namespace StepResult

/-- The proof files that the result waits for, each as the premises and the conclusion of
the file: the file of the verdict, the files of the answers about the premises, the files of the step
with each bridge premise and with each live alternative, and the files of the step with one
symbol for two symbols of one word. `sig` is the signature of the reading: a file has the
forms of a step as the signature poses it. -/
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

/-- Is the step a modal step that the checks read: has a form of it a modal operator, and
has each of its forms letters only? -/
def isModal (result : StepResult) : Bool :=
  match result.judged with
  | .judged premises conclusion _ => Logic.isModalStep premises conclusion
  | .unformalised _ => false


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

/-- The name of the verdict of the step: `valid`, `invalid` or `unknown`. A step with a
proposition that has no form has the verdict `unknown`. -/
def verdictName (result : StepResult) : String :=
  (result.verdict?.map Validity.verdictName).getD "unknown"

/-- The name of the certificate of the verdict of the step (`certificateOf?`). -/
def certificate? (result : StepResult) : Option String :=
  result.verdict?.bind certificateOf?

/-- The name of the stage at which the procedure stopped with no verdict: `unformalised` for
a proposition with no form, or the stage of the verdict (`stageOf?`). -/
def stage? (result : StepResult) : Option String :=
  match result.verdict? with
  | some verdict => stageOf? verdict
  | none => some "unformalised"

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

/-- Step 4 for a valid step whose propositions have the forms `formOf`: the premises that the
conclusion repeats and, if it repeats none, what the tier knows of the need for each
premise. -/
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

/-- The live alternatives of the forms of the propositions of a step, each with the result
of the step with it (the specification, section 11.6, step 6). One proposition has its
alternative, and each other proposition has its first form. `deep` says if the step is not
valid with its first forms: then an alternative that makes it valid has the answers of step
4 too. -/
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

/-- The pairs of symbols of the forms of a step that the reading gives to one word in two
places, each with the result of the step if the two are one symbol (the specification,
section 11.6, step 7). The symbols are in the order of the forms. The two symbols of a pair
are two predicates with one number of arguments, or two constants: the first one is then in
each place of the second one. `doc` gives the lemma of each word. -/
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

/-- What tier T4 knows of a step of a reading of a document, with the runs of proof files
that the server has. -/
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

/-- What tier T4 knows of each step that the text presents as necessary, in the order of
the map. -/
def resultsOf (runs : Runs) (doc : Doc) (reading : Reading)
    (limits : Logic.Search.Limits := {}) : List StepResult :=
  (reading.map.steps.filter (·.mode == .deductive)).map (resultOf runs doc reading · limits)

end Baroco.Validity
