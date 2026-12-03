import Baroco.Arg.Label
import Baroco.State.Schemes

/-!
# The checks of the support of the steps

The checks of this module read how well the steps of the argument map stand
(the specification, section 11.2):

* `ARG-CQ`, a warning: the reader raises a critical question of the scheme
  of a step, and the text leaves it open.
* `ARG-THIN`, a warning: a step has thin support. It goes from one or two
  examples to a general claim, or one of its premises is a promise of the
  text: the text says that it will show the premise, and it uses the premise
  now.
* `ARG-BARE`, a note: a step rests on the word of the author only. No leaf
  under it has a source, an example or a definition, and none is an example,
  common knowledge or a supposition.
* `ARG-STRICT-UNPROVED`, a note: the text presents a step as necessary, the
  step has no certificate of its validity, and an attack on its conclusion
  or on its inference has an effect on it. A step with a certificate is
  strict, and such an attack has no effect on it (`Baroco/Arg/Attack.lean`).
  A step with no attack of this sort has no finding: the labelling reads it
  as it reads a strict step.

The checks read the steps of the author: a weak point of a position of an
opponent is no fault of the text. The last two checks read the steps with a
premise that the text presents as defeasible. A step that the text presents
as necessary is as good as its premises: the checks of the claims read its
premises, and the logic reads its form.

A leaf under a step is a proposition that the step rests on and that no step
argues for (`Baroco.Arg.ArgMap.leaves`). A leaf is the word of the author if
only the author holds it in the text, and each time on the ground `bare`. A
leaf that no unit expresses is the word of the author too: the text gives
nothing for it. A supposition is no word of the author, because a step under
a supposition rests on the supposition. A view of another holder is no word
of the author, and a leaf that a unit gives as an example (the force
`exemplify`) is evidence of its own sort.

One argument has one finding of `ARG-BARE`. The finding is for the last step
of the argument: a step whose conclusion is no premise of another step that
rests on the word of the author only. The steps of a circle have no last
step, and their labels say that they do not stand.

The labels of the steps are in the result of the tier: the label of each
step under the attacks of the map, and its label with the critical questions
that the reader raises (`Baroco/Arg/Label.lean`).
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Read
open Baroco.Report

namespace Walk

/-- Do the checks of the support read a step: is it a step of the author with a premise that
the text presents as defeasible? -/
def weighs (walk : Walk) (step : Arg.Step) : Bool :=
  step.mode == .defeasible && !step.prems.isEmpty && !walk.isOpposed step

/-- Is a proposition the word of the author only: is each commitment to it a commitment of
the author with the ground `bare`, and does no unit give it as an example? There can be no
commitment to it. -/
def isWord (walk : Walk) (prop : String) : Bool :=
  !(walk.stating prop).any (·.force == .exemplify) &&
    walk.last.commits.all fun commit =>
      !(commit.polarity && commit.prop == prop) ||
        (commit.holder == .author && commit.ground == .bare)

/-- Does a step rest on the word of the author only: is each leaf under it the word of the
author? -/
def isBare (walk : Walk) (step : Arg.Step) : Bool :=
  walk.weighs step && (walk.frame.reading.map.leaves step).all walk.isWord

end Walk

/-- The findings of `ARG-CQ`: a critical question that the reader raises about a step of the
author. -/
def questionFindings (walk : Walk) : List Finding :=
  walk.frame.reading.map.steps.flatMap fun step =>
    if walk.isOpposed step then [] else
      step.raised.eraseDups.filterMap fun number =>
        match step.scheme, step.question? number with
        | some scheme, some (question, _) =>
          some <| walk.fault "ARG-CQ" .warn (walk.placeOf step)
            (s!"The reader raises a critical question about the step {step.id}, which has " ++
             s!"the scheme {scheme.name}, and the text does not answer it: {question}")
            [("step", .text step.id), ("question", .count number)]
            (walk.annotators (walk.markerOf step).toList)
        | _, _ => none

/-- The reasons for which the support of a step is thin, as parts of a sentence: the step
goes from one or two examples to a general claim, and a premise with no argument that the
text only promises to show. -/
private def thinReasons (walk : Walk) (step : Arg.Step) : List String :=
  let prems := step.prems.eraseDups
  let cases := (prems.filter fun prop => step.slots.lookup prop == some .case).length
  let promised := prems.filter fun prop =>
    let stating := walk.stating prop
    (walk.frame.reading.map.arguing prop).isEmpty && !stating.isEmpty &&
      stating.all (·.force == .promise)
  (if step.scheme == some .example && 1 ≤ cases && cases ≤ 2 then
    [s!"it goes from {counted cases "example"} to a general claim"] else []) ++
  promised.map fun prop => s!"the text only promises to show its premise {prop}"

/-- The findings of `ARG-THIN`: a step with thin support. -/
def thinFindings (walk : Walk) : List Finding :=
  (walk.frame.reading.map.steps.filter walk.weighs).filterMap fun step =>
    match thinReasons walk step with
    | [] => none
    | reasons =>
      some <| walk.fault "ARG-THIN" .warn (walk.placeOf step)
        s!"The step {step.id} has thin support: {"; ".intercalate reasons}."
        [("step", .text step.id)] (walk.annotators (walk.markerOf step).toList)

/-- The findings of `ARG-BARE`: the last step of an argument that rests on the word of the
author only. -/
def wordFindings (walk : Walk) : List Finding :=
  let bare := walk.frame.reading.map.steps.filter walk.isBare
  (bare.filter fun step => !bare.any (·.prems.contains step.concl)).map fun step =>
    walk.fault "ARG-BARE" .note (walk.placeOf step)
      (s!"The step {step.id} rests on the word of the author only: no premise under it has " ++
       "a source, an example or a definition, and none is an example, common knowledge or " ++
       "a supposition.")
      [("step", .text step.id)] (walk.annotators (walk.markerOf step).toList)

/-- The attacks that have an effect on a step because it has no certificate, as parts of a
sentence: the attacks of the map that rebut or undercut it, and the critical questions of
the reader that bring such an attack. -/
private def effects (walk : Walk) (step : Arg.Step) : List String :=
  let map := walk.frame.reading.map
  ((map.attacks.filter fun attack =>
    attack.tgt == step.id && attack.how != .undermine && (map.step? attack.src).isSome).map
      (s!"the attack {·.id}")) ++
  (step.raised.eraseDups.filterMap fun number =>
    match step.question? number with
    | some (_, how) =>
      if how == .undermine then none else some s!"the critical question {number} of the reader"
    | none => none)

/-- The findings of `ARG-STRICT-UNPROVED`: a step that the text presents as necessary, with
no verdict of the logic, and with an attack that has an effect on it for this reason. A step
that the logic refutes has the findings of the logic. -/
def unprovedFindings (walk : Walk) : List Finding :=
  walk.frame.reading.map.steps.filterMap fun step =>
    let isOpen := step.mode == .deductive && !step.isStrict walk.verdicts &&
      !walk.verdicts.invalid.contains step.id
    match (if isOpen then effects walk step else []) with
    | [] => none
    | found =>
      some <| walk.fault "ARG-STRICT-UNPROVED" .note (walk.placeOf step)
        (s!"The text presents the step {step.id} as necessary, and the step has no " ++
         "certificate of its validity. The labelling takes it as defeasible, so " ++
         s!"{joined found} {if found.length == 1 then "has" else "have"} an effect on it.")
        [("step", .text step.id)] (walk.annotators (walk.markerOf step).toList)

/-- The findings of the checks of the support of the steps. -/
def supportFindings (walk : Walk) : List Finding :=
  questionFindings walk ++ thinFindings walk ++ wordFindings walk ++ unprovedFindings walk

/-- The labels of the steps of the reading of a walk, in the order of the steps: the id of a
step, its label under the attacks of the map, and its label with the critical questions that
the reader raises. -/
def labelsOf (walk : Walk) : List (String × Arg.Label × Arg.Label) :=
  let map := walk.frame.reading.map
  ((map.labels walk.verdicts).zip (map.labelsWithQuestions walk.verdicts)).map
    fun ((step, label), (_, second)) => (step, label, second)

end Baroco.State
