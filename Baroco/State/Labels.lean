import Baroco.Arg.Label
import Baroco.State.Schemes

/-!
# Step-support checks

These checks assess how well the steps of the argument map stand:

* `ARG-CQ`, a warning: the reader raises a critical question of a step's scheme, and the text
  leaves it open.
* `ARG-THIN`, a warning: a step has thin support. It goes from one or two examples to a
  general claim, or one of its premises is only promised: the text says that it will show the
  premise, but uses the premise now.
* `ARG-BARE`, a note: a step rests on the author's word alone. No leaf under it has a source,
  an example or a definition, and none is an example, common knowledge or a supposition.
* `ARG-STRICT-UNPROVED`, a note: the text presents a step as necessary, the step has no
  certificate of validity, and an attack on its conclusion or its inference takes effect on
  it. A step with a certificate is strict, and such attacks have no effect on it
  (`Baroco/Arg/Attack.lean`). A step with no attack of this kind gets no finding, because the
  labelling treats it just like a strict step.

`ARG-CQ`, `ARG-THIN` and `ARG-BARE` look only at the author's steps: a weak point in an
opponent's position is not a fault of the text. `ARG-THIN` and `ARG-BARE` also look only at
steps with at least one premise that the text presents as defeasible. A step that the text
presents as necessary is only as good as its premises: the claim checks examine those premises,
and the logic examines its form. `ARG-STRICT-UNPROVED` looks only at steps that the text
presents as necessary, the opponents' steps included.

A leaf under a step is a proposition that the step rests on and that no step argues for
(`Baroco.Arg.ArgMap.leaves`). A leaf is the author's word if only the author holds it in the
text, always on the ground `bare`. A leaf that no unit expresses is the author's word too,
because the text gives nothing for it. A supposition is not the author's word, because a step
under a supposition rests on the supposition. Nor is the view of another holder, and a leaf
that a unit gives as an example (the force `exemplify`) is evidence of its own kind.

Each argument gets at most one `ARG-BARE` finding, for its last step: a step whose conclusion
is not a premise of another step that rests on the author's word alone. The steps of a cycle
have no last step, and their labels already show that they do not stand.

The result of the tier contains the labels of the steps: the label of each step under the
attacks of the map, and its label once the reader's critical questions are added
(`Baroco/Arg/Label.lean`).
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Read
open Baroco.Report

namespace Walk

/-- Whether the support checks examine a step: a step of the author, with at least one premise,
that the text presents as defeasible. -/
def weighs (walk : Walk) (step : Arg.Step) : Bool :=
  step.mode == .defeasible && !step.prems.isEmpty && !walk.isOpposed step

/-- Whether a proposition rests on the author's word alone: every commitment to it is the
author's, on the ground `bare`, and no unit gives it as an example. This also holds when
there is no commitment to it at all. -/
def isWord (walk : Walk) (prop : String) : Bool :=
  !(walk.stating prop).any (·.force == .exemplify) &&
    walk.last.commits.all fun commit =>
      !(commit.polarity && commit.prop == prop) ||
        (commit.holder == .author && commit.ground == .bare)

/-- Whether a step that the support checks examine rests on the author's word alone: every
leaf under it is the author's word. -/
def isBare (walk : Walk) (step : Arg.Step) : Bool :=
  walk.weighs step && (walk.frame.reading.map.leaves step).all walk.isWord

end Walk

/-- Findings of `ARG-CQ`: a critical question that the reader raises about a step of the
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

/-- Reasons why the support of a step is thin, as parts of a sentence: the step goes from one
or two examples to a general claim, or a premise with no argument is one that the text only
promises to show. -/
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

/-- Findings of `ARG-THIN`: a step with thin support. -/
def thinFindings (walk : Walk) : List Finding :=
  (walk.frame.reading.map.steps.filter walk.weighs).filterMap fun step =>
    match thinReasons walk step with
    | [] => none
    | reasons =>
      some <| walk.fault "ARG-THIN" .warn (walk.placeOf step)
        s!"The step {step.id} has thin support: {"; ".intercalate reasons}."
        [("step", .text step.id)] (walk.annotators (walk.markerOf step).toList)

/-- Findings of `ARG-BARE`: the last step of an argument that rests on the author's word
alone. -/
def wordFindings (walk : Walk) : List Finding :=
  let bare := walk.frame.reading.map.steps.filter walk.isBare
  (bare.filter fun step => !bare.any (·.prems.contains step.concl)).map fun step =>
    walk.fault "ARG-BARE" .note (walk.placeOf step)
      (s!"The step {step.id} rests on the word of the author only: no premise under it has " ++
       "a source, an example or a definition, and none is an example, common knowledge or " ++
       "a supposition.")
      [("step", .text step.id)] (walk.annotators (walk.markerOf step).toList)

/-- Attacks that take effect on a step only because it has no certificate, as parts of a
sentence: the attacks of the map that rebut or undercut it, and the reader's critical
questions that bring such an attack. -/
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

/-- Findings of `ARG-STRICT-UNPROVED`: a step that the text presents as necessary and that has
no logic verdict, with an attack that takes effect on it for that reason. A step that the
logic refutes gets the findings of the logic instead. -/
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

/-- Findings of all step-support checks. -/
def supportFindings (walk : Walk) : List Finding :=
  questionFindings walk ++ thinFindings walk ++ wordFindings walk ++ unprovedFindings walk

/-- Labels of the steps of the walk's reading, in step order: each step id with its label
under the attacks of the map, and its label once the reader's critical questions are
added. -/
def labelsOf (walk : Walk) : List (String × Arg.Label × Arg.Label) :=
  let map := walk.frame.reading.map
  ((map.labels walk.verdicts).zip (map.labelsWithQuestions walk.verdicts)).map
    fun ((step, label), (_, second)) => (step, label, second)

end Baroco.State
