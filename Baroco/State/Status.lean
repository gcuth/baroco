import Baroco.Arg.Status
import Baroco.State.Claims
import Baroco.State.Labels

/-!
# Thesis check: `ARG-THESIS-OUT`

A text either establishes its thesis for a reader or it does not. The check computes the
status of the propositions of the map (`Baroco/Arg/Status.lean`) twice: under the attacks of
the map, and again with the critical questions that the reader raises.

* A proposition with no argument is established if the profile accepts one of its grounds:
  the ground of a commitment to it by the author or by people in general. A proposition that
  neither of them asserts has no ground.
* A proposition with no argument that the text has inside a supposition holds for the steps
  that use it. A step under the supposition draws on it, and a step outside the supposition
  with a premise from inside it draws the supposition's conclusion: the conditional, or the
  denial of what the text supposes.
* A proposition with an argument is established if some step that argues for it is `in` and
  every premise of that step is established.
* The thesis itself needs more: a supposition is not a ground for it, and a step that argues
  for it counts only in the root context. A text does not establish its thesis under a
  supposition.

A thesis that is not established gets one of three results:

* `out`, an error: the thesis is not established, even when every undecided step is taken as
  `in`. An unanswered attack, a premise with no ground that the profile accepts, or a cycle
  leads to this result.
* `undecided`, a warning: the thesis would be established if every undecided step were taken
  as `in`. The attacks of the map do not settle the matter, for example because two steps
  attack each other.
* `questioned`, a warning: the thesis is established under the attacks of the map, but not
  once the reader's critical questions are added.

The message gives one reason. For `out`, it is a reason that no undecided step can change: the
propositions the thesis rests on, down to the first one with a fault of its own, and that
fault. There is at most one finding per proposition of the thesis
(`Baroco.State.Walk.thesisProps`), placed at the first unit of the author that expresses it.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Read
open Baroco.Report

namespace Walk

/-- Whether the text has a proposition inside a supposition: a unit that supposes, or a unit
in the context of a supposition, expresses it. -/
def isGranted (walk : Walk) (prop : String) : Bool :=
  (walk.stating prop).any fun unit => unit.force == .suppose || unit.ctx != .root

/-- Grounds that the text gives for a proposition: the grounds of the commitments to it by the
author or by people in general, without duplicates. -/
def groundsOf (walk : Walk) (prop : String) : List Ground :=
  ((walk.last.commits.filter fun commit =>
    commit.prop == prop && commit.polarity &&
      (commit.holder == .author || commit.holder == .common)).map (·.ground)).eraseDups

/-- Whether the profile accepts some ground that the text gives for a proposition. -/
def isAccepted (walk : Walk) (prop : String) : Bool :=
  (walk.groundsOf prop).any walk.profile.accepts

/-- Propositions of the steps that are established under the given step labels. A premise
with no argument holds if the text has it inside a supposition, or if the profile accepts one
of its grounds. -/
def establishedUnder (walk : Walk) (labels : List (String × Arg.Label)) : List String :=
  walk.frame.reading.map.established labels fun prop =>
    walk.isGranted prop || walk.isAccepted prop

/-- Whether a proposition is established as the thesis of the text, under the given labels
and with `known` as the established propositions. -/
def establishes (walk : Walk) (labels : List (String × Arg.Label)) (known : List String)
    (prop : String) : Bool :=
  match walk.frame.reading.map.arguing prop with
  | [] => walk.isAccepted prop
  | steps => steps.any fun step => step.ctx == .root && Arg.ArgMap.standsOn labels known step

end Walk

/-- Describes the sort of a ground for a message. -/
private def groundText : Ground → String
  | .background => "what people in general hold"
  | .defined => "a definition"
  | .argued _ => "an argument"
  | .sourced => "a source"
  | .exemplified => "an example"
  | .bare => "the word of the author"
  | .supposed => "a supposition"

/-- Explains why a proposition with no argument is not established. `named` and `ground` are
the phrases that refer to the proposition and to its ground in the sentence. -/
private def leafReason (walk : Walk) (prop named ground : String) : String :=
  match (walk.groundsOf prop).map groundText with
  | [] => s!"the author does not assert {named}"
  | grounds =>
    s!"the profile {walk.profile.name} does not accept {ground}: {joined grounds}"

/-- The next proposition on the path to the fault, for a proposition that `steps` do not
establish. If some of the steps are `in`, it is an unestablished premise of one of them. If
none is `in`, it is a premise that has arguments, none of which is `in`, so that the steps
fall with it rather than through an attack of their own. The search skips the propositions
in `seen`. -/
private def nextOf (walk : Walk) (labels : List (String × Arg.Label)) (known seen : List String)
    (steps : List Arg.Step) : Option String :=
  let isIn (step : Arg.Step) : Bool := labels.lookup step.id == some .accepted
  match steps.filter isIn with
  | [] =>
    (steps.flatMap (·.prems)).find? fun next =>
      !seen.contains next &&
        match walk.frame.reading.map.arguing next with
        | [] => false
        | arguers => !arguers.any isIn
  | live => (live.flatMap (·.prems)).find? fun next => !known.contains next && !seen.contains next

/-- Explains why `steps` do not establish their conclusion when the fault does not lie below
one of their premises: either no step is `in`, or the argument is circular. `named` is the
phrase for the conclusion in the sentence. The reason names the steps that the logic
refutes. -/
private def stepsReason (walk : Walk) (labels : List (String × Arg.Label))
    (steps : List Arg.Step) (named : String) : String :=
  let labelOf (step : Arg.Step) : String := ((labels.lookup step.id).getD .undecided).name
  let isRefuted (step : Arg.Step) : Bool := walk.verdicts.invalid.contains step.id
  if steps.any fun step => labels.lookup step.id == some .accepted then
    s!"the argument for {named} is a circle"
  else match steps with
    | [only] =>
      s!"the only step that concludes {named}, {only.id}, is {labelOf only}" ++
      (if isRefuted only then ": the step is not valid" else "")
    | _ =>
      s!"no step that concludes {named} is in: " ++
        ", ".intercalate (steps.map fun step =>
          s!"{step.id} is {labelOf step}{if isRefuted step then " (not valid)" else ""}")

/-- Explains why a premise is not established: the propositions it rests on, down to the first
one with a fault of its own, and that fault. The search never visits a proposition twice, so
it finishes before the fuel runs out when `fuel` is at least the number of propositions in
the steps. -/
private def descent (walk : Walk) (labels : List (String × Arg.Label)) (known : List String) :
    Nat → List String → String → List String × String
  | 0, _, prop => ([], s!"the argument for {prop} is a circle")
  | fuel + 1, seen, prop =>
    match walk.frame.reading.map.arguing prop with
    | [] => ([], leafReason walk prop prop s!"the ground of {prop}")
    | steps =>
      match nextOf walk labels known (prop :: seen) steps with
      | some next =>
        let (chain, reason) := descent walk labels known fuel (prop :: seen) next
        (next :: chain, reason)
      | none => ([], stepsReason walk labels steps prop)

/-- Explains, as the end of a sentence, why the thesis `prop` is not established under the
given labels. -/
private def thesisReason (walk : Walk) (labels : List (String × Arg.Label))
    (known : List String) (prop : String) : String :=
  let map := walk.frame.reading.map
  match map.arguing prop with
  | [] => leafReason walk prop "it" "its ground"
  | steps =>
    match steps.filter (·.ctx == .root) with
    | [] => "the text argues for it only under a supposition"
    | rooted =>
      match nextOf walk labels known [prop] rooted with
      | none => stepsReason walk labels rooted "it"
      | some next =>
        let fuel := (map.steps.flatMap fun step => step.concl :: step.prems).length
        let (chain, reason) := descent walk labels known fuel [prop] next
        "it rests on " ++
          ", which rests on ".intercalate ((next :: chain).map (propText walk.frame)) ++
          s!", and {reason}"

/-- Findings of `ARG-THESIS-OUT`: a proposition of the thesis that the text does not
establish, either under the attacks of the map or once the reader's critical questions are
added. -/
def thesisOutFindings (walk : Walk) : List Finding :=
  let map := walk.frame.reading.map
  let first := map.labels walk.verdicts
  let second := map.labelsWithQuestions walk.verdicts
  let lenient := first.map fun (step, label) =>
    (step, if label == .undecided then .accepted else label)
  let known := walk.establishedUnder first
  let questioned := walk.establishedUnder second
  let possible := walk.establishedUnder lenient
  walk.thesisProps.eraseDups.filterMap fun prop =>
    let place := ((walk.stating prop).find? (·.holder == .author)).map (·.place)
    let stated := s!"the thesis {propText walk.frame prop} is not established"
    if !walk.establishes first known prop then
      if walk.establishes lenient possible prop then
        some <| walk.fault "ARG-THESIS-OUT" .warn place
          s!"{stated.capitalize}: {thesisReason walk first known prop}."
          [("prop", .text prop), ("status", .text "undecided")]
      else
        some <| walk.fault "ARG-THESIS-OUT" .error place
          s!"{stated.capitalize}: {thesisReason walk lenient possible prop}."
          [("prop", .text prop), ("status", .text "out")]
    else if !walk.establishes second questioned prop then
      some <| walk.fault "ARG-THESIS-OUT" .warn place
        (s!"With the critical questions that the reader raises, {stated}: " ++
         s!"{thesisReason walk second questioned prop}.")
        [("prop", .text prop), ("status", .text "questioned")]
    else none

end Baroco.State
