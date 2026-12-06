import Baroco.Arg.Map

/-!
# Attacks in an argument map

An attack in a map says that one step attacks another. A critical question that the reader
raises is also an attack: one by a sceptical reader on the step the question is about. This
module works out, after ASPIC+, which attacks take effect and which arguments a step needs:

* A step is strict if the text presents its conclusion as necessary and the step has a
  certificate of validity. Attacks that rebut or undercut have no effect on a strict step. A
  step without a certificate is defeasible as far as attacks go, whatever the text says: a
  text does not make a step valid by writing `therefore`.
* A step needs an argument for each premise that the text argues for, so an attack on a step
  is also an attack on the steps that the map builds on it. A premise with two arguments needs
  only one of them: it does not fall with the other.

The verdicts come from tier T4 (`Baroco/Validity/`): a step with the verdict `valid` has a
certificate, and a step with a countermodel is refuted. A step that lacks a form for one of
its propositions, or that is still waiting for a proof, has no verdict.

This module ports the attack relation of `LangLib/World/Rules.lean` of StoryLangLib (commit
`47f8343`, MIT licence; the notice is in `LICENSES/StoryLangLib.txt`), with one change. The
source builds a step on the first step that concludes one of its premises; here a step needs
any one of the arguments for a premise, whatever their order.
-/

namespace Baroco.Arg

/-- Logic verdicts for the steps that the text presents as necessary. -/
structure Verdicts where
  /-- Ids of the steps with a certificate of validity. -/
  valid : List String := []
  /-- Ids of the steps that the logic refutes. -/
  invalid : List String := []
  deriving DecidableEq, Repr

/-- Whether a step is strict: the text presents its conclusion as necessary, and the step has
a certificate of validity. -/
def Step.isStrict (step : Step) (verdicts : Verdicts) : Bool :=
  step.mode == .deductive && verdicts.valid.contains step.id

namespace ArgMap

/-- Arguments that the steps of a map need, as pairs of a step id and the ids of the steps that
argue for one of its premises. There is one pair for each distinct premise of a step that the
map argues for. -/
def needs (map : ArgMap) : List (String × List String) :=
  map.steps.flatMap fun step =>
    step.prems.eraseDups.filterMap fun prop =>
      match map.arguing prop with
      | [] => none
      | steps => some (step.id, steps.map (·.id))

/-- Attacks of the map that take effect, as pairs of attacker id and target id. An attack that
rebuts or undercuts a strict step has no effect, and neither has an attack that names a step
the map does not contain. -/
def attackPairs (map : ArgMap) (verdicts : Verdicts) : List (String × String) :=
  map.attacks.filterMap fun attack =>
    match map.step? attack.src, map.step? attack.tgt with
    | some _, some target =>
      if attack.how != .undermine && target.isStrict verdicts then none
      else some (attack.src, target.id)
    | _, _ => none

/-- Raised critical questions that take effect, as pairs of step id and question number. A
question that attacks the conclusion or the inference of a strict step has no effect, and
neither has a number that matches no question of the scheme. A number raised twice counts
once. -/
def questionPairs (map : ArgMap) (verdicts : Verdicts) : List (String × Nat) :=
  map.steps.flatMap fun step =>
    step.raised.eraseDups.filterMap fun number =>
      match step.question? number with
      | some (_, how) =>
        if how != .undermine && step.isStrict verdicts then none else some (step.id, number)
      | none => none

end ArgMap

end Baroco.Arg
