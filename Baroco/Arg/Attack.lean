import Baroco.Arg.Map

/-!
# The attacks of an argument map

An attack of a map says that one step attacks another step. A critical
question that the reader raises is an attack too, of a sceptical reader on
the step of the question. This module says which attacks have an effect, and
which arguments a step needs, after ASPIC+ (the specification, section 11.2):

* A step is strict if the text presents its conclusion as necessary and the
  step has a certificate of its validity. An attack that rebuts or undercuts
  has no effect on a strict step. A step with no certificate is defeasible
  for the attacks, whatever the text says: a text does not make a step valid
  by the word `therefore`.
* A step needs an argument for each of its premises that the text argues
  for. So an attack on a step is an attack on the steps that the map builds
  on it. A premise with two arguments needs one of them: it does not fall
  with the other one.

The verdicts of the logic are those of tier T4 (`Baroco/Validity/`): a step
with the verdict `valid` has a certificate, and a step with a countermodel is
refuted. A step with no form of one of its propositions, and a step that
waits for a proof, has no verdict.

This module is a port of the attack relation of `LangLib/World/Rules.lean`
of StoryLangLib (commit `47f8343`, MIT licence; the notice is in
`LICENSES/StoryLangLib.txt`), with the first change of the specification,
section 11.2. The source builds a step on the first step that concludes one
of its premises. Here a step needs one of the arguments for a premise,
whatever their order.
-/

namespace Baroco.Arg

/-- The verdicts of the logic for the steps that the text presents as necessary. -/
structure Verdicts where
  /-- The steps with a certificate of their validity, each by its id. -/
  valid : List String := []
  /-- The steps that the logic refutes, each by its id. -/
  invalid : List String := []
  deriving DecidableEq, Repr

/-- Is a step strict: does the text present its conclusion as necessary, and has the step a
certificate of its validity? -/
def Step.isStrict (step : Step) (verdicts : Verdicts) : Bool :=
  step.mode == .deductive && verdicts.valid.contains step.id

namespace ArgMap

/-- The arguments that the steps of a map need: a step, and the steps that argue for one of
its premises. There is one item for each premise of a step that the map argues for. -/
def needs (map : ArgMap) : List (String × List String) :=
  map.steps.flatMap fun step =>
    step.prems.eraseDups.filterMap fun prop =>
      match map.arguing prop with
      | [] => none
      | steps => some (step.id, steps.map (·.id))

/-- The attacks of the map that have an effect, each as the step that attacks and its
target. An attack that rebuts or undercuts has no effect on a strict step, and an attack
that names a step that the map does not have has no effect. -/
def attackPairs (map : ArgMap) (verdicts : Verdicts) : List (String × String) :=
  map.attacks.filterMap fun attack =>
    match map.step? attack.src, map.step? attack.tgt with
    | some _, some target =>
      if attack.how != .undermine && target.isStrict verdicts then none
      else some (attack.src, target.id)
    | _, _ => none

/-- The critical questions that a reader raises and that have an effect, each as its step
and its number. A question that brings an attack on the conclusion or on the inference has
no effect on a strict step, and a number that is no number of a question of the scheme has
no effect. -/
def questionPairs (map : ArgMap) (verdicts : Verdicts) : List (String × Nat) :=
  map.steps.flatMap fun step =>
    step.raised.eraseDups.filterMap fun number =>
      match step.question? number with
      | some (_, how) =>
        if how != .undermine && step.isStrict verdicts then none else some (step.id, number)
      | none => none

end ArgMap

end Baroco.Arg
