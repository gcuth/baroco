import Baroco.Arg.Label

/-!
# Proposition status

A proposition is either established for a reader or not:

* a proposition that no step argues for is established if the reader accepts it as it
  stands; the caller decides this with the function `holds`;
* a proposition that some step argues for is established only if one of those steps is `in`
  and every premise of that step is established.

So a text that argues for a claim does not get the claim for free when the argument fails.
The established propositions are the smallest set closed under both rules, so the steps of a
cycle establish nothing.
-/

namespace Baroco.Arg.ArgMap

/-- Whether a step establishes its conclusion: it is `in` under `labels`, and every premise is
in `known`. -/
def standsOn (labels : List (String × Label)) (known : List String) (step : Step) : Bool :=
  labels.lookup step.id == some .accepted && step.prems.all known.contains

/-- Propositions of the steps of a map that are established under `labels`: the unargued
premises that hold, and the conclusions of the steps (with at least one premise) that stand
on them. Each round adds the conclusions that the previous round establishes. There are at
most as many such conclusions as steps, so that many rounds reach the fixed point. -/
def established (map : ArgMap) (labels : List (String × Label)) (holds : String → Bool) :
    List String :=
  let leaves := (map.steps.flatMap (·.prems)).eraseDups.filter fun prop =>
    (map.arguing prop).isEmpty && holds prop
  (List.range map.steps.length).foldl (init := leaves) fun known _ =>
    known ++ ((map.steps.filter fun step =>
      !step.prems.isEmpty && !known.contains step.concl && standsOn labels known step).map
        (·.concl)).eraseDups

end Baroco.Arg.ArgMap
