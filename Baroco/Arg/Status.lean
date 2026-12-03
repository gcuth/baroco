import Baroco.Arg.Label

/-!
# The status of the propositions of an argument map

A proposition is established for a reader, or it is not (the specification,
section 11.2, the second change):

* a proposition that no step argues for is established if the reader accepts
  it as it is: the caller says so with the function `holds`;
* a proposition that a step argues for is established only if one of these
  steps is `in`, and each premise of that step is established.

So a text that gives an argument for a claim does not get the claim for free
when the argument fails. The established propositions are the smallest set
with these two rules, so the steps of a circle establish nothing.
-/

namespace Baroco.Arg.ArgMap

/-- Does a step establish its conclusion: is it `in` under the labels `labels`, with each
premise among the propositions `known`? -/
def standsOn (labels : List (String × Label)) (known : List String) (step : Step) : Bool :=
  labels.lookup step.id == some .accepted && step.prems.all known.contains

/-- The propositions of the steps of a map that are established under the labels `labels`:
the premises with no argument that hold, and the conclusions of the steps with a premise
that establish them. Each round adds the conclusions that the propositions of the round
before establish, and there are not more such conclusions than steps. -/
def established (map : ArgMap) (labels : List (String × Label)) (holds : String → Bool) :
    List String :=
  let leaves := (map.steps.flatMap (·.prems)).eraseDups.filter fun prop =>
    (map.arguing prop).isEmpty && holds prop
  (List.range map.steps.length).foldl (init := leaves) fun known _ =>
    known ++ ((map.steps.filter fun step =>
      !step.prems.isEmpty && !known.contains step.concl && standsOn labels known step).map
        (·.concl)).eraseDups

end Baroco.Arg.ArgMap
