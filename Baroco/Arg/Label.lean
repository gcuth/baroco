import Baroco.Arg.Attack

/-!
# The labels of the steps of an argument map

A labelling says which steps of a map stand (the specification, section
11.2). It is the grounded labelling of Dung (1995) in the form of Caminada
(2006), for the arguments that the steps make:

* a step is `in` if each step that attacks it is `out`, and if for each of
  its premises that the text argues for, a step that argues for the premise
  is `in`. So a step with no attacker and with no such premise is `in`;
* a step is `out` if a step that attacks it is `in`, or if each step that
  argues for one of its premises is `out`;
* each other step is `undecided`. Two steps that attack each other, with no
  other attacker, are undecided. So are the steps of a circle, where each
  step needs another step of the circle.

A step that the logic refutes is `out` before the labelling starts (the
first change of the specification, section 11.2).

There are two labellings. The first one has the attacks of the map: what
the text itself gives. The second one has one attacker more for each
critical question that the reader raises: this attacker has no attacker, so
it is `in`, and the step of the question is `out` with each step that needs
it.

The labelling is the least fixed point of one round. A round decides one
node at least, or it changes nothing and no later round changes a label. So
the labelling is there after as many rounds as there are nodes, and the
kernel can evaluate it.

This module is a port of the labellings of `LangLib/World/Rules.lean` of
StoryLangLib (commit `47f8343`, MIT licence; the notice is in
`LICENSES/StoryLangLib.txt`). The source gives each attack on a step to the
steps that it builds on that step. Here the rule of the premises does this
work, so that a premise with two arguments stands while one of them stands.
-/

namespace Baroco.Arg

/-- The label of a step. -/
inductive Label where
  /-- Each attacker of the step is out, and each premise that the text argues for has an
  argument that is in. -/
  | accepted
  /-- An attacker of the step is in, each argument for one of its premises is out, or the
  logic refutes the step. -/
  | out
  /-- The attacks and the arguments do not decide. -/
  | undecided
  deriving DecidableEq, Repr

/-- The name of a label on the wire. -/
def Label.name : Label → String
  | .accepted => "in"
  | .out => "out"
  | .undecided => "undecided"

/-- A node of a labelling: a step, or a critical question that a reader raises about a
step. -/
inductive Node where
  /-- A step, by its id. -/
  | step (id : String)
  /-- The critical question with the number `number` of the step `step`. -/
  | question (step : String) (number : Nat)
  deriving DecidableEq, Repr

/-- What a labelling reads: the nodes, the attacks between them, the arguments that a node
needs, and the nodes that are out from the start. -/
structure Framework where
  /-- The nodes. -/
  nodes : List Node
  /-- The attacks: each the node that attacks and its target. -/
  attacks : List (Node × Node)
  /-- The arguments that a node needs: the node, and the nodes of which one must be in. A
  node can have more than one such item. -/
  needs : List (Node × List Node)
  /-- The nodes that are out from the start. -/
  refuted : List Node

/-- The label of a node in a labelling. A node that the labelling does not have is
undecided. -/
private def labelOf (labels : List (Node × Label)) (node : Node) : Label :=
  (labels.lookup node).getD .undecided

/-- One round of the labelling: the label of each undecided node, from the labels of the
round before. -/
private def round (framework : Framework) (labels : List (Node × Label)) :
    List (Node × Label) :=
  labels.map fun (node, label) =>
    if label != .undecided then (node, label) else
      let attackers := (framework.attacks.filter (·.2 == node)).map (·.1)
      let needed := (framework.needs.filter (·.1 == node)).map (·.2)
      if attackers.all (labelOf labels · == .out) &&
          needed.all (·.any (labelOf labels · == .accepted)) then (node, .accepted)
      else if attackers.any (labelOf labels · == .accepted) ||
          needed.any (·.all (labelOf labels · == .out)) then (node, .out)
      else (node, .undecided)

/-- The grounded labelling of a framework. -/
def grounded (framework : Framework) : List (Node × Label) :=
  (List.range (framework.nodes.length + 1)).foldl (fun labels _ => round framework labels)
    (framework.nodes.map fun node =>
      (node, if framework.refuted.contains node then .out else .undecided))

namespace ArgMap

/-- The framework of a map with the critical questions `questions`, each as its step and its
number. -/
private def framework (map : ArgMap) (verdicts : Verdicts) (questions : List (String × Nat)) :
    Framework where
  nodes := map.steps.map (Node.step ·.id) ++
    questions.map fun (step, number) => Node.question step number
  attacks :=
    ((map.attackPairs verdicts).map fun (source, target) =>
      (Node.step source, Node.step target)) ++
    questions.map fun (step, number) => (Node.question step number, Node.step step)
  needs := map.needs.map fun (step, steps) => (Node.step step, steps.map Node.step)
  refuted := verdicts.invalid.map Node.step

/-- The label of each step of a labelling, in the order of the steps. -/
private def stepLabels (map : ArgMap) (found : List (Node × Label)) : List (String × Label) :=
  map.steps.map fun step => (step.id, labelOf found (.step step.id))

/-- The label of each step under the attacks of the map, in the order of the steps. -/
def labels (map : ArgMap) (verdicts : Verdicts := {}) : List (String × Label) :=
  stepLabels map (grounded (framework map verdicts []))

/-- The label of each step under the attacks of the map and the critical questions that the
reader raises, in the order of the steps. -/
def labelsWithQuestions (map : ArgMap) (verdicts : Verdicts := {}) : List (String × Label) :=
  stepLabels map (grounded (framework map verdicts (map.questionPairs verdicts)))

end ArgMap

/-- The labels of some steps as a part of a sentence: each step that is not `in` with its
label, as in `s2 out, s4 undecided; each other step is in`. -/
def labelText (labels : List (String × Label)) : String :=
  let named := (labels.filter (·.2 != .accepted)).map fun (step, label) =>
    s!"{step} {label.name}"
  if named.isEmpty then "each step is in"
  else ", ".intercalate named ++
    (if named.length == labels.length then "" else "; each other step is in")

end Baroco.Arg
