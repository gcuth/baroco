import Baroco.Arg.Attack

/-!
# Step labels

A labelling says which steps of a map stand. It is the grounded labelling of Dung (1995), in
the formulation of Caminada (2006), applied to the arguments that the steps make:

* a step is `in` if every step that attacks it is `out` and, for each premise that the text
  argues for, some step arguing for that premise is `in`. So a step with no attacker and no
  such premise is `in`;
* a step is `out` if some step that attacks it is `in`, or if every step that argues for one
  of its premises is `out`;
* every other step is `undecided`. Two steps that attack each other, with no other attacker,
  are undecided; so are the steps of a cycle in which each step needs another.

A step that the logic refutes is `out` before labelling starts.

There are two labellings. The first uses only the attacks of the map: what the text itself
provides. The second adds one attacker for each critical question that the reader raises.
That attacker has no attacker of its own, so it is `in`, and the step of the question is
`out`, together with every step that needs it.

The labelling is the least fixed point of a single round. A round either decides at least one
node or changes nothing, and in the second case no later round changes a label either. So as
many rounds as there are nodes reach the fixed point, and the kernel can evaluate it.

This module ports the labellings of `LangLib/World/Rules.lean` of StoryLangLib (commit
`47f8343`, MIT licence; the notice is in `LICENSES/StoryLangLib.txt`). The source passes each
attack on a step on to the steps that it builds on that step. Here the premise rule does that
work, so that a premise with two arguments stands as long as one of them stands.
-/

namespace Baroco.Arg

/-- The label of a step. -/
inductive Label where
  /-- Every attacker of the step is out, and every premise that the text argues for has an
  argument that is in. Its wire name is `in`. -/
  | accepted
  /-- Some attacker of the step is in, every argument for one of its premises is out, or the
  logic refutes the step. -/
  | out
  /-- The attacks and arguments leave the step open. -/
  | undecided
  deriving DecidableEq, Repr

/-- Wire name of a label. -/
def Label.name : Label → String
  | .accepted => "in"
  | .out => "out"
  | .undecided => "undecided"

/-- A node in a labelling: a step, or a critical question that a reader raises about a
step. -/
inductive Node where
  /-- A step, by its id. -/
  | step (id : String)
  /-- Critical question number `number` of the step `step`. -/
  | question (step : String) (number : Nat)
  deriving DecidableEq, Repr

/-- Input to a labelling: the nodes, the attacks between them, the arguments each node needs,
and the nodes that are out from the start. -/
structure Framework where
  /-- The nodes. -/
  nodes : List Node
  /-- Attacks, as pairs of attacker and target. -/
  attacks : List (Node × Node)
  /-- Arguments that a node needs, as pairs of the node and a list of nodes of which at least
  one must be in. A node can appear in more than one pair. -/
  needs : List (Node × List Node)
  /-- Nodes that are out from the start. -/
  refuted : List Node

/-- Label of a node in a labelling. A node that the labelling does not contain is
undecided. -/
private def labelOf (labels : List (Node × Label)) (node : Node) : Label :=
  (labels.lookup node).getD .undecided

/-- Runs one round of the labelling: relabels each undecided node from the labels of the
previous round, and keeps every decided label. -/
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

/-- The grounded labelling of a framework. Refuted nodes start `out`, all others
`undecided`. -/
def grounded (framework : Framework) : List (Node × Label) :=
  (List.range (framework.nodes.length + 1)).foldl (fun labels _ => round framework labels)
    (framework.nodes.map fun node =>
      (node, if framework.refuted.contains node then .out else .undecided))

namespace ArgMap

/-- Builds the framework of a map, with each of `questions` (pairs of step id and question
number) as an extra node that attacks its step. -/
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

/-- Label of each step in a labelling, in step order. -/
private def stepLabels (map : ArgMap) (found : List (Node × Label)) : List (String × Label) :=
  map.steps.map fun step => (step.id, labelOf found (.step step.id))

/-- Label of each step under the attacks of the map, in step order. -/
def labels (map : ArgMap) (verdicts : Verdicts := {}) : List (String × Label) :=
  stepLabels map (grounded (framework map verdicts []))

/-- Label of each step under the attacks of the map and the critical questions that the
reader raises, in step order. -/
def labelsWithQuestions (map : ArgMap) (verdicts : Verdicts := {}) : List (String × Label) :=
  stepLabels map (grounded (framework map verdicts (map.questionPairs verdicts)))

end ArgMap

/-- Renders step labels as part of a sentence that names only the steps that are not `in`, as
in `s2 out, s4 undecided; each other step is in`. -/
def labelText (labels : List (String × Label)) : String :=
  let named := (labels.filter (·.2 != .accepted)).map fun (step, label) =>
    s!"{step} {label.name}"
  if named.isEmpty then "each step is in"
  else ", ".intercalate named ++
    (if named.length == labels.length then "" else "; each other step is in")

end Baroco.Arg
