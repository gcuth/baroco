import Baroco.Arg.Label

/-!
# Tests for `Baroco.Arg.Attack` and `Baroco.Arg.Label`
-/

namespace BarocoTest.Arg.Label

open Baroco.Arg
open Baroco.Read (Mode)

/-- A defeasible step that the text does not signal. -/
def step (id : String) (prems : List String) (concl : String) : Step :=
  { id, prems, concl, mode := .defeasible, marker := none, ctx := .root }

/-- An attack. -/
def attack (src tgt : String) (how : How := .rebut) (on : Option String := none) : Attack :=
  { id := s!"{src}-{tgt}", src, tgt, how, on }

/-- The names of the labels of a list of steps. -/
def names (labels : List (String × Label)) : List (String × String) :=
  labels.map fun (step, label) => (step, label.name)

/-! ## The example of the source

A proof of a system is a reason to trust the system (`r0`, a position of an opponent). A
counterexample undercuts this step (`r1`), and a general claim rests on the counterexample
(`r2`). The reader asks if one example is enough: the third question of the scheme. -/

/-- The map of the example. -/
def toy : ArgMap :=
  { steps := [{ step "r0" ["proofOk"] "trusted" with scheme := some .cause },
              { step "r1" ["spectre"] "modelWrong" with scheme := some .counterexample },
              { step "r2" ["modelWrong"] "scienceNeeded" with
                scheme := some .example, raised := [3] }]
    attacks := [attack "r1" "r0" .undercut] }

-- The undercutter is in, so the step from the proof to the trust is out.
#guard names toy.labels = [("r0", "out"), ("r1", "in"), ("r2", "in")]
-- The question "Are there enough examples?" takes the general claim out.
#guard names toy.labelsWithQuestions = [("r0", "out"), ("r1", "in"), ("r2", "out")]
#guard (toy.steps.getD 2 (step "x" [] "y")).question? 3 =
  some ("Are there enough examples?", .undercut)
#guard (toy.steps.getD 2 (step "x" [] "y")).question? 0 = none &&
  (toy.steps.getD 2 (step "x" [] "y")).question? 6 = none &&
  (step "x" [] "y").question? 1 = none

/-! ## The arguments that a step needs -/

/-- A chain of three steps, two other steps and, with `second`, a step with a second
argument for the conclusion of the first step of the chain. -/
def chain (second : Bool) (attacks : List Attack := []) : ArgMap :=
  { steps := [step "a" ["P"] "Q", step "b" ["Q"] "R", step "c" ["R", "S"] "T",
              step "x" ["N"] "M", step "y" ["V"] "W"] ++
             (if second then [step "d" ["U"] "Q"] else [])
    attacks }

-- A step needs an argument for each premise that the map argues for.
#guard (chain false).needs = [("b", ["a"]), ("c", ["b"])]
-- A premise with two arguments needs one of them.
#guard ((chain true).arguing "Q").map (·.id) = ["a", "d"]
#guard (chain true).needs = [("b", ["a", "d"]), ("c", ["b"])]
-- A premise that a step names two times is one premise.
#guard ({ steps := [step "a" ["P"] "Q", step "b" ["Q", "Q"] "R"] } : ArgMap).needs =
  [("b", ["a"])]
-- A step with no premise is a position: it is no argument for its conclusion.
#guard ({ steps := [step "o" [] "Q", step "b" ["Q"] "R"] } : ArgMap).needs = []
-- An attack that names a step that the map does not have has no effect.
#guard (chain false [attack "x" "a", attack "x" "z", attack "z" "a"]).attackPairs {} =
  [("x", "a")]

/-! ## The labelling -/

/-- A map with the steps `a` and `b`, and the attacks `attacks`. -/
def two (attacks : List Attack) (mode : Mode := .defeasible) : ArgMap :=
  { steps := [{ step "a" ["P"] "Q" with mode }, step "b" ["R"] "S"], attacks }

-- A step with no attacker is in. A step with an attacker that is in is out.
#guard names (two []).labels = [("a", "in"), ("b", "in")]
#guard names (two [attack "b" "a"]).labels = [("a", "out"), ("b", "in")]
-- Two steps that attack each other are undecided, and a step that attacks itself too.
#guard names (two [attack "a" "b", attack "b" "a"]).labels =
  [("a", "undecided"), ("b", "undecided")]
#guard names (two [attack "a" "a"]).labels = [("a", "undecided"), ("b", "in")]
-- A step that defends another step puts it in again: `c` attacks `b`, which attacks `a`.
#guard names ({ steps := [step "a" ["P"] "Q", step "b" ["R"] "S", step "c" ["T"] "U"]
                attacks := [attack "b" "a", attack "c" "b"] } : ArgMap).labels =
  [("a", "in"), ("b", "out"), ("c", "in")]
-- An attack on a step takes out each step that needs it.
#guard names (chain false [attack "x" "b" .undercut]).labels =
  [("a", "in"), ("b", "out"), ("c", "out"), ("x", "in"), ("y", "in")]
-- A step that needs a step that is out attacks nothing: `c` attacks `y`, and `x` takes out
-- the step `a` under it.
#guard names (chain false [attack "c" "y"]).labels =
  [("a", "in"), ("b", "in"), ("c", "in"), ("x", "in"), ("y", "out")]
#guard names (chain false [attack "c" "y", attack "x" "a"]).labels =
  [("a", "out"), ("b", "out"), ("c", "out"), ("x", "in"), ("y", "in")]
-- A premise with two arguments stands while one of them stands.
#guard names (chain true [attack "x" "a"]).labels =
  [("a", "out"), ("b", "in"), ("c", "in"), ("x", "in"), ("y", "in"), ("d", "in")]
#guard names (chain true [attack "x" "a", attack "y" "d"]).labels =
  [("a", "out"), ("b", "out"), ("c", "out"), ("x", "in"), ("y", "in"), ("d", "out")]
-- With one argument out and the other one undecided, the step is undecided.
#guard names (chain true [attack "x" "a", attack "y" "d", attack "d" "y"]).labels =
  [("a", "out"), ("b", "undecided"), ("c", "undecided"), ("x", "in"), ("y", "undecided"),
   ("d", "undecided")]

/-! ## A circle of steps -/

/-- Two steps that need each other, a step that needs one of them and, with `ground`, a
second argument for a proposition of the circle. -/
def circle (ground : Bool) : ArgMap :=
  { steps := [step "a" ["P"] "Q", step "b" ["Q"] "P", step "c" ["Q"] "R"] ++
             (if ground then [step "d" ["U"] "P"] else []) }

-- The steps of a circle are undecided, and so is a step that needs one of them: a circle
-- gives no argument.
#guard names (circle false).labels = [("a", "undecided"), ("b", "undecided"), ("c", "undecided")]
-- An argument from outside for a proposition of the circle puts each step in.
#guard names (circle true).labels = [("a", "in"), ("b", "in"), ("c", "in"), ("d", "in")]
-- A step that has its conclusion as a premise is a circle of one step.
#guard names ({ steps := [step "a" ["P"] "P"] } : ArgMap).labels = [("a", "undecided")]

/-! ## Steps that the text presents as necessary -/

-- A step is strict if the text presents it as necessary and it has a certificate. With no
-- certificate, a rebuttal takes it out as each other step: the word of the text does not
-- make a step valid.
#guard !(step "a" [] "Q").isStrict { valid := ["a"] }
#guard ({ step "a" [] "Q" with mode := .deductive } : Step).isStrict { valid := ["a"] }
#guard !({ step "a" [] "Q" with mode := .deductive } : Step).isStrict {}
#guard names ((two [attack "b" "a"] .deductive).labels) = [("a", "out"), ("b", "in")]
-- An attack that rebuts or undercuts has no effect on a strict step. An attack on a premise
-- has one.
#guard names ((two [attack "b" "a"] .deductive).labels { valid := ["a"] }) =
  [("a", "in"), ("b", "in")]
#guard names ((two [attack "b" "a" .undercut] .deductive).labels { valid := ["a"] }) =
  [("a", "in"), ("b", "in")]
#guard names ((two [attack "b" "a" .undermine (some "P")] .deductive).labels { valid := ["a"] }) =
  [("a", "out"), ("b", "in")]
-- A step that the logic refutes is out from the start, so its attack has no effect.
#guard names ((two [attack "a" "b"] .deductive).labels { invalid := ["a"] }) =
  [("a", "out"), ("b", "in")]
-- A step that needs a refuted step is out too, if it is valid or not.
#guard names ((chain false).labels { invalid := ["a"], valid := ["b"] }) =
  [("a", "out"), ("b", "out"), ("c", "out"), ("x", "in"), ("y", "in")]

/-! ## The questions of a reader -/

/-- A step from what an expert said, with the questions `raised`. -/
def asked (raised : List Nat) (mode : Mode := .defeasible) : ArgMap :=
  { steps := [{ step "a" ["E", "S"] "Q" with scheme := some .expert, raised, mode },
              step "b" ["Q"] "R"] }

-- A question that the reader raises takes out its step, and each step that needs it. The
-- labelling with the attacks of the map only does not read the questions.
#guard names (asked [2]).labels = [("a", "in"), ("b", "in")]
#guard names (asked [2]).labelsWithQuestions = [("a", "out"), ("b", "out")]
#guard names (asked []).labelsWithQuestions = [("a", "in"), ("b", "in")]
-- A number of no question has no effect, and a question two times is one question.
#guard names (asked [9]).labelsWithQuestions = [("a", "in"), ("b", "in")]
#guard (asked [2, 9, 2, 5]).questionPairs {} = [("a", 2), ("a", 5)]
-- For a strict step, only a question about a premise has an effect: the first question of
-- the scheme asks if the source is an expert, and the second one asks about the inference.
#guard (asked [1, 2] .deductive).questionPairs { valid := ["a"] } = [("a", 1)]
#guard names ((asked [2] .deductive).labelsWithQuestions { valid := ["a"] }) =
  [("a", "in"), ("b", "in")]
#guard names ((asked [1] .deductive).labelsWithQuestions { valid := ["a"] }) =
  [("a", "out"), ("b", "out")]
-- A question about a step of an opponent puts the step that it attacks in again.
#guard names ({ steps := [step "s" ["P"] "Q",
                          { step "o" ["E"] "N" with scheme := some .expert, raised := [4] }]
                attacks := [attack "o" "s"] } : ArgMap).labelsWithQuestions =
  [("s", "in"), ("o", "out")]
#guard Label.accepted.name = "in" && Label.out.name = "out" && Label.undecided.name = "undecided"

/-! ## The kernel evaluates the labellings -/

example : toy.labels.map (·.2) = [.out, .accepted, .accepted] := by decide +kernel
example : toy.labelsWithQuestions.map (·.2) = [.out, .accepted, .out] := by decide +kernel
example : (circle false).labels.map (·.2) = [.undecided, .undecided, .undecided] := by
  decide +kernel

end BarocoTest.Arg.Label
