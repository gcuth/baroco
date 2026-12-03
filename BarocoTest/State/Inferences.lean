import Baroco.State.Check
import BarocoTest.State.Step

/-!
# Tests for `Baroco.State.Inferences`
-/

namespace BarocoTest.State.Inferences

open Baroco
open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report
open Baroco.State
open BarocoTest.State.Step (unit reader step worked obligation)

/-- The document of the tests: the text of the worked example of the specification. Its
sentences are the words 0 to 6, 6 to 15, 15 to 27 and 27 to 34. -/
def doc : Doc :=
  Doc.of (segment ("Every event has a cause. So there is something that caused every event. " ++
    "If something caused every event, it existed before anything else. Therefore something " ++
    "existed before anything else.").toList) { classes := [] }

/-- The obligations of the two connectives that signal a step. -/
def obligations : List Obligation :=
  [obligation .conn 6 7 (.trigger "so"), obligation .conn 27 28 (.trigger "therefore")]

/-- The reading of the worked example with the answers to its two connectives. -/
def marked : Reading :=
  { worked with
    answers := [(⟨⟨1⟩, .conn, 6⟩, .given (.inference ["u1"] "u2" .deductive)),
                (⟨⟨1⟩, .conn, 27⟩, .given (.inference ["u2", "u3"] "u4" .deductive))] }

/-- The walk of a reader through a reading. -/
def walk (subject : Reading) : Walk :=
  Walk.of doc
    { profile := { name := "sceptic", grounds := ["bare"] }, reading := subject, obligations
      order := doc.blocks.map (·.id) }

/-- A finding as its check, its severity, its words and its evidence. -/
def shown (finding : Finding) : String × String × String × List (String × Datum) :=
  (finding.check, finding.severity.toString,
   ((finding.place.map fun found => s!"{found.span.start}-{found.span.stop}").getD ""),
   finding.evidence)

/-- The reading of the worked example with the steps `steps` in its map. -/
def withSteps (steps : List Arg.Step) : Reading :=
  { marked with map := { marked.map with steps } }

-- The worked example has a marker for each step, premises for each connective, and each
-- premise before its conclusion.
#guard inferenceFindings (walk marked) = []

/-! ## A step that the text does not signal -/

-- A step with no marker is a note at the unit that draws its conclusion: the last unit that
-- expresses the conclusion.
#guard (inferenceFindings (walk (withSteps
    [step "s1" ["P1"] "C1", { step "s2" ["C1", "P2"] "C2" with marker := some ⟨⟨1⟩, .conn, 27⟩ }]))).map
    shown =
  [("READ-INFER-UNMARKED", "note", "7-14", [("step", .text "s1")])]
#guard (inferenceFindings (walk (withSteps [step "s1" ["P1"] "C1"]))).map (·.message) =
  ["The text does not signal the step s1 from P1 \"P1\" to C1 \"C1\": the step has no marker."]
-- A step with no premise is a position and no inference, so it needs no marker.
#guard inferenceFindings (walk (withSteps [step "o1" [] "C1"])) = []
-- A step whose conclusion no unit expresses is at the first unit of one of its premises, and
-- a step with no unit is a finding about the document as a whole.
#guard ((inferenceFindings (walk (withSteps [step "s1" ["P2", "P1"] "X"]))).map shown) =
  [("READ-INFER-UNMARKED", "note", "0-5", [("step", .text "s1")])]
#guard ((inferenceFindings (walk (withSteps [step "s1" ["Y"] "X"]))).map shown) =
  [("READ-INFER-UNMARKED", "note", "", [("step", .text "s1")])]

/-! ## A connective with no premise -/

-- The reader takes the connective as the sign of an inference and finds no premise: a
-- warning at the connective.
#guard (inferenceFindings (walk
    { marked with
      answers := [(⟨⟨1⟩, .conn, 6⟩, .given (.inference [] "u2" .deductive)),
                  (⟨⟨1⟩, .conn, 27⟩, .given (.inference ["u2", "u3"] "u4" .deductive))] })).map
    shown =
  [("READ-MARK-NOINFER", "warn", "6-7", [("obligation", .text "O:p01:CONN:6")])]
#guard ((inferenceFindings (walk
    { marked with
      answers := [(⟨⟨1⟩, .conn, 6⟩, .given (.inference [] "u2" .deductive))]
      map := {} })).map (·.message)) =
  ["The connective signals an inference to the unit u2, and the reader found no premise of " ++
   "it in the text."]
-- A connective with another relation, and a connective that signals nothing, are no
-- inferences.
#guard inferenceFindings (walk
    { marked with answers := [(⟨⟨1⟩, .conn, 6⟩, .given .unrelated)], map := {} }) = []

/-! ## A premise after its conclusion -/

/-- A reading in which the first step has the proposition `P2` as a second premise: the unit
of this proposition is after the sentence that draws the conclusion `C1`. -/
def late : Reading :=
  withSteps [{ step "s1" ["P1", "P2"] "C1" with marker := some ⟨⟨1⟩, .conn, 6⟩ },
             { step "s2" ["C1", "P2"] "C2" with marker := some ⟨⟨1⟩, .conn, 27⟩ }]

-- The premise is first in the text after the sentence of the conclusion: a note at the unit
-- of the premise.
#guard (inferenceFindings (walk late)).map shown =
  [("READ-PREM-LATE", "note", "15-26", [("step", .text "s1"), ("prop", .text "P2")])]
#guard (inferenceFindings (walk late)).map (·.message) =
  ["The premise P2 \"P2\" of the step s1 is first in the text here, after the unit u2 that " ++
   "draws the conclusion of the step: p01 [7, 14) \"there is something that caused every event\"."]
-- A premise in the sentence of the conclusion is in time: `C, because P` is one move. Here
-- the two units are in the first sentence.
#guard !((inferenceFindings (walk
    { reader, units := [{ unit "u1" 0 2 with props := ["C"] }, { unit "u2" 3 5 with props := ["P"] }]
      map := { steps := [step "s1" ["P"] "C"] } })).map (·.check)).contains "READ-PREM-LATE"
-- A premise that no unit expresses is not in the text, so it is not late.
#guard !((inferenceFindings (walk (withSteps
    [{ step "s1" ["P1", "Y"] "C1" with marker := some ⟨⟨1⟩, .conn, 6⟩ }]))).map (·.check)).contains
  "READ-PREM-LATE"
-- A step with no marker draws its conclusion at the last unit that expresses it: a thesis
-- at the start of a text that the last sentence gives again has its premises in time.
#guard ((inferenceFindings (walk
    { reader
      units := [{ unit "u1" 0 5 with props := ["T"] }, { unit "u2" 7 14 with props := ["P"] },
                { unit "u4" 28 33 with props := ["T"] }]
      map := { steps := [step "s1" ["P"] "T"] } })).map (·.check)) = ["READ-INFER-UNMARKED"]
#guard ((inferenceFindings (walk
    { reader
      units := [{ unit "u1" 0 5 with props := ["T"] }, { unit "u2" 7 14 with props := ["P"] }]
      map := { steps := [step "s1" ["P"] "T"] } })).map (·.check)) =
  ["READ-INFER-UNMARKED", "READ-PREM-LATE"]

/-! ## Each finding -/

#guard (inferenceFindings (walk late)).all fun finding =>
  finding.readers == ["b1"] && !finding.repairs.isEmpty &&
    finding.repairs == repairsOf finding.check
#guard ["READ-INFER-UNMARKED", "READ-MARK-NOINFER", "READ-PREM-LATE"].all fun check =>
  checks.contains check

/-! ## The kernel evaluates the checks -/

example : (inferenceFindings (walk late)).map (·.check) = ["READ-PREM-LATE"] := by decide +kernel

end BarocoTest.State.Inferences
