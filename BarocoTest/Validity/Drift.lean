import Baroco.Validity.Check
import BarocoTest.Validity.Check

/-!
# Tests for `Baroco.Validity.Drift` and for the check `LOG-DRIFT`
-/

namespace BarocoTest.Validity.Drift

open Baroco
open Baroco.Read
open Baroco.Report
open Baroco.Validity
open Baroco.Logic (Form Runs)
open BarocoTest.Logic.Verdict (noRun proved failed)
open BarocoTest.Validity.Steps (worked without doc runsOf premise eachHasACause oneCausedEach
  lettered modalSig rain)
open BarocoTest.Validity.Check (found wordsOf)

/-- The reading of the worked example where the answer to the connective `So` gives the unit
`target` as a restatement of the unit `source`. -/
def marked (source target : String) (subject : Reading := worked) : Reading :=
  { subject with answers := subject.answers.filter (·.1 != ⟨⟨1⟩, .conn, 6⟩) ++
      [(⟨⟨1⟩, .conn, 6⟩, .given (.relation .restatement [.unit source] (.unit target)))] }

/-- The reading of a reader `name` who gives one proposition to the first two sentences.
The reading has no answer, no step and no form. -/
def lumped (name : String := "b2") : Reading :=
  { worked with
    reader := { worked.reader with id := name }
    units := worked.units.map fun unit =>
      if unit.id == "u2" then { unit with id := "v2", props := ["P1"] } else unit
    answers := []
    map := { worked.map with steps := [] }
    forms := {} }

-- The reading of the other reader is well-formed.
#guard validate doc.blocks lumped = []

/-- The proof file that says that the first conclusion entails the first premise. -/
def backward : List Form × Form := ([oneCausedEach], eachHasACause)

/-- The two units, the relation, the mark of the reading and the other readers of each pair
of units, as text. -/
def shown (drifts : List Drift) : List String :=
  drifts.map fun drift =>
    s!"{drift.first.id} {drift.second.id}: {drift.relation.name}" ++
    (if drift.marked then ", marked" else "") ++
    (if drift.readers.isEmpty then "" else s!", by {", ".intercalate drift.readers}")

/-! ## The pairs of units -/

-- A reading with no restatement, and with no other reader, has no pair.
#guard driftsOf noRun {} doc worked [] = []
-- The reading gives the second sentence as a restatement of the first one. The first
-- premise does not entail the first conclusion, and the other direction waits for a proof.
#guard shown (driftsOf noRun {} doc (marked "u1" "u2") []) = ["u1 u2: unknown, marked"]
#guard (driftsOf noRun {} doc (marked "u1" "u2") []).map (·.awaited {}) = [[backward]]
-- With the proof, the restatement says more.
#guard shown (driftsOf (runsOf [backward] proved) {} doc (marked "u1" "u2") []) =
  ["u1 u2: stronger, marked"]
#guard (driftsOf (runsOf [backward] proved) {} doc (marked "u1" "u2") []).map (·.awaited {}) = [[]]
#guard shown (driftsOf (runsOf [backward] failed) {} doc (marked "u1" "u2") []) =
  ["u1 u2: unknown, marked"]
-- The first sentence as a restatement of the second one says less.
#guard shown (driftsOf (runsOf [backward] proved) {} doc (marked "u2" "u1") []) =
  ["u2 u1: weaker, marked"]
-- Two units of which no one entails the other: a model for each direction.
#guard shown (driftsOf noRun {} doc (marked "u1" "u4") []) = ["u1 u4: unrelated, marked"]
-- Two propositions with one form say one thing.
#guard shown (driftsOf noRun {} doc
    (marked "u1" "u2" (premise "ex c. all e. Event(e) -> Causes(c, e)")) []) =
  ["u1 u2: same, marked"]
-- A unit with a proposition that has no form, a unit that the reading does not have, and a
-- side of the relation that is some words give no pair.
#guard driftsOf noRun {} doc (marked "u1" "u2" (without ["C1"])) [] = []
#guard driftsOf noRun {} doc (marked "u1" "u9") [] = []
#guard driftsOf noRun {} doc { worked with answers :=
    [(⟨⟨1⟩, .conn, 6⟩, .given (.relation .restatement [.words ⟨⟨1⟩, ⟨0, 5⟩⟩] (.unit "u2")))] } [] = []
-- Another relation is no restatement, and a unit is no restatement of itself.
#guard driftsOf noRun {} doc { worked with answers :=
    [(⟨⟨1⟩, .conn, 6⟩, .given (.relation .contrast [.unit "u1"] (.unit "u2")))] } [] = []
#guard driftsOf noRun {} doc (marked "u1" "u1") [] = []

-- Another reader gives one proposition to the first two sentences: the units of the reading
-- at these places are a pair. The unit of the other reader has another id.
#guard shown (driftsOf noRun {} doc worked [lumped]) = ["u1 u2: unknown, by b2"]
#guard shown (driftsOf (runsOf [backward] proved) {} doc worked [lumped, lumped "b3"]) =
  ["u1 u2: stronger, by b2, b3"]
-- One pair for the mark of the reading and for the other reader.
#guard shown (driftsOf noRun {} doc (marked "u1" "u2") [lumped]) = ["u1 u2: unknown, marked, by b2"]
-- A reader with one unit for each proposition gives no pair.
#guard driftsOf noRun {} doc worked [{ worked with reader := { worked.reader with id := "b2" } }] =
  []

/-! ## The findings -/

/-- The findings of `LOG-DRIFT` of a reading, with the readings of the other readers. -/
def drifting (subject : Reading) (runs : Runs := noRun) (others : List Reading := []) :
    List Finding :=
  (validityOf doc found runs subject {} others).findings.filter (·.check == "LOG-DRIFT")

-- The restatement says more: a warning at the unit of the restatement, with the situation
-- that shows it.
#guard (drifting (marked "u1" "u2") (runsOf [backward] proved)).map
    (fun finding => (finding.severity.toString, wordsOf finding, finding.message)) =
  [("warn", "p01 [7, 14)",
    "The reading gives the unit u2 as a restatement of the unit u1, and with the forms of " ++
    "the reading the unit u2 says more: C1 \"One thing caused each event.\" entails P1 " ++
    "\"Each event has some cause.\", and P1 does not entail C1. In one situation, P1 is true " ++
    "and C1 is false. The situation has 2 things: a and b. a caused a. b caused b. a is an " ++
    "event. b is an event. Each other atomic statement is false.")]
#guard (drifting (marked "u1" "u2") (runsOf [backward] proved)).map (·.evidence) =
  [[("units", .texts ["u1", "u2"]), ("relation", .text "stronger"), ("marked", .text "yes"),
    ("readers", .texts [])]]
#guard (drifting (marked "u1" "u2") (runsOf [backward] proved)).map
    (fun finding => (finding.readers, finding.repairs == repairsOf "LOG-DRIFT")) = [(["b1"], true)]
-- The restatement says less.
#guard (drifting (marked "u2" "u1") (runsOf [backward] proved)).map
    (fun finding => (wordsOf finding, (finding.message.splitOn ". In one situation").headD "")) =
  [("p01 [0, 5)",
    "The reading gives the unit u1 as a restatement of the unit u2, and with the forms of " ++
    "the reading the unit u1 says less: C1 \"One thing caused each event.\" entails P1 " ++
    "\"Each event has some cause.\", and P1 does not entail C1")]
-- The two units say two things: the message has a situation for each direction.
#guard (drifting (marked "u1" "u4")).map
    (fun finding => ((finding.message.splitOn ". ").take 3, (finding.message.splitOn "In ").length)) =
  [(["The reading gives the unit u4 as a restatement of the unit u1, and with the forms of " ++
     "the reading the two units say two things: P1 \"Each event has some cause.\" does not " ++
     "entail C2 \"One thing was before each other thing.\", and C2 does not entail P1",
     "In one situation, P1 is true and C2 is false",
     "The situation has 2 things: a and b"], 3)]
-- Another reader gives the two units one proposition: the finding rests on the two readers.
#guard (drifting worked (runsOf [backward] proved) [lumped]).map
    (fun finding => (finding.readers, (finding.message.splitOn ", and with").headD "")) =
  [(["b1", "b2"], "The reader b2 gives one proposition to the units u1 and u2")]
#guard ((drifting (marked "u1" "u2") (runsOf [backward] proved) [lumped, lumped "b3"]).map
    fun finding => (finding.message.splitOn ", and with").headD "") =
  ["The reading gives the unit u2 as a restatement of the unit u1, the readers b2 and b3 give " ++
   "one proposition to the two units"]
-- No finding with no answer, and none for two units that say one thing.
#guard drifting (marked "u1" "u2") = []
#guard drifting (marked "u1" "u2" (premise "ex c. all e. Event(e) -> Causes(c, e)")) = []
-- The result waits for the proof file of the pair.
#guard (validityOf doc found noRun (marked "u1" "u2")).awaited.contains backward
-- Each reading of a version has the other readings.
#guard ((validity doc found (runsOf [backward] proved) [worked, lumped]).map fun known =>
    (known.reader, shown known.drifts)) =
  [("b1", ["u1 u2: stronger, by b2"]), ("b2", [])]

/-! ## Pairs with modal forms -/

/-- The reading says that what the author knows is a restatement of what is so. -/
def knowing : Reading := marked "u1" "u2" (lettered "box Rain" "Rain" "Wet" "Wet")

/-- The proof file that says that what the author knows is so. -/
def knownIsSo : List Form × Form := modalSig.pose [.box 0 rain] rain

-- A pair with modal forms is read for Kripke models. What is so is not known: a Kripke
-- model. The other direction waits for the proof of its first-order step.
#guard shown (driftsOf noRun {} doc knowing []) = ["u1 u2: unknown, marked"]
#guard (driftsOf noRun {} doc knowing []).map (·.awaited modalSig) = [[knownIsSo]]
#guard (driftsOf noRun {} doc knowing []).map (·.frames) = [[("know", .s5)]]
#guard shown (driftsOf (runsOf [knownIsSo] proved) {} doc knowing []) = ["u1 u2: weaker, marked"]
-- The finding has a Kripke model, and the frame conditions that the answer assumes.
#guard (drifting knowing (runsOf [knownIsSo] proved)).map (·.message) =
  ["The reading gives the unit u2 as a restatement of the unit u1, and with the forms of " ++
   "the reading the unit u2 says less: P1 \"Each event has some cause.\" entails C1 \"One " ++
   "thing caused each event.\", and C1 does not entail P1. In one situation, C1 is true and " ++
   "P1 is false. The situation has 2 possible worlds: w1 and w2. The step is about the " ++
   "world w1. In the world w1, it rains. For the modality know, the world w1 is possible " ++
   "from the world w1. For the modality know, the world w2 is possible from the world w1. " ++
   "For the modality know, the world w1 is possible from the world w2. For the modality " ++
   "know, the world w2 is possible from the world w2. Each other letter is false in each " ++
   "world, and no other world is possible from a world. The verdict assumes the frame " ++
   "condition S5 for the modality know."]
#guard (drifting knowing (runsOf [knownIsSo] proved)).map (·.evidence.lookup "frames") =
  [some (.texts ["know S5"])]
-- A pair with no modal form has no frame condition.
#guard (driftsOf noRun {} doc (marked "u1" "u2") []).map (·.frames) = [[]]

/-! ## The kernel evaluates the pairs -/

example : shown (driftsOf noRun {} doc (marked "u1" "u4") []) = ["u1 u4: unrelated, marked"] := by
  decide +kernel

end BarocoTest.Validity.Drift
