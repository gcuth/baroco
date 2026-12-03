import Baroco.State.Check
import BarocoTest.State.Step

/-!
# Tests for `Baroco.State.Schemes`
-/

namespace BarocoTest.State.Schemes

open Baroco
open Baroco.Source
open Baroco.Read
open Baroco.Report
open Baroco.State
open BarocoTest.State.Step (unit reader step)

/-- The document of the tests. The checks read no word of it. -/
def doc : Doc :=
  Doc.of (segment ("Kripke is a logician. Kripke says that names are rigid. So names are " ++
    "rigid. Critics say that names are no terms.").toList) { classes := [] }

/-- The walk of a reader through a reading. -/
def walk (subject : Reading) : Walk :=
  Walk.of doc
    { profile := { name := "sceptic", grounds := ["bare"] }, reading := subject
      obligations := [], order := doc.blocks.map (·.id) }

/-- A finding as its check, its severity, its words and its evidence. -/
def shown (finding : Finding) : String × String × String × List (String × Datum) :=
  (finding.check, finding.severity.toString,
   ((finding.place.map fun found => s!"{found.span.start}-{found.span.stop}").getD ""),
   finding.evidence)

/-- A reading with a step `s1` from the propositions `E` and `S` to the proposition `C`,
with the scheme `scheme` and the slots `slots`. A unit expresses each proposition. -/
def arguing (scheme : Option Arg.Scheme) (slots : List (String × Arg.Slot))
    (prems : List String := ["E", "S"]) : Reading :=
  { reader
    units := [{ unit "u1" 0 4 with props := ["E"] }, { unit "u2" 5 11 with props := ["S"] },
              { unit "u3" 12 16 with props := ["C"] }]
    map := { steps := [{ step "s1" prems "C" with scheme, slots }], thesis := some "C" } }

-- A step from what an expert said: a premise says who the expert is, and a premise says
-- what the expert said. The step has the form of its scheme.
#guard schemeFindings (walk (arguing (some .expert) [("E", .expert), ("S", .said)])) = []
-- A step with no scheme has no finding of its slots.
#guard schemeFindings (walk (arguing none [])) = []
#guard schemeFindings (walk (arguing none [("E", .goal)])) = []

/-! ## A step that does not have the form of its scheme -/

-- A premise with no slot, and a premise with a slot that the scheme does not have: one
-- warning for the step, at the unit that draws its conclusion.
#guard (shapeFindings (walk (arguing (some .expert) [("E", .expert)]))).map shown =
  [("ARG-SHAPE", "warn", "12-16", [("step", .text "s1")])]
#guard (shapeFindings (walk (arguing (some .expert) [("E", .expert)]))).map (·.message) =
  ["The form of the step s1 is not correct: the premise S has no slot of the scheme expert."]
#guard (shapeFindings (walk (arguing (some .expert) [("E", .goal), ("S", .said)]))).map
    (·.message) =
  ["The form of the step s1 is not correct: the premise E has the slot goal, and the scheme " ++
   "expert has no such slot."]
#guard (shapeFindings (walk (arguing (some .expert) []))).map (·.message) =
  ["The form of the step s1 is not correct: the premise E has no slot of the scheme expert; " ++
   "the premise S has no slot of the scheme expert."]
-- A step with more than six premises has the finding, with a scheme and with no scheme.
#guard (shapeFindings (walk (arguing none [] ["A", "B", "C", "D", "E", "F", "G"]))).map
    (·.message) =
  ["The form of the step s1 is not correct: the step has 7 premises, and a step has 6 at most."]
#guard shapeFindings (walk (arguing none [] ["A", "B", "C", "D", "E", "F"])) = []
#guard ((shapeFindings (walk (arguing (some .deduction)
    (["A", "B", "C", "D", "E", "F", "G"].map (·, .premise))
    ["A", "B", "C", "D", "E", "F", "G"]))).map (·.message)) =
  ["The form of the step s1 is not correct: the step has 7 premises, and a step has 6 at most."]

/-! ## A slot that no premise fills -/

-- The scheme needs a premise that says who the expert is: the argument needs a premise that
-- the text does not state.
#guard (slotFindings (walk (arguing (some .expert) [("S", .said)] ["S"]))).map shown =
  [("ARG-SLOT-OPEN", "warn", "12-16", [("step", .text "s1"), ("slots", .texts ["expert"])])]
#guard (slotFindings (walk (arguing (some .expert) [("S", .said)] ["S"]))).map (·.message) =
  ["The step s1 has the scheme expert, and no premise fills the slot expert: the argument " ++
   "needs a premise that the text does not state."]
#guard (slotFindings (walk (arguing (some .analogy) [("E", .source)] ["E"]))).map (·.message) =
  ["The step s1 has the scheme analogy, and no premise fills the slots target and " ++
   "similarity: the argument needs a premise that the text does not state."]
-- A deduction needs no slot, and a slot of a proposition that is no premise fills nothing.
#guard slotFindings (walk (arguing (some .deduction) [("E", .premise), ("S", .premise)])) = []
#guard ((slotFindings (walk (arguing (some .expert) [("E", .expert), ("X", .said)]))).map
    (·.evidence)) = [[("step", .text "s1"), ("slots", .texts ["said"])]]
-- A position of an opponent is not the argument of the text: an open slot of it is no
-- finding. The form of its step is a matter of the map, so that check reads it.
#guard slotFindings (walk
    { arguing (some .expert) [("S", .said)] ["S"] with
      units := [{ unit "u2" 5 11 with props := ["S"] },
                { unit "u3" 12 16 with holder := .named "critics", props := ["C"] }] }) = []
#guard ((shapeFindings (walk
    { arguing (some .expert) [] ["S"] with
      units := [{ unit "u3" 12 16 with holder := .named "critics", props := ["C"] }] })).map
    (·.check)) = ["ARG-SHAPE"]

/-! ## The words of a finding -/

-- A step whose conclusion no unit expresses is at the first unit of one of its premises,
-- and a step with no unit is about the document as a whole.
#guard ((schemeFindings (walk
    { arguing (some .expert) [] with units := [{ unit "u2" 5 11 with props := ["S"] }] })).map
    shown) =
  [("ARG-SHAPE", "warn", "5-11", [("step", .text "s1")]),
   ("ARG-SLOT-OPEN", "warn", "5-11", [("step", .text "s1"), ("slots", .texts ["expert", "said"])])]
#guard ((schemeFindings (walk { arguing (some .expert) [] with units := [] })).map
    (·.place)) = [none, none]
#guard (schemeFindings (walk (arguing (some .expert) []))).all fun finding =>
  finding.readers == ["b1"] && !finding.repairs.isEmpty &&
    finding.repairs == repairsOf finding.check
#guard ["ARG-SHAPE", "ARG-SLOT-OPEN"].all fun check => checks.contains check

/-! ## The kernel evaluates the checks -/

example : (schemeFindings (walk (arguing (some .expert) [("S", .said)]))).map (·.check) =
    ["ARG-SHAPE", "ARG-SLOT-OPEN"] := by decide +kernel

end BarocoTest.State.Schemes
