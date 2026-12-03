import Baroco.State.Check
import BarocoTest.State.Step

/-!
# Tests for `Baroco.State.Labels`
-/

namespace BarocoTest.State.Labels

open Baroco
open Baroco.Source
open Baroco.Read
open Baroco.Report
open Baroco.State
open BarocoTest.State.Step (unit reader)

/-- The document of the tests. The checks read no word of it. -/
def doc : Doc :=
  Doc.of (segment ("Kripke is a logician. Kripke says that names are rigid. So names are " ++
    "rigid. Critics say that names are no terms.").toList) { classes := [] }

/-- The walk of a reader through a reading. -/
def walk (subject : Reading) : Walk :=
  Walk.of doc
    { profile := { name := "specialist", grounds := ["bare"] }, reading := subject
      obligations := [], order := doc.blocks.map (·.id) }

/-- A finding as its check, its severity, its words and its evidence. -/
def shown (finding : Finding) : String × String × String × List (String × Datum) :=
  (finding.check, finding.severity.toString,
   ((finding.place.map fun found => s!"{found.span.start}-{found.span.stop}").getD ""),
   finding.evidence)

/-- A step that the text presents as defeasible, with no marker. -/
def step (id : String) (prems : List String) (concl : String) : Arg.Step :=
  { id, prems, concl, mode := .defeasible, marker := none, ctx := .root }

/-- The units of the tests: the author asserts the propositions `E`, `S` and `C`. -/
def units : List TextUnit :=
  [{ unit "u1" 0 4 with props := ["E"] }, { unit "u2" 5 11 with props := ["S"] },
   { unit "u3" 12 16 with props := ["C"] }]

/-- A reading with the steps `steps`, the units `stated` and the attacks `attacks`. -/
def reading (steps : List Arg.Step) (stated : List TextUnit := units)
    (attacks : List Arg.Attack := []) : Reading :=
  { reader, units := stated, map := { steps, attacks, thesis := some "C" } }

/-- The unit `u1` as a view of Kripke that the author reports, with the endorsement
`endorse`. -/
def reported (endorse : Endorse) : TextUnit :=
  { unit "u1" 0 4 with
    force := .report, holder := .named "kripke", endorse := some endorse, props := ["E"] }

/-- The unit `u4` of the critics, which expresses the propositions `props`. -/
def critics (props : List String) : TextUnit :=
  { unit "u4" 17 24 with holder := .named "critics", props }

/-! ## A critical question that the reader raises -/

/-- A step from what an expert said, with the questions `raised`. -/
def expert (raised : List Nat) : Arg.Step :=
  { step "s1" ["E", "S"] "C" with
    scheme := some .expert, slots := [("E", .expert), ("S", .said)], raised }

-- A question that the reader raises is a warning at the unit that draws the conclusion of
-- the step. A question that the reader names two times is one question.
#guard (questionFindings (walk (reading [expert [2, 5, 2]]))).map shown =
  [("ARG-CQ", "warn", "12-16", [("step", .text "s1"), ("question", .count 2)]),
   ("ARG-CQ", "warn", "12-16", [("step", .text "s1"), ("question", .count 5)])]
#guard (questionFindings (walk (reading [expert [2]]))).map (·.message) =
  ["The reader raises a critical question about the step s1, which has the scheme expert, " ++
   "and the text does not answer it: Is the source an expert in the field of the claim?"]
#guard questionFindings (walk (reading [expert []])) = []
-- A question about a position of an opponent is no fault of the text.
#guard questionFindings (walk (reading [{ expert [2] with concl := "N" }]
    (units ++ [critics ["N"]]))) = []
-- A number of no question of the scheme, and a question of a step with no scheme, are faults
-- of the form of a reading: they give no finding here.
#guard questionFindings (walk (reading [expert [7]])) = []
#guard questionFindings (walk (reading [{ expert [1] with scheme := none }])) = []

/-! ## Thin support -/

/-- A step from the examples `cases` to a general claim. -/
def general (cases : List String) : Arg.Step :=
  { step "s1" cases "C" with scheme := some .example, slots := cases.map (·, .case) }

-- A general claim from one example or from two examples has thin support.
#guard (thinFindings (walk (reading [general ["E"]]))).map shown =
  [("ARG-THIN", "warn", "12-16", [("step", .text "s1")])]
#guard (thinFindings (walk (reading [general ["E"]]))).map (·.message) =
  ["The step s1 has thin support: it goes from 1 example to a general claim."]
#guard (thinFindings (walk (reading [general ["E", "S"]]))).map (·.message) =
  ["The step s1 has thin support: it goes from 2 examples to a general claim."]
-- Three examples are enough for this check, and an example that the step names two times is
-- one example.
#guard thinFindings (walk (reading [general ["E", "S", "X"]])) = []
#guard (thinFindings (walk (reading [general ["E", "E", "S"]]))).map (·.message) =
  ["The step s1 has thin support: it goes from 2 examples to a general claim."]
-- A premise with another slot is no example, and a step with no example has an open slot:
-- that is a finding of the checks of the schemes.
#guard thinFindings (walk (reading [{ general ["E"] with slots := [("E", .general)] }])) = []
#guard thinFindings (walk (reading [{ general ["E"] with scheme := some .expert }])) = []
-- A premise that the text only promises to show.
#guard (thinFindings (walk (reading [step "s1" ["E", "S"] "C"]
    ({ unit "u1" 0 4 with force := .promise, props := ["E"] } :: units.drop 1)))).map
    (·.message) =
  ["The step s1 has thin support: the text only promises to show its premise E."]
-- A second unit that asserts the premise, or a step that argues for it, keeps the promise.
#guard thinFindings (walk (reading [step "s1" ["E", "S"] "C"]
    ({ unit "u0" 0 2 with force := .promise, props := ["E"] } :: units))) = []
#guard thinFindings (walk (reading [step "s1" ["E", "S"] "C", step "s0" ["S"] "E"]
    ({ unit "u1" 0 4 with force := .promise, props := ["E"] } :: units.drop 1))) = []
-- A premise that no unit expresses is no promise.
#guard thinFindings (walk (reading [step "s1" ["X"] "C"])) = []
-- The two reasons are in one finding.
#guard (thinFindings (walk (reading [general ["E"]]
    ({ unit "u1" 0 4 with force := .promise, props := ["E"] } :: units.drop 1)))).map
    (·.message) =
  ["The step s1 has thin support: it goes from 1 example to a general claim; the text only " ++
   "promises to show its premise E."]
-- The check reads the steps of the author that the text presents as defeasible.
#guard thinFindings (walk (reading [{ general ["E"] with mode := .deductive }])) = []
#guard thinFindings (walk (reading [{ general ["E"] with concl := "N" }]
    (units ++ [critics ["N"]]))) = []

/-! ## The word of the author only -/

-- A step whose premises the author asserts and gives no ground for: a note at the unit that
-- draws its conclusion.
#guard (wordFindings (walk (reading [step "s1" ["E", "S"] "C"]))).map shown =
  [("ARG-BARE", "note", "12-16", [("step", .text "s1")])]
#guard (wordFindings (walk (reading [step "s1" ["E", "S"] "C"]))).map (·.message) =
  ["The step s1 rests on the word of the author only: no premise under it has a source, an " ++
   "example or a definition, and none is an example, common knowledge or a supposition."]
-- A premise with a source, a definition, a premise that people in general hold and a
-- supposition are no word of the author only.
#guard wordFindings (walk (reading [step "s1" ["E", "S"] "C"]
    (reported .yes :: units.drop 1))) = []
#guard wordFindings (walk (reading [step "s1" ["E", "S"] "C"]
    ({ unit "u1" 0 4 with force := .define, props := ["E"] } :: units.drop 1))) = []
#guard wordFindings (walk (reading [step "s1" ["E", "S"] "C"]
    ({ unit "u1" 0 4 with holder := .common, props := ["E"] } :: units.drop 1))) = []
#guard wordFindings (walk (reading [step "s1" ["E", "S"] "C"]
    ({ unit "u1" 0 4 with force := .suppose, props := ["E"] } :: units.drop 1))) = []
-- A premise that a unit gives as an example is no word of the author only.
#guard wordFindings (walk (reading [step "s1" ["E", "S"] "C"]
    ({ unit "u1" 0 4 with force := .exemplify, props := ["E"] } :: units.drop 1))) = []
-- A view of another holder is no word of the author, if the author holds it or not.
#guard wordFindings (walk (reading [step "s1" ["E", "S"] "C"]
    (reported .neutral :: units.drop 1))) = []
-- The text gives nothing for a premise that no unit expresses.
#guard ((wordFindings (walk (reading [step "s1" ["X"] "C"]))).map (·.check)) = ["ARG-BARE"]
-- The leaves under a step are under the steps that argue for its premises too: one argument
-- has one finding, for its last step.
#guard (walk (reading [])).frame.reading.map.leaves (step "s1" ["E"] "C") = ["E"]
#guard ((wordFindings (walk (reading [step "s1" ["E"] "S", step "s2" ["S"] "C"]))).map
    (·.evidence)) = [[("step", .text "s2")]]
#guard wordFindings (walk (reading [step "s1" ["E"] "S", step "s2" ["S"] "C"]
    ({ unit "u1" 0 4 with holder := .common, props := ["E"] } :: units.drop 1))) = []
-- The check reads the steps of the author with a premise that the text presents as
-- defeasible. A step that the text presents as necessary is as good as its premises.
#guard wordFindings (walk (reading [{ step "s1" ["E", "S"] "C" with mode := .deductive }])) = []
#guard ((wordFindings (walk (reading
    [step "s1" ["E"] "S", { step "s2" ["S"] "C" with mode := .deductive }]))).map
    (·.evidence)) = [[("step", .text "s1")]]
#guard wordFindings (walk (reading [step "s1" [] "C"])) = []
#guard wordFindings (walk (reading [step "s1" ["E", "S"] "N"] (units ++ [critics ["N"]]))) = []
-- The steps of a circle have no last step.
#guard wordFindings (walk (reading [step "s1" ["C"] "S", step "s2" ["S"] "C"])) = []

/-! ## The findings together, and the labels -/

#guard (supportFindings (walk (reading [{ general ["E"] with raised := [3] }]))).map
    (·.check) = ["ARG-CQ", "ARG-THIN", "ARG-BARE"]
-- A general claim from one example that a unit gives as an example has thin support, and it
-- does not rest on the word of the author only.
#guard (supportFindings (walk (reading [general ["E"]]
    ({ unit "u1" 0 4 with force := .exemplify, props := ["E"] } :: units.drop 1)))).map
    (·.check) = ["ARG-THIN"]
#guard (supportFindings (walk (reading [{ general ["E"] with raised := [3] }]))).all
  fun finding =>
    finding.readers == ["b1"] && !finding.repairs.isEmpty &&
      finding.repairs == repairsOf finding.check
#guard ["ARG-CQ", "ARG-THIN", "ARG-BARE"].all fun check => checks.contains check
-- A step with no unit is about the document as a whole.
#guard ((supportFindings (walk (reading [general ["E"]] []))).map (·.place)) = [none, none]

/-- A reading with an objection of the critics to the step of the author, and a question of
the reader about that step. -/
def disputed : Reading :=
  reading [expert [2], step "s2" ["O"] "N", step "s3" ["C"] "T"]
    (units ++ [critics ["N"]])
    [{ id := "a1", src := "s2", tgt := "s1", how := .rebut }]

-- The labels of the steps: under the attacks of the map, and with the questions of the
-- reader. The objection has no attacker, so it is in, and the step of the author is out with
-- the step that needs it.
#guard (labelsOf (walk disputed)).map (fun (id, label, second) => (id, label.name, second.name)) =
  [("s1", "out", "out"), ("s2", "in", "in"), ("s3", "out", "out")]
#guard (labelsOf (walk { disputed with map := { disputed.map with attacks := [] } })).map
    (fun (id, label, second) => (id, label.name, second.name)) =
  [("s1", "in", "out"), ("s2", "in", "in"), ("s3", "in", "out")]
#guard labelsOf (walk (reading [])) = []

/-! ## A step that the text presents as necessary -/

/-- A reading where the text presents the step of the author as necessary, with the attack
`attack` of the position of the critics on it, and the questions `raised`. -/
def necessary (how : Arg.How) (raised : List Nat := []) (on : Option String := none) : Reading :=
  reading [{ expert raised with mode := .deductive }, step "o1" [] "N"]
    (units ++ [critics ["N"]]) [{ id := "a1", src := "o1", tgt := "s1", how, on }]

-- An attack on the conclusion or on the inference of a step with no certificate has an
-- effect: a note at the unit that draws the conclusion.
#guard (unprovedFindings (walk (necessary .rebut))).map shown =
  [("ARG-STRICT-UNPROVED", "note", "12-16", [("step", .text "s1")])]
#guard (unprovedFindings (walk (necessary .rebut))).map (·.message) =
  ["The text presents the step s1 as necessary, and the step has no certificate of its " ++
   "validity. The labelling takes it as defeasible, so the attack a1 has an effect on it."]
#guard ((unprovedFindings (walk (necessary .undercut))).map (·.check)) = ["ARG-STRICT-UNPROVED"]
-- An attack on a premise has an effect on a strict step too, so it is no finding. A critical
-- question is an attack of its own way: the second question of the scheme is about the
-- inference, and the first one is about a premise.
#guard unprovedFindings (walk (necessary .undermine [] (some "E"))) = []
#guard unprovedFindings (walk (necessary .undermine [1] (some "E"))) = []
#guard (unprovedFindings (walk (necessary .undermine [2, 1, 2] (some "E")))).map (·.message) =
  ["The text presents the step s1 as necessary, and the step has no certificate of its " ++
   "validity. The labelling takes it as defeasible, so the critical question 2 of the " ++
   "reader has an effect on it."]
#guard (unprovedFindings (walk (necessary .rebut [2, 5]))).map (·.message) =
  ["The text presents the step s1 as necessary, and the step has no certificate of its " ++
   "validity. The labelling takes it as defeasible, so the attack a1, the critical question " ++
   "2 of the reader and the critical question 5 of the reader have an effect on it."]
-- A step that the text presents as defeasible, and a step with no attack, have no finding.
#guard unprovedFindings (walk disputed) = []
#guard unprovedFindings (walk { necessary .rebut with
    map := { (necessary .rebut).map with attacks := [] } }) = []
-- A step with a verdict of the logic has no finding: a valid step is strict, and a step that
-- the logic refutes has the findings of the logic.
#guard unprovedFindings { walk (necessary .rebut) with verdicts := { valid := ["s1"] } } = []
#guard unprovedFindings { walk (necessary .rebut) with verdicts := { invalid := ["s1"] } } = []
-- The labels read the verdicts: an attack that rebuts has no effect on a strict step.
#guard (labelsOf (walk (necessary .rebut))).map (fun (id, label, _) => (id, label.name)) =
  [("s1", "out"), ("o1", "in")]
#guard ((labelsOf { walk (necessary .rebut) with verdicts := { valid := ["s1"] } }).map
    fun (id, label, _) => (id, label.name)) = [("s1", "in"), ("o1", "in")]

/-! ## The kernel evaluates the checks -/

example : (supportFindings (walk (reading [{ general ["E"] with raised := [3] }]))).map
    (·.check) = ["ARG-CQ", "ARG-THIN", "ARG-BARE"] := by decide +kernel

end BarocoTest.State.Labels
