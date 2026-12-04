import Baroco.State.Check
import BarocoTest.State.Step

/-!
# Tests for `Baroco.State.Status`
-/

namespace BarocoTest.State.Status

open Baroco
open Baroco.Source
open Baroco.Read
open Baroco.Report
open Baroco.State
open BarocoTest.State.Step (unit reader)

/-- The document of the tests. The check reads no word of it. -/
def doc : Doc :=
  Doc.of (segment ("Every event has a cause. So something caused every event. If something " ++
    "caused every event, it existed before anything else. So something existed first.").toList)
    { classes := [] }

/-- A profile that accepts the word of the author, and a profile that does not. -/
def specialist : Profile :=
  { name := "specialist", grounds := ["background", "defined", "argued", "sourced", "bare"] }

/-- A profile that does not accept the word of the author. -/
def sceptic : Profile := { name := "sceptic", grounds := ["background", "defined", "argued"] }

/-- The walk of a reader through a reading, for a profile. -/
def walk (subject : Reading) (profile : Profile := specialist) : Walk :=
  Walk.of doc { profile, reading := subject, obligations := [], order := doc.blocks.map (·.id) }

/-- A step with no marker in the root context. -/
def step (id : String) (prems : List String) (concl : String) : Arg.Step :=
  { id, prems, concl, mode := .defeasible, marker := none, ctx := .root }

/-- The units of the tests: the author asserts the four propositions of the argument. -/
def units : List TextUnit :=
  [{ unit "u1" 0 5 with props := ["P1"] }, { unit "u2" 7 11 with props := ["C1"] },
   { unit "u3" 12 23 with props := ["P2"] }, { unit "u4" 25 28 with props := ["C2"] }]

/-- A reading of the argument: two steps, and the thesis `C2`. -/
def reading (stated : List TextUnit := units) (steps : List Arg.Step :=
    [step "s1" ["P1"] "C1", step "s2" ["C1", "P2"] "C2"])
    (attacks : List Arg.Attack := []) (thesis : String := "C2") : Reading :=
  { reader, units := stated
    map := { props := [{ id := "P1", gloss := "Each event has some cause." },
                       { id := "C1", gloss := "One thing caused each event." }]
             steps, attacks, thesis := some thesis } }

/-- A finding as its severity, its words and its message. -/
def shown (finding : Finding) : String × String × String :=
  (finding.severity.toString,
   ((finding.place.map fun found => s!"{found.span.start}-{found.span.stop}").getD ""),
   finding.message)

/-- The unit `u5` of the critics, which expresses the proposition `N`. -/
def critics : TextUnit := { unit "u5" 25 28 with holder := .named "critics", props := ["N"] }

/-- An attack that rebuts. -/
def rebuttal (id src tgt : String) : Arg.Attack := { id, src, tgt, how := .rebut }

/-! ## The grounds of the premises -/

-- A reader who accepts the word of the author has the thesis: each step is in, and the
-- author asserts each premise.
#guard thesisOutFindings (walk reading) = []
#guard (walk reading).establishedUnder ((walk reading).frame.reading.map.labels) =
  ["P1", "P2", "C1", "C2"]
-- A reader who does not accept it has no premise, so the text does not establish the thesis
-- for this reader. The message goes down to the first premise with no ground.
#guard (thesisOutFindings (walk reading sceptic)).map shown =
  [("error", "25-28",
    "The thesis C2 is not established: it rests on C1 \"One thing caused each event.\", which " ++
    "rests on P1 \"Each event has some cause.\", and the profile sceptic does not accept the " ++
    "ground of P1: the word of the author.")]
#guard (thesisOutFindings (walk reading sceptic)).map (·.evidence) =
  [[("prop", .text "C2"), ("status", .text "out")]]
-- What people in general hold is a ground for the two profiles.
#guard thesisOutFindings (walk (reading (units.map fun item =>
    if item.id == "u1" || item.id == "u3" then { item with holder := .common } else item))
    sceptic) = []
-- A premise that no unit of the author expresses has no ground.
#guard (thesisOutFindings (walk (reading (units.drop 1)))).map (·.message) =
  ["The thesis C2 is not established: it rests on C1 \"One thing caused each event.\", which " ++
   "rests on P1 \"Each event has some cause.\", and the author does not assert P1."]
#guard (thesisOutFindings (walk (reading (units.take 2 ++ units.drop 3)))).map (·.message) =
  ["The thesis C2 is not established: it rests on P2, and the author does not assert P2."]
-- A thesis with no argument rests on its ground.
#guard thesisOutFindings (walk (reading units [])) = []
#guard (thesisOutFindings (walk (reading units []) sceptic)).map (·.message) =
  ["The thesis C2 is not established: the profile sceptic does not accept its ground: the " ++
   "word of the author."]
#guard (thesisOutFindings (walk (reading (units.take 3) []))).map shown =
  [("error", "", "The thesis C2 is not established: the author does not assert it.")]

/-! ## The labels of the steps -/

-- An objection with no reply takes out the first step, and the second step needs it: the
-- message names the proposition whose argument is out.
#guard (thesisOutFindings (walk (reading (units ++ [critics])
    [step "s1" ["P1"] "C1", step "s2" ["C1", "P2"] "C2", step "o1" [] "N"]
    [rebuttal "a1" "o1" "s1"]))).map (·.message) =
  ["The thesis C2 is not established: it rests on C1 \"One thing caused each event.\", and " ++
   "the only step that concludes C1, s1, is out."]
-- A step that the logic refutes is out before the labelling starts, and the message says
-- why the step is out.
#guard (thesisOutFindings { walk reading with verdicts := { invalid := ["s1"] } }).map shown =
  [("error", "25-28",
    "The thesis C2 is not established: it rests on C1 \"One thing caused each event.\", and " ++
    "the only step that concludes C1, s1, is out: the step is not valid.")]
#guard (thesisOutFindings { walk (reading units
    [step "s1" ["P1"] "C1", step "s3" ["P2"] "C1", step "s2" ["C1"] "C2", step "o1" [] "N"]
    [rebuttal "a1" "o1" "s3"]) with verdicts := { invalid := ["s1"] } }).map (·.message) =
  ["The thesis C2 is not established: it rests on C1 \"One thing caused each event.\", and " ++
   "no step that concludes C1 is in: s1 is out (not valid), s3 is out."]
-- A step with a certificate of its validity stays in.
#guard thesisOutFindings { walk reading with verdicts := { valid := ["s1", "s2"] } } = []
-- An attack on the step of the thesis itself.
#guard (thesisOutFindings (walk (reading (units ++ [critics])
    [step "s1" ["P1"] "C1", step "s2" ["C1", "P2"] "C2", step "o1" [] "N"]
    [rebuttal "a1" "o1" "s2"]))).map (·.message) =
  ["The thesis C2 is not established: the only step that concludes it, s2, is out."]
-- A reply of the author to the objection puts the steps in again.
#guard thesisOutFindings (walk (reading (units ++ [critics])
    [step "s1" ["P1"] "C1", step "s2" ["C1", "P2"] "C2", step "o1" [] "N", step "r1" ["P2"] "R"]
    [rebuttal "a1" "o1" "s1", rebuttal "a2" "r1" "o1"])) = []
-- Two steps that attack each other are undecided, and no step of the two establishes its
-- conclusion. The attacks do not decide, so the finding is a warning: the thesis is not out.
#guard (thesisOutFindings (walk (reading (units ++ [critics])
    [step "s1" ["P1"] "C1", step "s2" ["C1", "P2"] "C2", step "o1" [] "N"]
    [rebuttal "a1" "o1" "s2", rebuttal "a2" "s2" "o1"]))).map shown =
  [("warn", "25-28",
    "The thesis C2 is not established: the only step that concludes it, s2, is undecided.")]
#guard (thesisOutFindings (walk (reading (units ++ [critics])
    [step "s1" ["P1"] "C1", step "s2" ["C1", "P2"] "C2", step "o1" [] "N"]
    [rebuttal "a1" "o1" "s2", rebuttal "a2" "s2" "o1"]))).map (·.evidence) =
  [[("prop", .text "C2"), ("status", .text "undecided")]]
-- With a second fault that no attack decides, the thesis is out: an error. The message has
-- this fault, and not the undecided step.
#guard (thesisOutFindings (walk (reading (units ++ [critics])
    [step "s1" ["P1"] "C1", step "s2" ["C1", "P2"] "C2", step "o1" [] "N"]
    [rebuttal "a1" "o1" "s2", rebuttal "a2" "s2" "o1"]) sceptic)).map shown =
  [("error", "25-28",
    "The thesis C2 is not established: it rests on C1 \"One thing caused each event.\", which " ++
    "rests on P1 \"Each event has some cause.\", and the profile sceptic does not accept the " ++
    "ground of P1: the word of the author.")]
-- Two arguments for the thesis: one that stands is enough, and with none the message names
-- each of them.
#guard thesisOutFindings (walk (reading (units ++ [critics])
    [step "s1" ["P1"] "C2", step "s2" ["P2"] "C2", step "o1" [] "N"]
    [rebuttal "a1" "o1" "s1"])) = []
#guard (thesisOutFindings (walk (reading (units ++ [critics])
    [step "s1" ["P1"] "C2", step "s2" ["P2"] "C2", step "o1" [] "N"]
    [rebuttal "a1" "o1" "s1", rebuttal "a2" "o1" "s2"]))).map (·.message) =
  ["The thesis C2 is not established: no step that concludes it is in: s1 is out, s2 is out."]
-- A circle of steps establishes nothing, whatever the attacks do: an error.
#guard (thesisOutFindings (walk (reading units
    [step "s1" ["C2"] "C1", step "s2" ["C1"] "C2"]))).map shown =
  [("error", "25-28",
    "The thesis C2 is not established: it rests on C1 \"One thing caused each event.\", and " ++
    "the argument for C1 is a circle.")]

/-! ## The questions of the reader -/

/-- The reading with a question of the reader about the first step. -/
def asked : Reading :=
  reading units [{ step "s1" ["P1"] "C1" with scheme := some .expert, raised := [2] },
                 step "s2" ["C1", "P2"] "C2"]

-- The thesis stands under the attacks of the map, and not with the question of the reader:
-- a warning.
#guard (thesisOutFindings (walk asked)).map shown =
  [("warn", "25-28",
    "With the critical questions that the reader raises, the thesis C2 is not established: " ++
    "it rests on C1 \"One thing caused each event.\", and the only step that concludes C1, " ++
    "s1, is out.")]
#guard (thesisOutFindings (walk asked)).map (·.evidence) =
  [[("prop", .text "C2"), ("status", .text "questioned")]]
-- A thesis that is out under the attacks of the map has one finding, and it is an error.
#guard (thesisOutFindings (walk asked sceptic)).map (·.severity.toString) = ["error"]

/-! ## Suppositions -/

/-- A reading with a supposition: the text supposes `P1`, draws `C1` under it, and then
draws `C2` outside the supposition. With `aside`, a unit in the supposition asserts `P2`,
and the step under the supposition has it as a premise. -/
def supposing (aside : Bool) (thesis : String := "C2") : Reading :=
  reading
    ([{ unit "u1" 0 5 with force := .suppose, props := ["P1"] },
      { unit "u2" 7 11 with ctx := .within "u1", props := ["C1"] },
      { unit "u4" 25 28 with props := ["C2"] }] ++
     (if aside then [{ unit "u3" 12 23 with ctx := .within "u1", props := ["P2"] }] else []))
    [{ step "s1" (["P1"] ++ (if aside then ["P2"] else [])) "C1" with ctx := .within "u1" },
     step "s2" ["C1"] "C2"]
    [] thesis

-- A step outside a supposition draws the conclusion of the supposition: what the text has
-- inside the supposition holds for it. A reader who accepts no word of the author has the
-- conclusion too.
#guard thesisOutFindings (walk (supposing false)) = []
#guard thesisOutFindings (walk (supposing false) sceptic) = []
#guard thesisOutFindings (walk (supposing true) sceptic) = []
#guard (walk (supposing false)).isGranted "P1" && (walk (supposing false)).isGranted "C1" &&
  !(walk (supposing false)).isGranted "C2"
-- A supposition is no ground for the thesis itself, and a step under a supposition does not
-- establish the thesis.
#guard (thesisOutFindings (walk (supposing false "P1"))).map (·.message) =
  ["The thesis P1 \"Each event has some cause.\" is not established: the profile specialist " ++
   "does not accept its ground: a supposition."]
#guard (thesisOutFindings (walk (supposing false "C1"))).map (·.message) =
  ["The thesis C1 \"One thing caused each event.\" is not established: the text argues for " ++
   "it only under a supposition."]

/-! ## The thesis of a reading -/

-- The thesis of the gist is a thesis too: there is one finding for each proposition.
#guard ((thesisOutFindings (walk
    { reading with gist := some { thesis := some "u2", supports := [], unargued := [] } }
    sceptic)).map fun finding => (finding.evidence.take 1, finding.place.map (·.span.start))) =
  [([("prop", .text "C2")], some 25), ([("prop", .text "C1")], some 7)]
-- A reading with no thesis has no finding of this check.
#guard thesisOutFindings (walk { reading with map := { reading.map with thesis := none } }
    sceptic) = []
#guard (thesisOutFindings (walk reading sceptic)).all fun finding =>
  finding.check == "ARG-THESIS-OUT" && finding.readers == ["b1"] &&
    finding.repairs == repairsOf "ARG-THESIS-OUT" && !finding.repairs.isEmpty
#guard checks.contains "ARG-THESIS-OUT" && checks.contains "ARG-STRICT-UNPROVED"

/-! ## The kernel evaluates the check -/

example : (thesisOutFindings (walk reading sceptic)).map (·.severity) = [.error] := by
  decide +kernel

end BarocoTest.State.Status
