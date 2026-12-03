import Baroco.State.Check
import BarocoTest.State.Step

/-!
# Tests for `Baroco.State.Claims`
-/

namespace BarocoTest.State.Claims

open Baroco
open Baroco.Source
open Baroco.Read
open Baroco.Report
open Baroco.State
open BarocoTest.State.Step (unit reader step worked)

/-- The document of the tests: the text of the worked example of the specification. -/
def doc : Doc :=
  Doc.of (segment ("Every event has a cause. So there is something that caused every event. " ++
    "If something caused every event, it existed before anything else. Therefore something " ++
    "existed before anything else.").toList) { classes := [] }

/-- The walk of a reader through a reading, for a profile that accepts the sorts of ground
`grounds`. -/
def walk (subject : Reading) (grounds : List String := ["defined", "argued"]) : Walk :=
  Walk.of doc
    { profile := { name := "sceptic", grounds }, reading := subject, obligations := []
      order := doc.blocks.map (·.id) }

/-- A finding as its check, its severity, its words and its evidence. -/
def shown (finding : Finding) : String × String × String × List (String × Datum) :=
  (finding.check, finding.severity.toString,
   ((finding.place.map fun found => s!"{found.span.start}-{found.span.stop}").getD ""),
   finding.evidence)

/-! ## A claim on the word of the author -/

-- The worked example of the specification, appendix C: the two premises rest on the word of
-- the author, and a profile that does not accept this has a warning at each of them. The two
-- conclusions have an argument.
#guard (claimFindings (walk worked)).map shown =
  [("READ-CLAIM-BARE", "warn", "0-5", [("prop", .text "P1")]),
   ("READ-CLAIM-BARE", "warn", "15-26", [("prop", .text "P2")])]
#guard (claimFindings (walk worked)).map (·.message) =
  ["The author asserts P1 \"P1\" and gives no ground for it, and the profile sceptic does " ++
     "not accept a claim on the word of the author. The claim is a premise of the step s1.",
   "The author asserts P2 \"P2\" and gives no ground for it, and the profile sceptic does " ++
     "not accept a claim on the word of the author. The claim is a premise of the step s2."]
-- A profile that accepts a bare claim has no such finding.
#guard claimFindings (walk worked ["defined", "argued", "bare"]) = []
-- A bare claim that is the thesis has a warning too, and each other bare claim has a note.
#guard (claimFindings (walk
    { reader, units := [{ unit "u1" 0 5 with props := ["T"] }, { unit "u2" 7 14 with props := ["X"] }]
      map := { props := [{ id := "T", gloss := "The thesis." }, { id := "X", gloss := "A claim." }]
               steps := [step "s1" ["X"] "Y"], thesis := some "T" } })).map shown =
  [("READ-CLAIM-BARE", "warn", "0-5", [("prop", .text "T")]),
   ("READ-CLAIM-BARE", "warn", "7-14", [("prop", .text "X")])]
#guard ((claimFindings (walk
    { reader, units := [{ unit "u1" 0 5 with props := ["T"] }]
      map := { props := [{ id := "T", gloss := "The thesis." }], thesis := some "T" } })).map
    (·.message)) =
  ["The author asserts T \"The thesis.\" and gives no ground for it, and the profile sceptic " ++
   "does not accept a claim on the word of the author. The claim is the thesis."]
-- The thesis unit of the gist makes its propositions the thesis too.
#guard ((claimFindings (walk
    { reader, units := [{ unit "u1" 0 5 with props := ["T"] }]
      gist := some { thesis := some "u1", supports := [], unargued := [] } })).map
    (·.severity.toString)) = ["warn"]

/-- A reading with one unit that expresses the proposition `P`, and with the units `more`. -/
def one (subject : TextUnit) (more : List TextUnit := []) (map : Arg.ArgMap := {})
    (answers : List (Oblig.Key × Answer) := []) : Reading :=
  { reader, units := { subject with props := ["P"] } :: more, answers
    map := { map with props := [{ id := "P", gloss := "A claim." }]
                      thesis := some "Z" } }

-- A claim with no role in the map has a note of this check, and it is an orphan.
#guard (claimFindings (walk (one (unit "u1" 0 5)))).map shown =
  [("READ-CLAIM-BARE", "note", "0-5", [("prop", .text "P")]),
   ("READ-ORPHAN", "note", "0-5", [("prop", .text "P")])]
#guard ((claimFindings (walk (one (unit "u1" 0 5)))).map (·.message)) =
  ["The author asserts P \"A claim.\" and gives no ground for it, and the profile sceptic " ++
     "does not accept a claim on the word of the author.",
   "The claim P \"A claim.\" supports nothing in the map, nothing supports it, and it is not " ++
     "the thesis."]
-- Each other ground is a ground: a definition, a supposition, a source, an example, and
-- what people in general hold. A denial and the view of another holder are no claims of the
-- author.
#guard claimFindings (walk (one { unit "u1" 0 5 with force := .define })) = []
#guard claimFindings (walk (one { unit "u1" 0 5 with force := .suppose })) = []
#guard claimFindings (walk (one { unit "u1" 0 5 with force := .deny })) = []
#guard claimFindings (walk (one { unit "u1" 0 5 with holder := .common })) = []
#guard claimFindings (walk (one { unit "u1" 0 5 with holder := .named "smith" })) = []
#guard claimFindings (walk (one
    { unit "u1" 0 5 with force := .report, holder := .named "smith", endorse := some .yes })) = []
#guard claimFindings (walk (one (unit "u1" 0 5) [unit "u2" 7 14] {}
    [(⟨⟨1⟩, .conn, 6⟩, .given (.relation .instance [.unit "u2"] (.unit "u1")))])) = []
-- A claim that a second unit gives a ground to is no bare claim: here a later unit defines
-- what the first unit asserts.
#guard claimFindings (walk (one (unit "u1" 0 5)
    [{ unit "u2" 7 14 with force := .define, props := ["P"] }])) = []
-- A claim of an example, and a claim that the author grants, is no assertion of this check.
#guard claimFindings (walk (one { unit "u1" 0 5 with force := .exemplify })) = []
#guard claimFindings (walk (one { unit "u1" 0 5 with force := .concede })) = []
-- One finding for a proposition that two units assert, at the first of them.
#guard ((claimFindings (walk (one (unit "u1" 7 14) [{ unit "u0" 0 5 with props := ["P"] }]))).map
    shown) =
  [("READ-CLAIM-BARE", "note", "0-5", [("prop", .text "P")]),
   ("READ-ORPHAN", "note", "0-5", [("prop", .text "P")])]

/-! ## A claim with no role in the argument -/

-- A premise of a step, the conclusion of a step and the thesis are no orphans. A profile
-- does not change this check.
#guard ((claimFindings (walk (one (unit "u1" 0 5)) ["bare"])).map (·.check)) = ["READ-ORPHAN"]
#guard claimFindings (walk (one (unit "u1" 0 5) [] { steps := [step "s1" ["P"] "Q"] }) ["bare"]) = []
#guard claimFindings (walk (one (unit "u1" 0 5) [] { steps := [step "o1" [] "P"] }) ["bare"]) = []
#guard claimFindings (walk
    { one (unit "u1" 0 5) with map := { props := [{ id := "P", gloss := "A claim." }]
                                        thesis := some "P" } } ["bare"]) = []
-- A reading with no proposition has no claim for these checks.
#guard claimFindings (walk { reader, units := [unit "u1" 0 5], map := { thesis := some "Z" } }) = []

/-! ## A reading with no thesis -/

-- The reader gave a gist and named no thesis: a warning about the document as a whole.
#guard (claimFindings (walk
    { reader, units := [unit "u1" 0 5]
      gist := some { thesis := none, supports := [], unargued := [] } })).map shown =
  [("READ-THESIS-NONE", "warn", "", [])]
#guard ((claimFindings (walk
    { reader, gist := some { thesis := none, supports := [], unargued := [] } })).map
    (·.message)) =
  ["The reader named no thesis of the text: the gist and the map of the reading have none."]
-- A map with no thesis is the same fault, if the gist names none.
#guard ((claimFindings (walk
    { reader, map := { props := [{ id := "P", gloss := "A claim." }] } })).map (·.check)) =
  ["READ-THESIS-NONE"]
-- A thesis in the gist or in the map is a thesis. A reading with no gist and no map says
-- nothing about the thesis.
#guard claimFindings (walk
    { reader, units := [unit "u1" 0 5]
      gist := some { thesis := some "u1", supports := [], unargued := [] }
      map := { props := [{ id := "P", gloss := "A claim." }] } }) = []
#guard claimFindings (walk
    { reader, gist := some { thesis := none, supports := [], unargued := [] }
      map := { thesis := some "P" } }) = []
#guard claimFindings (walk { reader, units := [unit "u1" 0 5] }) = []

/-! ## Each finding -/

#guard (claimFindings (walk (one (unit "u1" 0 5)))).all fun finding =>
  finding.readers == ["b1"] && !finding.repairs.isEmpty &&
    finding.repairs == repairsOf finding.check
#guard ["READ-CLAIM-BARE", "READ-THESIS-NONE", "READ-ORPHAN"].all fun check =>
  checks.contains check

/-! ## The kernel evaluates the checks -/

example : (claimFindings (walk worked)).map (·.check) =
    ["READ-CLAIM-BARE", "READ-CLAIM-BARE"] := by decide +kernel

end BarocoTest.State.Claims
