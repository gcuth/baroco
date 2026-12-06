import Baroco.State.Check
import BarocoTest.State.Step

/-!
# Tests for `Baroco.State.Dialectic`
-/

namespace BarocoTest.State.Dialectic

open Baroco
open Baroco.Source
open Baroco.Read
open Baroco.Report
open Baroco.State
open BarocoTest.State.Step (unit reader step objecting)

/-- The document of the tests. The checks read no word of it. -/
def doc : Doc :=
  Doc.of (segment ("The mind is not a machine. Critics say that it is one. They are wrong, " ++
    "because nobody made the mind. Granted, the mind follows some rules.").toList)
    { classes := [] }

/-- The walk of a reader through a reading. -/
def walk (subject : Reading) : Walk :=
  Walk.of doc { reading := subject, obligations := [], order := doc.blocks.map (·.id) }
    { name := "sceptic", grounds := ["bare"] }

/-- A finding as its check, its severity, its words and its evidence. -/
def shown (finding : Finding) : String × String × String × List (String × Datum) :=
  (finding.check, finding.severity.toString,
   ((finding.place.map fun found => s!"{found.span.start}-{found.span.stop}").getD ""),
   finding.evidence)

/-! ## An objection with no reply -/

-- The step of an opponent attacks a step of the author, and the author gives no reply: a
-- warning at the unit that states the objection.
#guard (dialecticFindings (walk (objecting false false))).map shown =
  [("READ-OBJ-OPEN", "warn", "5-10", [("unit", .text "u2"), ("prop", .text "C")])]
#guard (dialecticFindings (walk (objecting false false))).map (·.message) =
  ["The unit u2 states an objection to C \"C\", and the author gives no reply to it."]
-- A step of the author that attacks the step of the objection is a reply, and so is a
-- concession of its point.
#guard dialecticFindings (walk (objecting true false)) = []
#guard dialecticFindings (walk (objecting false true)) = []

/-! ## A reported view with no clear side of the author -/

/-- A reading with one unit that reports a view of the holder `smith`, with the answer
`endorse` to the question whether the author holds the view. -/
def reporting (endorse : Endorse) (more : List TextUnit := []) : Reading :=
  { reader
    units := { unit "u1" 0 5 with force := .report, holder := .named "smith"
                                  endorse := some endorse, props := ["P"] } :: more
    map := { props := [{ id := "P", gloss := "A view." }], thesis := some "Z" } }

-- The reader cannot tell whether the author holds the view: a warning at the unit.
#guard (dialecticFindings (walk (reporting .unclear))).map shown =
  [("READ-ATTR-UNCLEAR", "warn", "0-5", [("unit", .text "u1")])]
#guard (dialecticFindings (walk (reporting .unclear))).map (·.message) =
  ["The text gives a view of smith here, and the reader cannot tell if the author holds " ++
   "this view."]
-- Each other answer says where the author is: with the view, against it, or on no side.
#guard dialecticFindings (walk (reporting .yes)) = []
#guard dialecticFindings (walk (reporting .no)) = []
#guard dialecticFindings (walk (reporting .neutral)) = []

/-! ## A proposition and its denial -/

-- The author rejects the view of the holder, and a second unit of the author asserts the
-- same proposition: an error at the later one of the two units.
#guard (dialecticFindings (walk (reporting .no [{ unit "u2" 7 12 with props := ["P"] }]))).map
    shown =
  [("READ-COMMIT-CLASH", "error", "7-12",
    [("prop", .text "P"), ("asserts", .text "u2"), ("denies", .text "u1")])]
#guard (dialecticFindings (walk (reporting .no [{ unit "u2" 7 12 with props := ["P"] }]))).map
    (·.message) =
  ["The author is committed to P \"A view.\" and to its denial: the unit u2 asserts it, and " ++
   "the unit u1 denies it."]
-- The denial can be the later one, and it can be a unit with the force `deny`.
#guard ((dialecticFindings (walk
    { reader, units := [{ unit "u1" 0 5 with props := ["P"] },
                        { unit "u2" 7 12 with force := .deny, props := ["P"] }]
      map := { thesis := some "Z" } })).map shown) =
  [("READ-COMMIT-CLASH", "error", "7-12",
    [("prop", .text "P"), ("asserts", .text "u1"), ("denies", .text "u2")])]
-- A supposition commits the author to nothing outright: to suppose a proposition and then to
-- deny it is the form of an argument, and no clash.
#guard dialecticFindings (walk
    { reader, units := [{ unit "s1" 0 5 with force := .suppose, props := ["P"] },
                        { unit "u2" 7 12 with force := .deny, props := ["P"] }]
      map := { thesis := some "Z" } }) = []
#guard dialecticFindings (walk
    { reader, units := [{ unit "s1" 0 5 with force := .suppose, props := ["P"] },
                        { unit "u2" 7 12 with force := .deny, ctx := .within "s1", props := ["P"] },
                        { unit "u3" 13 16 with props := ["P"] }]
      map := { thesis := some "Z" } }) = []
-- The denial of another holder is no denial of the author, and one proposition has one
-- finding.
#guard dialecticFindings (walk
    { reader, units := [{ unit "u1" 0 5 with props := ["P"] },
                        { unit "u2" 7 12 with force := .deny, holder := .named "smith", props := ["P"] }]
      map := { thesis := some "Z" } }) = []
#guard ((dialecticFindings (walk
    { reader, units := [{ unit "u1" 0 5 with props := ["P"] },
                        { unit "u2" 7 12 with force := .deny, props := ["P"] },
                        { unit "u3" 13 16 with props := ["P"] },
                        { unit "u4" 17 20 with force := .deny, props := ["P"] }]
      map := { thesis := some "Z" } })).map shown) =
  [("READ-COMMIT-CLASH", "error", "7-12",
    [("prop", .text "P"), ("asserts", .text "u1"), ("denies", .text "u2")])]

/-! ## Commitments that the logic refutes -/

/-- A reading in which the author asserts `P`, denies `Q` and asserts `R`. -/
def three : Reading :=
  { reader, units := [{ unit "u1" 0 5 with props := ["P"] },
                      { unit "u2" 7 12 with force := .deny, props := ["Q"] },
                      { unit "u3" 13 16 with props := ["R"] }]
    map := { props := [{ id := "P", gloss := "A view." }], thesis := some "Z" } }

-- The logic refutes the commitments with a form: an error at the last unit that makes one
-- of them. The message names each commitment, and a denial as a denial.
#guard (dialecticFindings { walk three with
    clash := some { claims := [("P", true), ("Q", false)], how := "table" } }).map shown =
  [("READ-COMMIT-CLASH", "error", "7-12",
    [("props", .texts ["P"]), ("denied", .texts ["Q"]), ("by", .text "table")])]
#guard (dialecticFindings { walk three with
    clash := some { claims := [("P", true), ("Q", false), ("R", true)], how := "script" } }).map
    (fun finding => (finding.place.map (·.span.start), finding.message)) =
  [(some 13,
    "The forms of the commitments of the author are inconsistent: no situation makes each " ++
    "of them true. The author asserts P \"A view.\" and R, and denies Q.")]
#guard (dialecticFindings { walk three with
    clash := some { claims := [("P", true), ("R", true)], how := "table" } }).map (·.message) =
  ["The forms of the commitments of the author are inconsistent: no situation makes each " ++
   "of them true. The author asserts P \"A view.\" and R."]
-- Commitments with a modal form: the message and the evidence have the frame conditions
-- that the answer assumes.
#guard (dialecticFindings { walk three with
    clash := some { claims := [("P", true), ("R", true)], how := "script"
                    frames := [("know", "S5")] } }).map
    (fun finding => (finding.message, finding.evidence.lookup "frames")) =
  [("The forms of the commitments of the author are inconsistent: no situation makes each " ++
    "of them true. The author asserts P \"A view.\" and R. The answer assumes the frame " ++
    "condition S5 for the modality know.", some (.texts ["know S5"]))]
#guard (dialecticFindings { walk three with
    clash := some { claims := [("P", true), ("R", true)], how := "table"
                    frames := [("know", "S5"), ("may", "K")] } }).all fun finding =>
  finding.message.endsWith ("The answer assumes these frame conditions: S5 for the modality " ++
    "know and K for the modality may.")
-- With no such answer of the logic, the reading has no finding.
#guard dialecticFindings (walk three) = []
-- A proposition and its denial have the finding of the two units only.
#guard ((dialecticFindings { walk (reporting .no [{ unit "u2" 7 12 with props := ["P"] }]) with
    clash := some { claims := [("P", true), ("P", false)], how := "table" } }).map shown) =
  [("READ-COMMIT-CLASH", "error", "7-12",
    [("prop", .text "P"), ("asserts", .text "u2"), ("denies", .text "u1")])]
#guard (dialecticFindings { walk three with
    clash := some { claims := [("P", true), ("Q", false)], how := "table" } }).all fun finding =>
  finding.repairs == repairsOf "READ-COMMIT-CLASH" && finding.readers == ["b1"]

/-! ## Each finding -/

#guard (dialecticFindings (walk (objecting false false)) ++
    dialecticFindings (walk (reporting .unclear)) ++
    dialecticFindings (walk (reporting .no [{ unit "u2" 7 12 with props := ["P"] }]))).all
  fun finding =>
    finding.readers == ["b1"] && !finding.repairs.isEmpty &&
      finding.repairs == repairsOf finding.check
#guard ["READ-OBJ-OPEN", "READ-ATTR-UNCLEAR", "READ-COMMIT-CLASH"].all fun check =>
  checks.contains check

/-! ## The kernel evaluates the checks -/

example : (dialecticFindings (walk (objecting false false))).map (·.check) = ["READ-OBJ-OPEN"] := by
  decide +kernel

end BarocoTest.State.Dialectic
