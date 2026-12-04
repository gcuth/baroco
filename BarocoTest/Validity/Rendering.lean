import Baroco.Validity.Rendering
import BarocoTest.Validity.Check

/-!
# Tests for `Baroco.Validity.Rendering`
-/

namespace BarocoTest.Validity.Rendering

open Baroco
open Baroco.Read
open Baroco.Validity
open BarocoTest.Logic.Verdict (noRun)
open BarocoTest.Validity.Steps (worked without doc premise)
open BarocoTest.Validity.Check (found)

/-- The proposition, the ids of the units and the words of each rendering. -/
def shown (renderings : List Rendering) : List (String × List String × String) :=
  renderings.map fun rendering => (rendering.prop, rendering.units.map (·.id), rendering.say)

-- Each proposition with a form has its form in words, in the order of the text of its first
-- unit.
#guard shown (renderingsOf doc worked) =
  [("P1", ["u1"], "for each thing x: if x is an event, then (for some thing y: y caused x)"),
   ("C1", ["u2"], "for some thing x: for each thing y: if y is an event, then x caused y"),
   ("P2", ["u3"],
    "for each thing x: if (for each thing y: if y is an event, then x caused y), then (for " ++
    "each thing y: if y is not x, then x existed before y)"),
   ("C2", ["u4"], "for some thing x: for each thing y: if y is not x, then x existed before y")]
-- A proposition with no form, and a proposition with a text that is no form, have none.
#guard (shown (renderingsOf doc (without ["C1", "P2"]))).map (·.1) = ["P1", "C2"]
#guard (shown (renderingsOf doc (premise "Event(e)"))).map (·.1) = ["C1", "P2", "C2"]
#guard renderingsOf doc { worked with forms := {} } = []
-- A proposition that two units express has the two units, and a proposition that no unit
-- expresses is after each other one.
#guard (shown (renderingsOf doc { worked with units := worked.units.map fun unit =>
    if unit.id == "u1" then { unit with props := ["C2"] } else unit })).map
    (fun rendering => (rendering.1, rendering.2.1)) =
  [("C2", ["u1", "u4"]), ("C1", ["u2"]), ("P2", ["u3"]), ("P1", [])]
-- What tier T4 knows of a reading has the renderings.
#guard (validityOf doc found noRun worked).renderings = renderingsOf doc worked

/-! ## The reviews of the forms -/

/-- The words of the form of the first premise of the worked example. -/
def firstSay : String := "for each thing x: if x is an event, then (for some thing y: y caused x)"

/-- The reading of a reader `name` with the reviews `reviews`. -/
def reviewer (reviews : List Review) (name : String := "r1") : Reading :=
  { reader := { worked.reader with id := name, role := .formaliser }, reviews }

/-- A review of a form of the reader `b1`. -/
def review (prop say : String) (answer : ReviewAnswer) (note : String := "") : Review :=
  { reader := "b1", prop, say, answer, note }

/-- The reviewer, the proposition, the answer and the mark of a current review, for each
review. -/
def reviewed (reviews : List Reviewed) : List (String × String × String × Bool) :=
  reviews.map fun found =>
    (found.reviewer, found.review.prop, found.review.answer.name, found.current)

-- A review is current if its words are the words of the form that the proposition has. A
-- review of another form, of a proposition with no form and of another reader is not.
#guard reviewed (reviewsOf worked (renderingsOf doc worked)
    [reviewer [review "P1" firstSay .more, review "C1" "another form" .same,
               review "P9" "a form" .less,
               { review "P2" "a form" .same with reader := "b7" }],
     reviewer [review "P1" firstSay .same] "r2"]) =
  [("r1", "P1", "more", true), ("r1", "C1", "same", false), ("r1", "P9", "less", false),
   ("r2", "P1", "same", true)]
#guard reviewsOf worked (renderingsOf doc worked) [] = []

/-- The findings of `LOG-ROUNDTRIP` of the worked example with the readings `others`. -/
def roundtrips (others : List Reading) : List Report.Finding :=
  (validityOf doc found noRun worked {} others).findings.filter (·.check == "LOG-ROUNDTRIP")

-- An answer other than `same` to a current review is a finding at the first unit of the
-- proposition. It rests on the two readers, and it has the note of the reviewer.
#guard (roundtrips [reviewer [review "P1" firstSay .more "The sentence has no word for it."]]).map
    (fun finding => (finding.severity.toString, BarocoTest.Validity.Check.wordsOf finding,
      finding.message, finding.readers)) =
  [("warn", "p01 [0, 5)",
    "The form of P1 \"Each event has some cause.\" says more than its words, for the reader " ++
    s!"r1. The form in words: \"{firstSay}\". The reader says: \"The sentence has no word " ++
    "for it.\"",
    ["b1", "r1"])]
#guard (roundtrips [reviewer [review "P1" firstSay .more]]).map (·.evidence) =
  [[("prop", .text "P1"), ("answer", .text "more"), ("reviewer", .text "r1"),
    ("say", .text firstSay)]]
#guard (roundtrips [reviewer [review "P1" firstSay .less]]).map (·.message) =
  ["The form of P1 \"Each event has some cause.\" says less than its words, for the reader " ++
   s!"r1. The form in words: \"{firstSay}\"."]
#guard ((roundtrips [reviewer [review "P1" firstSay .different]]).map
    fun finding => (finding.message.splitOn ", for").headD "") =
  ["The form of P1 \"Each event has some cause.\" says another thing than its words"]
#guard (roundtrips [reviewer [review "P1" firstSay .less]]).all fun finding =>
  finding.repairs == repairsOf "LOG-ROUNDTRIP" && !finding.repairs.isEmpty
-- The answer `same`, and a review of another form, give no finding.
#guard roundtrips [reviewer [review "P1" firstSay .same, review "C1" "another form" .more]] = []
-- Each reviewer has a finding of its own.
#guard ((roundtrips [reviewer [review "P1" firstSay .more],
                     reviewer [review "P1" firstSay .less] "r2"]).map (·.readers)) =
  [["b1", "r1"], ["b1", "r2"]]
-- What tier T4 knows of a reading has the reviews.
#guard reviewed (validityOf doc found noRun worked {}
    [reviewer [review "P1" firstSay .more]]).reviews = [("r1", "P1", "more", true)]

example : (renderingsOf doc worked).length = 4 := by decide +kernel

end BarocoTest.Validity.Rendering
