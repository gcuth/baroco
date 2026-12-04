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

example : (renderingsOf doc worked).length = 4 := by decide +kernel

end BarocoTest.Validity.Rendering
