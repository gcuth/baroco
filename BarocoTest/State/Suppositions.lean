import Baroco.State.Check
import BarocoTest.State.Step

/-!
# Tests for `Baroco.State.Suppositions`
-/

namespace BarocoTest.State.Suppositions

open Baroco
open Baroco.Source
open Baroco.Read
open Baroco.Report
open Baroco.State
open BarocoTest.State.Step (unit reader step)

/-- The document of the tests. The checks read no word of it. -/
def doc : Doc :=
  Doc.of (segment ("Suppose that the mind is a machine. Then the mind follows rules. So if the " ++
    "mind is a machine, it follows rules. The mind follows rules.").toList) { classes := [] }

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

/-- A step in the context of the supposition `s1`. -/
def inner (id : String) (prems : List String) (concl : String) : Arg.Step :=
  { step id prems concl with ctx := .within "s1" }

/-- A reading with a supposition `s1` of the proposition `M`, a unit in its context that
expresses `F`, and the units `more` after it. The step `i1` is in the context of the
supposition, and the map has the steps `steps` too. -/
def supposing (more : List TextUnit) (steps : List Arg.Step) : Reading :=
  { reader
    units := [{ unit "s1" 0 7 with force := .suppose, props := ["M"] },
              { unit "u2" 8 13 with ctx := .within "s1", props := ["F"] }] ++ more
    map := { props := ["M", "F", "C"].map fun id => { id, gloss := s!"The claim {id}." }
             steps := inner "i1" ["M"] "F" :: steps, thesis := some "C" } }

/-- A unit after the supposition, in the root context, that expresses the propositions
`props`. -/
def after (props : List String) (id : String := "u3") : TextUnit :=
  { unit id 14 25 with props }

/-! ## A supposition that the text does not use -/

-- A step outside the supposition draws a conclusion from what the text has inside it: the
-- supposition is discharged.
#guard suppositionFindings (walk (supposing [after ["C"]] [step "o1" ["F"] "C"])) = []
#guard suppositionFindings (walk (supposing [after ["C"]] [step "o1" ["M"] "C"])) = []
-- No step outside the supposition uses it: a warning at the unit of the supposition.
#guard (suppositionFindings (walk (supposing [after ["C"]] [step "o1" ["X"] "C"]))).map shown =
  [("READ-SUPP-OPEN", "warn", "0-7", [("unit", .text "s1")])]
#guard (suppositionFindings (walk (supposing [after ["C"]] []))).map (·.message) =
  ["The text supposes this, and no step outside the supposition draws a conclusion from it."]
-- A step in the context of the supposition does not discharge it. Its conclusion is inside
-- the supposition, so the unit that asserts this conclusion outside is a second fault.
#guard ((suppositionFindings (walk (supposing [after ["C"]] [inner "i2" ["F"] "C"]))).map
    (·.check)) = ["READ-SUPP-OPEN", "READ-SUPP-LEAK"]
#guard ((suppositionFindings (walk (supposing [after ["X"]] [inner "i2" ["F"] "C"]))).map
    (·.check)) = ["READ-SUPP-OPEN"]
-- A text that ends in a supposition leaves it open: the step that uses it draws no
-- conclusion in the text.
#guard ((suppositionFindings (walk (supposing [] [step "o1" ["F"] "C"]))).map shown) =
  [("READ-SUPP-OPEN", "warn", "0-7", [("unit", .text "s1")])]
#guard ((suppositionFindings (walk (supposing [] [step "o1" ["F"] "C"]))).map (·.message)) =
  ["The text supposes this, and the supposition is open at the end of the text."]
-- A reading that gives no proposition to the units of a supposition says nothing of what
-- the supposition supports: the supposition is open only at the end of the text.
#guard suppositionFindings (walk
    { reader, units := [{ unit "s1" 0 7 with force := .suppose },
                        { unit "u2" 8 13 with ctx := .within "s1" }, unit "u3" 14 25] }) = []
#guard ((suppositionFindings (walk
    { reader, units := [{ unit "s1" 0 7 with force := .suppose },
                        { unit "u2" 8 13 with ctx := .within "s1" }] })).map (·.check)) =
  ["READ-SUPP-OPEN"]

/-! ## A supposition in a supposition -/

/-- A reading with the supposition `s2` in the context of the supposition `s1`. The unit `u3`
is in the context of `s2`, and the unit `u4` is in the context of `s1` again. -/
def nested (steps : List Arg.Step) : Reading :=
  { reader
    units := [{ unit "s1" 0 7 with force := .suppose, props := ["M"] },
              { unit "s2" 8 10 with force := .suppose, ctx := .within "s1", props := ["N"] },
              { unit "u3" 10 13 with ctx := .within "s2", props := ["F"] },
              { unit "u4" 14 20 with ctx := .within "s1", props := ["G"] },
              { unit "u5" 20 25 with props := ["C"] }]
    map := { steps, thesis := some "C" } }

-- A step in the context of the outer supposition discharges the inner one, and a step in
-- the root context discharges the outer one. A proposition of the inner supposition is in
-- the outer one too.
#guard suppositionFindings (walk (nested [{ step "a" ["F"] "G" with ctx := .within "s1" },
                                           step "b" ["G"] "C"])) = []
#guard suppositionFindings (walk (nested [{ step "a" ["F"] "G" with ctx := .within "s1" },
                                           step "b" ["F"] "C"])) = []
#guard ((suppositionFindings (walk (nested [step "b" ["G"] "C"]))).map shown) =
  [("READ-SUPP-OPEN", "warn", "8-10", [("unit", .text "s2")])]
-- A step in the context of the inner supposition gives its conclusion to this supposition:
-- the unit of the outer supposition that asserts the conclusion takes it out.
#guard ((suppositionFindings (walk (nested [{ step "a" ["F"] "G" with ctx := .within "s2" },
                                             step "b" ["G"] "C"]))).map shown) =
  [("READ-SUPP-LEAK", "error", "14-20", [("unit", .text "s2"), ("prop", .text "G")])]

/-! ## A proposition that leaves its supposition -/

-- The author asserts outside the supposition what the text has only inside it: an error at
-- the unit that asserts it.
#guard (suppositionFindings (walk (supposing [after ["F"]] [step "o1" ["F"] "C"]))).map shown =
  [("READ-SUPP-LEAK", "error", "14-25", [("unit", .text "s1"), ("prop", .text "F")])]
#guard (suppositionFindings (walk (supposing [after ["F"]] [step "o1" ["F"] "C"]))).map
    (·.message) =
  ["The author asserts F \"The claim F.\" here, outside the supposition of the unit s1, and " ++
   "the text has it only inside that supposition: p01 [0, 7) \"Suppose that the mind is a " ++
   "machine\"."]
-- The supposed proposition itself is inside the supposition.
#guard ((suppositionFindings (walk (supposing [after ["M"]] [step "o1" ["F"] "C"]))).map shown) =
  [("READ-SUPP-LEAK", "error", "14-25", [("unit", .text "s1"), ("prop", .text "M")])]
-- A step outside the supposition that concludes the proposition gives it a ground there, and
-- so does an example.
#guard suppositionFindings (walk (supposing [after ["F"]]
    [step "o1" ["F"] "C", step "o2" ["X"] "F"])) = []
#guard suppositionFindings (walk
    { supposing [after ["F"], { unit "u4" 26 30 with props := ["K"] }] [step "o1" ["F"] "C"] with
      answers := [(⟨⟨1⟩, .conn, 26⟩, .given (.relation .instance [.unit "u4"] (.unit "u3")))] }) = []
-- A unit before the supposition, a unit of another holder and a unit with another force do
-- not assert the proposition outside it.
#guard suppositionFindings (walk
    { reader
      units := [{ unit "u0" 0 3 with props := ["F"] },
                { unit "s1" 3 7 with force := .suppose, props := ["M"] },
                { unit "u2" 8 13 with ctx := .within "s1", props := ["F"] }, after ["C"]]
      map := { steps := [inner "i1" ["M"] "F", step "o1" ["F"] "C"], thesis := some "C" } }) = []
#guard suppositionFindings (walk (supposing
    [{ after ["F"] with holder := .named "smith" }] [step "o1" ["F"] "C"])) = []
#guard suppositionFindings (walk (supposing
    [{ after ["F"] with force := .deny }] [step "o1" ["F"] "C"])) = []
-- One finding for a proposition and a supposition, at the first unit that asserts it.
#guard ((suppositionFindings (walk (supposing [after ["F"], after ["F"] "u4"]
    [step "o1" ["F"] "C"]))).map (·.check)) = ["READ-SUPP-LEAK"]
-- A proposition of an inner supposition that the outer supposition asserts leaves the inner
-- one.
#guard ((suppositionFindings (walk
    { nested [{ step "a" ["F"] "G" with ctx := .within "s1" }, step "b" ["G"] "C"] with
      units := (nested []).units.map fun found =>
        if found.id == "u4" then { found with props := ["G", "N"] } else found })).map shown) =
  [("READ-SUPP-LEAK", "error", "14-20", [("unit", .text "s2"), ("prop", .text "N")])]

/-! ## Each finding -/

#guard (suppositionFindings (walk (supposing [after ["F"]] []))).all fun finding =>
  finding.readers == ["b1"] && !finding.repairs.isEmpty &&
    finding.repairs == repairsOf finding.check
#guard ["READ-SUPP-OPEN", "READ-SUPP-LEAK"].all fun check => checks.contains check

/-! ## The kernel evaluates the checks -/

example : (suppositionFindings (walk (supposing [after ["F"]] []))).map (·.check) =
    ["READ-SUPP-OPEN", "READ-SUPP-LEAK"] := by decide +kernel

end BarocoTest.State.Suppositions
