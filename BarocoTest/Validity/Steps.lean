import Baroco.Validity.Steps
import BarocoTest.Logic.Verdict
import BarocoTest.Read.Wf

/-!
# Tests for `Baroco.Validity.Steps`
-/

namespace BarocoTest.Validity.Steps

open Baroco
open Baroco.Read
open Baroco.Logic (Form Runs)
open Baroco.Validity
open BarocoTest.Read.Wf (mapped entry sig blocks)
open BarocoTest.Logic.Verdict (noRun proved failed)

/-- The forms of the worked example of the specification, appendix C. The signature has the
predicates `Before`, `Causes` and `Event`, with the numbers 0, 1 and 2. -/
def forms : Forms :=
  { sig
    props :=
      [{ prop := "C1", text := some "ex c. all e. Event(e) -> Causes(c, e)"
         liberties := [.tenseDropped], lex := [entry "Causes" 11 12, entry "Event" 13 14] },
       { prop := "C2", text := some "ex x. all y. y != x -> Before(x, y)"
         liberties := [.tenseDropped], lex := [entry "Before" 29 31] },
       { prop := "P1", text := some "all e. Event(e) -> ex c. Causes(c, e)"
         alts := [{ text := "ex c. all e. Event(e) -> Causes(c, e)", status := .live }]
         liberties := [.tenseDropped], lex := [entry "Event" 1 2, entry "Causes" 2 5] },
       { prop := "P2"
         text := some "all c. (all e. Event(e) -> Causes(c, e)) -> all y. y != c -> Before(c, y)"
         liberties := [.tenseDropped, .donkeyAsUniversal, .conditionalAsMaterial]
         lex := [entry "Causes" 17 18, entry "Event" 19 20, entry "Before" 22 24] }] }

/-- The reading of the worked example with its map and its forms. -/
def worked : Reading := { mapped with forms }

/-- The reading with other forms of its propositions: `change` gives the new form of a
proposition, or nothing for a proposition with no form. -/
def withForms (change : PropForm → Option PropForm) : Reading :=
  { worked with forms := { forms with props := forms.props.filterMap change } }

/-- The reading with no form of the propositions `props`. -/
def without (props : List String) : Reading :=
  withForms fun form => if props.contains form.prop then none else some form

/-- `ex c. all e. Event(e) -> Causes(c, e)`: one thing caused each event. -/
def oneCausedEach : Form := .ex (.all (.imp (.atom 2 [.var 0]) (.atom 1 [.var 1, .var 0])))

/-- `all c. (all e. Event(e) -> Causes(c, e)) -> all y. y != c -> Before(c, y)`. -/
def causeIsFirst : Form :=
  .all (.imp (.all (.imp (.atom 2 [.var 0]) (.atom 1 [.var 1, .var 0])))
    (.all (.imp (Form.ne (.var 0) (.var 1)) (.atom 0 [.var 1, .var 0]))))

/-- `ex x. all y. y != x -> Before(x, y)`: one thing existed before each other thing. -/
def oneIsFirst : Form := .ex (.all (.imp (Form.ne (.var 0) (.var 1)) (.atom 0 [.var 1, .var 0])))

/-- The forms of the premises and of the conclusion of the second step. -/
def second : Option (List Form × Form) :=
  ((resultsOf noRun worked).find? (·.step.id == "s2")).bind (·.awaits)

/-- The server has the run `run` of the proof file of the second step. -/
def secondRun (run : Logic.Run) : Runs := fun Γ φ => if some (Γ, φ) == second then some run else none

/-- The id, the verdict, the certificate, the stage and the consistency of each result. -/
def shown (results : List StepResult) :
    List (String × String × Option String × Option String × Option String) :=
  results.map fun result =>
    (result.step.id, result.verdictName, result.certificate?, result.stage?, result.consistency?)

-- The reading of the tests is well-formed.
#guard validate blocks worked = []

/-! ## The form of a proposition -/

#guard formOf? worked "C1" = some oneCausedEach && formOf? worked "C2" = some oneIsFirst
#guard formOf? worked "P1" =
  some (.all (.imp (.atom 2 [.var 0]) (.ex (.atom 1 [.var 0, .var 1]))))
-- A proposition with no form, a proposition that the reader cannot state in the language,
-- and a text that is no form have no form.
#guard (formOf? worked "P9").isNone && (formOf? (without ["P1"]) "P1").isNone
#guard (formOf? (withForms fun form => some { form with text := none }) "P1").isNone
#guard (formOf? (withForms fun form => some { form with text := some "Event(e)" }) "P1").isNone

/-! ## The steps of the worked example -/

-- The first step is not valid, and the second step waits for its proof.
#guard shown (resultsOf noRun worked) =
  [("s1", "invalid", some "model", none, some "consistent"),
   ("s2", "unknown", none, some "pending", some "consistent")]
#guard ((resultsOf noRun worked).map (·.awaits)) =
  [none, some ([oneCausedEach, causeIsFirst], oneIsFirst)]
-- The countermodel of the first step has two things.
#guard ((resultsOf noRun worked).filterMap (·.countermodel?)).map (·.n + 1) = [2]
-- With a run that proves its file, the second step is valid. With a run that proves
-- nothing, it has no verdict.
#guard shown (resultsOf (secondRun proved) worked) =
  [("s1", "invalid", some "model", none, some "consistent"),
   ("s2", "valid", some "script", none, some "consistent")]
#guard (shown (resultsOf (secondRun failed) worked)).map (·.2) =
  [("invalid", some "model", none, some "consistent"),
   ("unknown", none, some "budget", some "consistent")]
#guard ((resultsOf (secondRun proved) worked).map (·.awaits)) = [none, none]
-- Each result has the liberties of the forms of its step, in the order of the step, each
-- one time.
#guard (resultsOf noRun worked).map (·.liberties) =
  [[.tenseDropped], [.tenseDropped, .donkeyAsUniversal, .conditionalAsMaterial]]

/-! ## The steps that have a verdict -/

-- Only a step that the text presents as necessary has a verdict.
#guard resultsOf noRun { worked with map := { worked.map with
    steps := worked.map.steps.map fun step => { step with mode := .defeasible } } } = []
#guard (resultsOf noRun { worked with map := { worked.map with
    steps := worked.map.steps.map fun step =>
      if step.id == "s1" then { step with mode := .defeasible } else step } }).map (·.step.id) =
  ["s2"]
-- A reading with no step, and a reading with no map, have no result.
#guard resultsOf noRun { worked with map := { worked.map with steps := [] } } = []
#guard resultsOf noRun { reader := worked.reader } = []

/-! ## Propositions with no form -/

-- A step with a proposition that has no form has no verdict. The result names these
-- propositions in the order of the step: the premises, and then the conclusion.
#guard shown (resultsOf noRun (without ["C1"])) =
  [("s1", "unknown", none, some "unformalised", none),
   ("s2", "unknown", none, some "unformalised", none)]
#guard (resultsOf noRun (without ["C1"])).map (·.judged) =
  [.unformalised ["C1"], .unformalised ["C1"]]
#guard (resultsOf noRun (without ["C2", "P2", "P1"])).map (·.judged) =
  [.unformalised ["P1"], .unformalised ["P2", "C2"]]
#guard (resultsOf noRun { worked with forms := {} }).map (·.judged) =
  [.unformalised ["P1", "C1"], .unformalised ["C1", "P2", "C2"]]
#guard ((resultsOf noRun (without ["C1"])).map (·.awaits)) = [none, none]
-- A proposition that the reader cannot state in the language has no form.
#guard ((resultsOf noRun (withForms fun form => some
    (if form.prop == "P2" then { prop := "P2", text := none, reason := "an attitude" } else form))).map
    (·.judged)).drop 1 = [.unformalised ["P2"]]
-- The liberties are those of the forms that the step has.
#guard (resultsOf noRun (without ["P2"])).map (·.liberties) = [[.tenseDropped], [.tenseDropped]]

/-! ## Other verdicts -/

/-- The reading with the text `text` as the form of the first premise. -/
def premise (text : String) : Reading :=
  withForms fun form => some (if form.prop == "P1" then { form with text := some text } else form)

-- With the other form of its premise, the first step is valid by the truth table.
#guard (shown (resultsOf noRun (premise "ex c. all e. Event(e) -> Causes(c, e)"))).take 1 =
  [("s1", "valid", some "table", none, some "consistent")]
-- A premise with no model: the step is valid for a trivial reason.
#guard (shown (resultsOf noRun (premise "false"))).take 1 =
  [("s1", "valid", some "trivial", none, some "inconsistent")]
-- A premise with a modal operator: this build has no check for the step.
#guard (shown (resultsOf noRun (premise "box (all e. Event(e))"))).take 1 =
  [("s1", "unknown", none, some "unsupported", some "unknown")]

/-! ## The kernel evaluates the results -/

example : (shown (resultsOf noRun worked)).map (·.2.1) = ["invalid", "unknown"] := by
  decide +kernel

end BarocoTest.Validity.Steps
