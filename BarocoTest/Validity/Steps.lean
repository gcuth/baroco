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
open BarocoTest.Logic.Search (letter)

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
         alts := [{ text := "ex c. all e. Event(e) -> Causes(c, e)", status := .remote }]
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
def second : List Form × Form := ([oneCausedEach, causeIsFirst], oneIsFirst)

/-- The server has the run `run` of each of the proof files `files`: a file is given by the
premises and the conclusion that it states. -/
def runsOf (files : List (List Form × Form)) (run : Logic.Run) : Runs :=
  fun premises conclusion => if files.contains (premises, conclusion) then some run else none

/-- The server has the run `run` of the proof file of the second step. -/
def secondRun (run : Logic.Run) : Runs := runsOf [second] run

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
#guard ((resultsOf noRun worked).map (·.awaited)) = [[], [second]]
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
#guard ((resultsOf (secondRun proved) worked).map (·.awaited)) = [[], []]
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
#guard ((resultsOf noRun (without ["C1"])).map (·.awaited)) = [[], []]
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

/-! ## The need for each premise of a valid step -/

/-- The reading with the steps `steps` in its map. -/
def stepped (steps : List Arg.Step) (subject : Reading := worked) : Reading :=
  { subject with map := { subject.map with steps } }

/-- A step that the text presents as necessary, with no marker. -/
def step (id : String) (prems : List String) (concl : String) : Arg.Step :=
  { id, prems, concl, mode := .deductive, marker := none, ctx := .root }

/-- For each premise of each result: the proposition, and what the checks know of the need
for it. -/
def needs (results : List StepResult) : List (List (String × String)) :=
  results.map fun result => result.needs.map fun item =>
    (item.prop, match item.need with
      | .needed _ => "needed"
      | .idle .table => "idle by the table"
      | .idle .script => "idle by a proof"
      | .unknown _ => "unknown")

-- The conclusion of the second step needs each of its two premises: a model makes the other
-- premise true and the conclusion false, so the procedure waits for no file.
#guard needs (resultsOf (secondRun proved) worked) = [[], [("C1", "needed"), ("P2", "needed")]]
-- Only a valid step has an answer for its premises.
#guard needs (resultsOf noRun worked) = [[], []]
#guard needs (resultsOf (secondRun failed) worked) = [[], []]
#guard needs (resultsOf noRun (premise "false")) = [[], []]

/-- The reading with a second conclusion that says less: one thing caused each event, or one
thing existed before each other thing. -/
def weaker : Reading :=
  withForms fun form => some <|
    if form.prop == "C2" then
      { form with text := some ("(ex c. all e. Event(e) -> Causes(c, e)) | " ++
                                "(ex x. all y. y != x -> Before(x, y))") }
    else form

-- The truth table shows the second step with the first premise only: the conclusion does
-- not need the second premise.
#guard needs (resultsOf noRun weaker) = [[], [("C1", "needed"), ("P2", "idle by the table")]]
#guard (resultsOf noRun weaker).map (·.idle) = [[], ["P2"]]
#guard (resultsOf noRun weaker).map (·.awaited) = [[], []]

/-- The second step with a third premise. -/
def third : Arg.Step := step "s3" ["C1", "P2", "P1"] "C2"

/-- The forms of the premises and of the conclusion of the step with a third premise. -/
def thirdGoal : List Form × Form :=
  ([oneCausedEach, causeIsFirst, .all (.imp (.atom 2 [.var 0]) (.ex (.atom 1 [.var 0, .var 1])))],
   oneIsFirst)

-- The step with a third premise waits for its own proof first. With this proof, it waits
-- for the proof that its first two premises are enough. With the two proofs, the
-- conclusion does not need the third premise.
#guard (resultsOf noRun (stepped [third])).map (·.awaited) = [[thirdGoal]]
#guard needs (resultsOf (runsOf [thirdGoal] proved) (stepped [third])) =
  [[("C1", "needed"), ("P2", "needed"), ("P1", "unknown")]]
#guard (resultsOf (runsOf [thirdGoal] proved) (stepped [third])).map (·.awaited) = [[second]]
#guard needs (resultsOf (runsOf [thirdGoal, second] proved) (stepped [third])) =
  [[("C1", "needed"), ("P2", "needed"), ("P1", "idle by a proof")]]
#guard (resultsOf (runsOf [thirdGoal, second] proved) (stepped [third])).map (·.idle) = [["P1"]]
#guard (resultsOf (runsOf [thirdGoal, second] proved) (stepped [third])).map (·.awaited) = [[]]
-- A premise that the step names two times is one premise.
#guard needs (resultsOf (secondRun proved) (stepped [step "s2" ["C1", "P2", "C1"] "C2"])) =
  [[("C1", "needed"), ("P2", "needed")]]

/-! ## A conclusion that repeats a premise -/

-- With the other form of its premise, the conclusion of the first step has the form of the
-- premise. The names of the bound variables do not change a form.
#guard ((resultsOf noRun (premise "ex c. all e. Event(e) -> Causes(c, e)")).map (·.repeats)).take 1 =
  [["P1"]]
#guard ((resultsOf noRun (premise "ex x. all y. Event(y) -> Causes(x, y)")).map (·.repeats)).take 1 =
  [["P1"]]
-- A conclusion that is one of the premises.
#guard (resultsOf noRun (stepped [step "s1" ["P1", "C1"] "C1"])).map (·.repeats) = [["C1"]]
-- Such a step has no answer for its premises: the premise that the conclusion repeats is
-- enough.
#guard needs (resultsOf noRun (stepped [step "s1" ["P1", "C1"] "C1"])) = [[]]
#guard (resultsOf noRun (stepped [step "s1" ["P1", "C1"] "C1"])).map (·.idle) = [[]]
-- A step that is not valid, and a step with no verdict, repeat nothing.
#guard (resultsOf noRun worked).map (·.repeats) = [[], []]
#guard (resultsOf (secondRun proved) worked).map (·.repeats) = [[], []]

/-! ## The bridge premises of a step that is not valid -/

/-- The reading of the worked example with the bridge premises `texts` for its first
step. -/
def bridged (texts : List String) (subject : Reading := worked) : Reading :=
  { subject with forms := { subject.forms with bridges := [("s1", texts)] } }

/-- What the tier knows of each bridge premise of the first step. -/
def outcomes (runs : Runs) (subject : Reading) : List BridgeOutcome :=
  ((resultsOf runs subject).take 1).flatMap fun result => result.bridges.map (·.outcome)

/-- One thing causes each thing that some thing causes. -/
def shared : String := "ex c. all e. (ex d. Causes(d, e)) -> Causes(c, e)"

/-- The form of the bridge premise `shared`. -/
def sharedForm : Form :=
  .ex (.all (.imp (.ex (.atom 1 [.var 0, .var 1])) (.atom 1 [.var 1, .var 0])))

/-- The premise of the first step, and its form. -/
def eachHasACause : Form := .all (.imp (.atom 2 [.var 0]) (.ex (.atom 1 [.var 0, .var 1])))

-- A bridge premise that is the conclusion of the step, or the conditional from the
-- premises to the conclusion, is the step itself as a premise: the tier asks nothing more.
#guard outcomes noRun (bridged ["ex c. all e. Event(e) -> Causes(c, e)"]) = [.trivial]
#guard outcomes noRun (bridged ["(all e. Event(e) -> ex c. Causes(c, e)) -> " ++
                                "ex c. all e. Event(e) -> Causes(c, e)"]) = [.trivial]
#guard isStepItself [letter 0, .and (letter 1) (letter 2)] (letter 3)
  (.imp (.and (.and (letter 2) (letter 0)) (letter 1)) (letter 3))
#guard !isStepItself [letter 0, letter 1] (letter 3) (.imp (letter 0) (letter 3))
#guard !isStepItself [letter 0] (letter 3) (.imp (.and (letter 0) (letter 1)) (letter 3))
#guard !isStepItself [letter 0] (letter 3) (.imp (letter 0) (letter 1))
#guard isStepItself [] (letter 3) (letter 3) && !isStepItself [] (letter 3) (letter 0)
-- The truth table shows the step with a bridge premise that has the conclusion as a part.
#guard outcomes noRun (bridged ["(ex c. all e. Event(e) -> Causes(c, e)) & (ex e. Event(e))"]) =
  [.closes]
-- A bridge premise that does not close the gap: a countermodel of the step makes it true.
#guard outcomes noRun (bridged ["ex e. Event(e)"]) = [.stays]
-- A bridge premise that the premises of the step deny.
#guard outcomes noRun (bridged ["~(all e. Event(e) -> ex c. Causes(c, e))"]) = [.clashes]
-- A bridge premise that needs a proof: the result waits for the proof file of the step with
-- one premise more.
#guard outcomes noRun (bridged [shared]) = [.unknown]
#guard ((resultsOf noRun (bridged [shared])).take 1).map (·.awaited) =
  [[([eachHasACause, sharedForm], oneCausedEach)]]
#guard outcomes (runsOf [([eachHasACause, sharedForm], oneCausedEach)] proved) (bridged [shared]) =
  [.closes]
#guard outcomes (runsOf [([eachHasACause, sharedForm], oneCausedEach)] failed) (bridged [shared]) =
  [.unknown]
-- The bridge premises are in the order of the reading, each with its text and its form.
#guard ((resultsOf noRun (bridged ["ex e. Event(e)", shared])).take 1).map
    (·.bridges.map fun bridge => (bridge.text, bridge.form == sharedForm)) =
  [[("ex e. Event(e)", false), (shared, true)]]
-- Only a step that is not valid has bridge premises: with the other form of its premise,
-- the first step is valid.
#guard outcomes noRun (bridged [shared] (premise "ex c. all e. Event(e) -> Causes(c, e)")) = []
#guard outcomes noRun (bridged [shared] (without ["P1"])) = []
#guard (resultsOf noRun (bridged [shared])).map (·.bridges.length) = [1, 0]

/-! ## The live alternatives of the forms -/

/-- The reading of the worked example with the alternatives `alts` of the form of the
proposition `prop`. -/
def withAlts (prop : String) (alts : List FormAlt) (subject : Reading := worked) : Reading :=
  { subject with forms := { subject.forms with
      props := subject.forms.props.map fun form =>
        if form.prop == prop then { form with alts } else form } }

/-- The other form of the first premise of the worked example, as a live alternative: one
thing caused each event. -/
def live : Reading :=
  withAlts "P1" [{ text := "ex c. all e. Event(e) -> Causes(c, e)", status := .live }]

/-- For each alternative of each result: the proposition, the number of the alternative,
the verdict of the step with it, and the premises that the conclusion then repeats. -/
def alternatives (results : List StepResult) : List (List (String × Nat × String × List String)) :=
  results.map fun result => result.alternatives.map fun alt =>
    (alt.prop, alt.number, verdictName alt.result.verdict, alt.repeats)

-- With the live alternative of its premise, the first step is valid, and its conclusion
-- repeats the premise. The second step does not have this proposition.
#guard alternatives (resultsOf noRun live) = [[("P1", 1, "valid", ["P1"])], []]
#guard (resultsOf noRun live).map (·.verdictName) = ["invalid", "unknown"]
-- A remote alternative is not read.
#guard alternatives (resultsOf noRun worked) = [[], []]
-- Each live alternative is read alone, with its number among the alternatives of its
-- proposition.
#guard alternatives (resultsOf noRun (withAlts "P1"
    [{ text := "true", status := .remote },
     { text := "ex c. all e. Event(e) -> Causes(c, e)", status := .live },
     { text := "ex e. Event(e)", status := .live }])) =
  [[("P1", 2, "valid", ["P1"]), ("P1", 3, "invalid", [])], []]
-- An alternative of the conclusion of a step, and of a premise of another step: the first
-- step is then valid for another reason, and the second step is then not valid.
#guard alternatives (resultsOf (secondRun proved) (withAlts "C1"
    [{ text := "all e. Event(e) -> ex c. Causes(c, e)", status := .live }])) =
  [[("C1", 1, "valid", ["P1"])], [("C1", 1, "invalid", [])]]
-- The answers of step 4 are for an alternative that makes valid a step that is not valid.
-- With the other form as its first form, the first step is valid: its alternative makes it
-- not valid, and has no such answer.
#guard (alternatives (resultsOf noRun (withAlts "P1"
    [{ text := "all e. Event(e) -> ex c. Causes(c, e)", status := .live }]
    (premise "ex c. all e. Event(e) -> Causes(c, e)")))).take 1 =
  [[("P1", 1, "invalid", [])]]
-- A step with a proposition that has no form has no alternative to read.
#guard alternatives (resultsOf noRun (without ["C1"] |> withAlts "P1"
    [{ text := "ex c. all e. Event(e) -> Causes(c, e)", status := .live }])) = [[], []]
/-- An alternative of the first premise that needs a proof: each event has some cause, and
one thing causes each thing that some thing causes. -/
def stronger : Reading :=
  withAlts "P1" [{ text := s!"(all e. Event(e) -> ex c. Causes(c, e)) & ({shared})", status := .live }]

-- An alternative that needs a proof: the result waits for the proof file of the step with
-- this form.
#guard ((resultsOf noRun stronger).take 1).map (·.awaited) =
  [[([.and eachHasACause sharedForm], oneCausedEach)]]
#guard (alternatives (resultsOf noRun stronger)).take 1 = [[("P1", 1, "unknown", [])]]
#guard (alternatives (resultsOf (runsOf [([.and eachHasACause sharedForm], oneCausedEach)] failed)
    stronger)).take 1 = [[("P1", 1, "unknown", [])]]
-- With this proof, the alternative makes the step valid, and the conclusion needs the
-- premise: the tier waits for no file more.
#guard (alternatives (resultsOf (runsOf [([.and eachHasACause sharedForm], oneCausedEach)] proved)
    stronger)).take 1 = [[("P1", 1, "valid", [])]]
#guard ((resultsOf (runsOf [([.and eachHasACause sharedForm], oneCausedEach)] proved)
    stronger).take 1).map (·.awaited) = [[]]
-- The conclusion of the step with an alternative needs each premise, or not: the answers
-- are those of step 4 for the forms of the alternative.
#guard ((resultsOf noRun (withAlts "P1"
    [{ text := "(ex c. all e. Event(e) -> Causes(c, e)) & (ex e. Event(e))", status := .live }])).take 1).map
    (·.alternatives.map fun alt => alt.needs.map fun item => (item.prop, item.need == .idle .table)) =
  [[[("P1", false)]]]

/-! ## The kernel evaluates the results -/

-- The examples do not read the second step of the worked example: the kernel takes much
-- time for the search for its countermodel, which reads each domain to its end.
example : (shown (resultsOf noRun (stepped [step "s1" ["P1"] "C1"]))).map (·.2.1) =
    ["invalid"] := by
  decide +kernel
example : (resultsOf noRun weaker).map (·.idle) = [[], ["P2"]] := by decide +kernel

end BarocoTest.Validity.Steps
