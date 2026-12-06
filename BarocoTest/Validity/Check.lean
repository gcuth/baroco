import Baroco.Validity.Text
import BarocoTest.State.Step
import BarocoTest.Validity.Steps

/-!
# Tests for `Baroco.Validity.Check`
-/

namespace BarocoTest.Validity.Check

open Baroco
open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report
open Baroco.Validity
open BarocoTest.Read.Wf (blocks)
open BarocoTest.State.Step (obligation)
open BarocoTest.Logic.Verdict (noRun proved failed timedOut)
open BarocoTest.Validity.Steps (worked withForms without premise secondRun runsOf stepped step
  weaker third thirdGoal second bridged shared sharedForm eachHasACause oneCausedEach live
  withAlts doc parsed twoEvents twoCauses firstOnly secondOccurs sensed oneCause modal modalSig
  rain)
open BarocoTest.Read.Wf (entry)

/-- The obligations of the two connectives that signal the steps of the worked example. -/
def found : Asked :=
  { raised := { obligations := [obligation .conn 6 7 (.trigger "so"),
                                obligation .conn 27 28 (.trigger "therefore")] }
    bySyntax := [] }

/-- The words of a finding as text, such as `p01 [6, 7)`, or `-` for a finding about the
document as a whole. -/
def wordsOf (finding : Finding) : String :=
  match finding.place with
  | some found => s!"{found.para} [{found.span.start}, {found.span.stop})"
  | none => "-"

/-- The findings of a reading without those of the check `LOG-GAP`. The first step of the
worked example is not valid, and most tests are about another check: the findings of
`LOG-GAP` have tests of their own (`gaps`). -/
def kept (subject : Reading) (runs : Logic.Runs := noRun) (asked : Asked := found) :
    List Finding :=
  (validityOf doc asked runs subject).findings.filter (·.check != "LOG-GAP")

/-- The findings of the check `LOG-GAP` of a reading. -/
def gaps (subject : Reading) (runs : Logic.Runs := noRun) : List Finding :=
  (validityOf doc found runs subject).findings.filter (·.check == "LOG-GAP")

/-- The check, the severity, the words and the message of each finding of a reading, without
the findings of `LOG-GAP`. -/
def shown (subject : Reading) (runs : Logic.Runs := noRun) (asked : Asked := found) :
    List (String × String × String × String) :=
  (kept subject runs asked).map fun finding =>
    (finding.check, finding.severity.toString, wordsOf finding, finding.message)

/-- The evidence and the readers of each finding of a reading, without the findings of
`LOG-GAP`. -/
def evidence (subject : Reading) (runs : Logic.Runs := noRun) :
    List (List (String × Datum) × List String) :=
  (kept subject runs).map fun finding =>
    (finding.evidence, finding.readers)

-- The checks of the tier are those of the table of repairs.
#guard checks =
  ["LOG-INCONSISTENT", "LOG-IDLE", "LOG-CIRCULAR", "LOG-GAP", "LOG-ALT", "LOG-EQUIVOC",
   "LOG-DRIFT", "LOG-ROUNDTRIP", "LOG-UNKNOWN"]
#guard checks.all fun check => !(repairsOf check).isEmpty
#guard (repairsOf "LOG-OTHER").isEmpty

/-! ## A step with no verdict -/

-- The second step of the worked example waits for its proof: the finding is at the
-- connective that signals the step.
#guard shown worked =
  [("LOG-UNKNOWN", "note", "p01 [27, 28)",
    "The step s2 has no verdict: the truth table does not show that the step is valid, no " ++
    "model with 4 things or less is a countermodel, and Lean did not run the proof of the " ++
    "step.")]
#guard evidence worked = [([("step", .text "s2"), ("stage", .text "pending")], ["b1"])]
#guard (kept worked).map (·.repairs) = [repairsOf "LOG-UNKNOWN"]
-- With a proof, the step has a verdict and no finding.
#guard shown worked (secondRun proved) = []
#guard (validityOf doc found (secondRun proved) worked).steps.map (·.verdictName) =
  ["invalid", "valid"]
#guard (validityOf doc found noRun worked).reader = "b1"
-- A run that gave no proof.
#guard (shown worked (secondRun failed)).map (·.2.2.2) =
  ["The step s2 has no verdict: the truth table does not show that the step is valid, no " ++
   "model with 4 things or less is a countermodel, and the tactic set found no proof of the " ++
   "step."]
#guard (shown worked (secondRun timedOut)).map (·.2.2.2) =
  ["The step s2 has no verdict: the truth table does not show that the step is valid, no " ++
   "model with 4 things or less is a countermodel, and the run of the proof used its time."]
#guard (evidence worked (secondRun failed)).map (·.1) =
  [[("step", .text "s2"), ("stage", .text "budget")]]
-- A search that used its budget.
#guard ((validityOf doc found noRun worked { budget := 3 }).findings.map (·.message)).take 1 =
  ["The step s1 has no verdict: the truth table does not show that the step is valid, the " ++
   "search for a countermodel used its budget, and Lean did not run the proof of the step."]
#guard ((validityOf doc found noRun worked { maxDomain := 1 }).findings.map (·.message)).take 1 =
  ["The step s1 has no verdict: the truth table does not show that the step is valid, no " ++
   "model with 1 thing or less is a countermodel, and Lean did not run the proof of the step."]

/-! ## Propositions with no form -/

#guard shown (without ["C1"]) =
  [("LOG-UNKNOWN", "note", "p01 [6, 7)",
    "The step s1 has no verdict: the reading has no form of the proposition C1."),
   ("LOG-UNKNOWN", "note", "p01 [27, 28)",
    "The step s2 has no verdict: the reading has no form of the proposition C1.")]
#guard (evidence (without ["C1"])).map (·.1) =
  [[("step", .text "s1"), ("stage", .text "unformalised"), ("props", .texts ["C1"])],
   [("step", .text "s2"), ("stage", .text "unformalised"), ("props", .texts ["C1"])]]
#guard ((shown { worked with forms := {} }).map (·.2.2.2)).drop 1 =
  ["The step s2 has no verdict: the reading has no form of the propositions C1, P2 and C2."]
-- A proposition that the reader cannot state in the language.
#guard ((shown (withForms fun form => some
    (if form.prop == "P2" then { prop := "P2", text := none, reason := "an attitude" } else form))).map
    (·.2.2.2)) =
  ["The step s2 has no verdict: the reader cannot state the proposition P2 in the language " ++
   "of the forms."]
#guard ((shown (withForms fun form =>
    if form.prop == "C1" then none
    else some (if form.prop == "P2" then { prop := "P2", text := none, reason := "an attitude" }
               else form))).map (·.2.2.2)).drop 1 =
  ["The step s2 has no verdict: the reading has no form of the proposition C1 and the reader " ++
   "cannot state the proposition P2 in the language of the forms."]

/-! ## Modal operators -/

-- A modal operator around a quantifier: the step has no verdict.
#guard (shown (modal "box (all e. Event(e))" "Rain")).map (fun (check, level, _, message) =>
    (check, level, message)) =
  [("LOG-UNKNOWN", "note",
    "The step s1 has no verdict: the step has a modal operator, and the form of the " ++
    "proposition P1 has a term, an equality or a quantifier. This build has a check for a " ++
    "modal step with letters only.")]
#guard (evidence (modal "box (all e. Event(e))" "Rain")).map (·.1) =
  [[("step", .text "s1"), ("stage", .text "unsupported"), ("props", .texts ["P1"])]]

-- A modal step that is not valid: the countermodel is a Kripke model, and the message has
-- the frame conditions that the verdict assumes.
#guard (gaps (modal "box[may] Rain" "Rain")).map (·.message) =
  ["The conclusion C1 \"One thing caused each event.\" of the step s1 does not follow from " ++
   "its premise P1 \"Each event has some cause.\": in one world of one situation, the " ++
   "premise is true and the conclusion is false. The situation has one possible world: w1. " ++
   "The step is about the world w1. Each other letter is false in each world, and no other " ++
   "world is possible from a world. The verdict assumes the frame condition K for the " ++
   "modality may."]
#guard (gaps (modal "box[may] Rain" "Rain")).map (·.evidence.lookup "frames") =
  [some (.texts ["may K"])]
#guard (gaps (modal "dia Rain & dia[ought] Wet" "box Rain")).all fun finding =>
  finding.message.endsWith ("no other world is possible from a world. The verdict assumes " ++
    "these frame conditions: S5 for the modality know and KD45 for the modality ought.") &&
  (finding.message.splitOn "For the modality know, the world w2 is possible from the world w1."
    ).length == 2 &&
  (finding.message.splitOn "In the world w1, it rains. In the world w1, the street is wet."
    ).length == 2
#guard (gaps (modal "dia Rain & dia[ought] Wet" "box Rain")).length = 1
-- Premises with no Kripke model for the frame condition: the message has the condition.
#guard (kept (modal "box Rain & ~Rain" "Wet")
    (runsOf [((modalSig.pose [.and (.box 0 rain) (.not rain)] .fls).1, .fls)] proved)).map
    (fun finding => (finding.check, finding.message.endsWith
      ("it gives no support to its conclusion. The verdict assumes the frame condition S5 " ++
       "for the modality know."), finding.evidence.lookup "frames")) =
  [("LOG-INCONSISTENT", true, some (.texts ["know S5"]))]
-- A modal step that waits for its proof: the search read Kripke models.
#guard (shown (modal "box Rain" "Rain")).map (·.2.2.2) =
  ["The step s1 has no verdict: the truth table does not show that the step is valid, no " ++
   "Kripke model with 4 worlds or less is a countermodel, and Lean did not run the proof " ++
   "of the step."]
-- A step with no modal operator has no frame condition.
#guard (gaps worked).all fun finding => (finding.evidence.lookup "frames").isNone
-- A valid modal step has no finding.
#guard shown (modal "box Rain" "Rain") (runsOf [modalSig.pose [.box 0 rain] rain] proved) = []

/-! ## The lines of the tier -/

#guard ((validityOf doc found noRun (modal "dia Rain & dia[ought] Wet" "box Rain")).lines).take 1 =
  ["Verdicts: s1 invalid (countermodel with 2 worlds; know as S5; ought as KD45)."]
#guard ((validityOf doc found (runsOf [modalSig.pose [.box 0 rain] rain] proved)
    (modal "box Rain" "Rain")).lines).take 1 =
  ["Verdicts: s1 valid (proof that Lean checked; know as S5)."]
#guard ((validityOf doc found noRun (modal "box (all e. Event(e))" "Rain")).lines).take 1 =
  ["Verdicts: s1 unknown (modal operator with no check)."]
#guard ((validityOf doc found noRun (modal "box Rain" "Rain")).lines).drop 2 =
  ["Proof files with no run: 1."]

/-! ## Premises that are not consistent -/

-- A premise with no model. The step is valid for a trivial reason: it has a verdict, so it
-- has no finding of `LOG-UNKNOWN`.
#guard (shown (premise "false")).take 1 =
  [("LOG-INCONSISTENT", "error", "p01 [6, 7)",
    "The premise P1 of the step s1 is inconsistent: no situation makes it true. So the step " ++
    "is valid for a trivial reason, and it gives no support to its conclusion.")]
#guard ((evidence (premise "false")).map (·.1)).take 1 =
  [[("step", .text "s1"), ("props", .texts ["P1"]), ("by", .text "table")]]
#guard ((validityOf doc found noRun (premise "false")).findings.map (·.repairs)).take 1 =
  [repairsOf "LOG-INCONSISTENT"]

/-- The reading with a first conclusion that is never true: the premises of the second step
are inconsistent. -/
def absurd : Reading :=
  withForms fun form => some (if form.prop == "C1" then { form with text := some "false" } else form)

#guard (shown absurd).map (·.2.2.2) =
  ["The premises C1 and P2 of the step s2 are inconsistent: no situation makes each of them " ++
   "true. So the step is valid for a trivial reason, and it gives no support to its " ++
   "conclusion."]

/-! ## A premise that the conclusion does not need -/

-- The truth table shows the second step with its first premise only.
#guard shown weaker =
  [("LOG-IDLE", "note", "p01 [27, 28)",
    "The step s2 does not need its premise P2: its other premises entail its conclusion.")]
#guard evidence weaker = [([("step", .text "s2"), ("props", .texts ["P2"])], ["b1"])]
#guard (kept weaker).map (·.repairs) = [repairsOf "LOG-IDLE"]
-- A proof shows the step with a third premise, and a second proof shows it without this
-- premise. The step has no marker: the finding is at the unit of its conclusion.
#guard shown (stepped [third]) (runsOf [thirdGoal, second] proved) =
  [("LOG-IDLE", "note", "p01 [28, 33)",
    "The step s3 does not need its premise P1: its other premises entail its conclusion.")]
-- Without the second proof, the checks do not know: the step has no finding.
#guard shown (stepped [third]) (runsOf [thirdGoal] proved) = []
-- The conclusion needs each premise of the second step of the worked example.
#guard shown worked (secondRun proved) = []
-- Two premises that the conclusion does not need.
#guard (shown (stepped [step "s3" ["C1", "P2", "P1"] "C2"] weaker)).map (·.2.2.2) =
  ["The step s3 does not need its premises P2 and P1: for each of them, the other premises " ++
   "of the step entail its conclusion."]

/-- The reading with a first conclusion that is true in each situation. -/
def tautology : Reading :=
  withForms fun form => some <|
    if form.prop == "C1" then { form with text := some "(all e. Event(e)) | ~(all e. Event(e))" }
    else form

-- A conclusion that needs no premise.
#guard (shown tautology (secondRun proved)).take 1 =
  [("LOG-IDLE", "note", "p01 [6, 7)",
    "The step s1 does not need its premise P1: its conclusion is true in each situation.")]

/-! ## A conclusion that repeats a premise, and steps in a circle -/

-- With the other form of its premise, the first step is valid, and its conclusion has the
-- form of the premise. The finding is at the unit of the conclusion.
#guard (shown (premise "ex c. all e. Event(e) -> Causes(c, e)") (secondRun proved)) =
  [("LOG-CIRCULAR", "note", "p01 [7, 14)",
    "The conclusion C1 of the step s1 says what its premise P1 says: the two have one form. " ++
    "The step is valid, and it gives no new support to its conclusion.")]
#guard (evidence (premise "ex c. all e. Event(e) -> Causes(c, e)") (secondRun proved)) =
  [([("step", .text "s1"), ("props", .texts ["P1"])], ["b1"])]
#guard (validityOf doc found (secondRun proved)
    (premise "ex c. all e. Event(e) -> Causes(c, e)")).findings.map (·.repairs) =
  [repairsOf "LOG-CIRCULAR"]
-- A conclusion that is one of the premises. Such a step has no finding for its other
-- premises.
#guard shown (stepped [step "s1" ["P1", "C1"] "C1"]) =
  [("LOG-CIRCULAR", "note", "p01 [7, 14)",
    "The conclusion C1 of the step s1 is one of its premises. The step is valid, and it gives " ++
    "no new support to its conclusion.")]
-- A step whose conclusion no unit expresses has the finding at its marker.
#guard (shown { premise "ex c. all e. Event(e) -> Causes(c, e)" with
    units := worked.units.map fun unit => if unit.id == "u2" then { unit with props := [] } else unit }
    (secondRun proved)).map (·.2.2.1) = ["p01 [6, 7)"]

/-- The reading with two forms that say one thing in two ways, for the first premise and for
the first conclusion, and with a step from each of them to the other one. -/
def circle : Reading :=
  stepped [step "s1" ["P1"] "C1", step "s5" ["C1"] "P1"] <| withForms fun form => some <|
    if form.prop == "P1" then
      { form with text := some "(all e. Event(e)) & (ex c. all e. Causes(c, e))", alts := [] }
    else if form.prop == "C1" then
      { form with text := some "(ex c. all e. Causes(c, e)) & (all e. Event(e))" }
    else form

-- Two valid steps that rest on each other: one finding for the circle, at the unit of the
-- conclusion of its first step.
#guard shown circle =
  [("LOG-CIRCULAR", "note", "p01 [7, 14)",
    "The steps s1 and s5 form a circle: each of them has a premise that another of them " ++
    "concludes. The steps are valid, and they give no support to their conclusions.")]
#guard evidence circle = [([("step", .text "s1"), ("steps", .texts ["s1", "s5"])], ["b1"])]
-- A step that is not valid is in no circle: the first step of the worked example, and a
-- step from its conclusion to its premise, which waits for its proof.
#guard (shown (stepped [step "s1" ["P1"] "C1", step "s5" ["C1"] "P1"])).map (·.1) =
  ["LOG-UNKNOWN"]

/-! ## A step that is not valid -/

/-- The situation of the countermodel of the first step of the worked example, in words. -/
def situation : String :=
  "The situation has 2 things: a and b. a caused a. b caused b. a is an event. b is an " ++
  "event. Each other atomic statement is false."

-- The first step of the worked example is not valid. The finding is an error at the
-- connective that signals the step, and it has the countermodel in words.
#guard (gaps worked).map (fun finding => (finding.severity.toString, wordsOf finding)) =
  [("error", "p01 [6, 7)")]
#guard (gaps worked).map (·.message) =
  ["The conclusion C1 \"One thing caused each event.\" of the step s1 does not follow from " ++
   "its premise P1 \"Each event has some cause.\": in one situation, the premise is true and " ++
   s!"the conclusion is false. {situation}"]
#guard (gaps worked).map (·.evidence) =
  [[("step", .text "s1"), ("props", .texts ["P1"]), ("verdict", .text "invalid"),
    ("countermodel", .text situation), ("liberties", .texts ["tense-dropped"])]]
#guard (gaps worked).map (·.repairs) = [repairsOf "LOG-GAP"]
#guard (gaps worked).map (·.readers) = [["b1"]]
-- A step with two premises, and a step with no premise.
#guard (gaps (stepped [step "s6" ["P1", "P2"] "C2"])).map (·.message.startsWith <|
    "The conclusion C2 \"One thing was before each other thing.\" of the step s6 does not " ++
    "follow from its premises P1 \"Each event has some cause.\" and P2 \"What caused each " ++
    "event was before each other thing.\": in one situation, each premise is true and the " ++
    "conclusion is false. The situation has ") = [true]
#guard (gaps (stepped [step "s7" [] "C1"])).map (·.message) =
  ["The conclusion C1 \"One thing caused each event.\" of the step s7 is false in one " ++
   "situation, and the step has no premise. The situation has one thing: a. a is an event. " ++
   "Each other atomic statement is false."]
-- A step that is valid, and a step with no verdict, have no such finding.
#guard gaps (premise "ex c. all e. Event(e) -> Causes(c, e)") (secondRun proved) = []
#guard (gaps (without ["P1"])).isEmpty
-- The bridge premises that the reader proposes for the gap: the message says what each of
-- them does, with the premise in words, and the evidence has the texts of those that close
-- the gap.
#guard (gaps (bridged ["ex e. Event(e)"])).map (·.message) =
  ["The conclusion C1 \"One thing caused each event.\" of the step s1 does not follow from " ++
   "its premise P1 \"Each event has some cause.\": in one situation, the premise is true and " ++
   s!"the conclusion is false. {situation} The reading proposes 1 bridge premise for the " ++
   "step. Bridge premise 1 (\"for some thing x: x is an event\") does not close the gap."]
#guard (gaps (bridged ["ex e. Event(e)"])).map (·.evidence.map (·.1)) =
  [["step", "props", "verdict", "countermodel", "liberties"]]

/-- The end of the message of the finding of `LOG-GAP` of a reading: the sentences about its
bridge premises. -/
def bridgeText (subject : Reading) (runs : Logic.Runs := noRun) : List String :=
  (gaps subject runs).map fun finding =>
    ((finding.message.splitOn " The reading proposes ").drop 1).headD ""

#guard bridgeText (bridged ["(ex c. all e. Event(e) -> Causes(c, e)) & (ex e. Event(e))",
                            "ex c. all e. Event(e) -> Causes(c, e)", "ex e. Event(e)",
                            "~(all e. Event(e) -> ex c. Causes(c, e))", shared]) =
  ["5 bridge premises for the step. " ++
   "Bridge premise 1 (\"(for some thing x: for each thing y: if y is an event, then x caused " ++
   "y) and (for some thing x: x is an event)\") closes the gap: with it, the step is valid. " ++
   "Bridge premise 2 (\"for some thing x: for each thing y: if y is an event, then x caused " ++
   "y\") is the step itself as a premise: it closes the gap for a trivial reason. " ++
   "Bridge premise 3 (\"for some thing x: x is an event\") does not close the gap. " ++
   "Bridge premise 4 (\"it is not so that (for each thing x: if x is an event, then (for " ++
   "some thing y: y caused x))\") is inconsistent with the premises of the step. " ++
   "The checks do not know if bridge premise 5 (\"for some thing x: for each thing y: if " ++
   "(for some thing z: z caused y), then x caused y\") closes the gap."]
#guard (gaps (bridged ["(ex c. all e. Event(e) -> Causes(c, e)) & (ex e. Event(e))",
                       "ex c. all e. Event(e) -> Causes(c, e)", "ex e. Event(e)"])).map
    (·.evidence.drop 5) =
  [[("bridges", .texts ["(ex c. all e. Event(e) -> Causes(c, e)) & (ex e. Event(e))"]),
    ("trivial", .texts ["ex c. all e. Event(e) -> Causes(c, e)"])]]
-- With the proof of the step with the bridge premise, this premise closes the gap.
#guard bridgeText (bridged [shared])
    (runsOf [([eachHasACause, sharedForm], oneCausedEach)] proved) =
  ["1 bridge premise for the step. Bridge premise 1 (\"for some thing x: for each thing y: " ++
   "if (for some thing z: z caused y), then x caused y\") closes the gap: with it, the step " ++
   "is valid."]
-- The liberty with a note has its note in the evidence.
#guard libertyText .tenseDropped = "tense-dropped" && libertyText (.other "a note") = "other: a note"

/-! ## A live alternative that changes the verdict -/

/-- The form of the alternative of the first premise of the worked example, in words. -/
def oneCause : String := "for some thing x: for each thing y: if y is an event, then x caused y"

-- The first step of the worked example is valid with the live alternative of its premise.
-- The finding is at the first unit that expresses the proposition of the alternative. On
-- this reading, the conclusion repeats the premise: this finding is at the conclusion.
#guard (shown live (secondRun proved)) =
  [("LOG-ALT", "warn", "p01 [0, 5)",
    "The step s1 is valid if P1 \"Each event has some cause.\" is read as its alternative " ++
    s!"1: \"{oneCause}\". The reader gave this alternative as live."),
   ("LOG-CIRCULAR", "note", "p01 [7, 14)",
    "On the reading that makes the step s1 valid (the alternative 1 of P1), the conclusion " ++
    "C1 says what its premise P1 says: the two have one form. The step is then valid, and " ++
    "it gives no new support to its conclusion.")]
#guard (evidence live (secondRun proved)).map (·.1) =
  [[("step", .text "s1"), ("prop", .text "P1"), ("alt", .count 1),
    ("form", .text "ex c. all e. Event(e) -> Causes(c, e)"), ("verdict", .text "valid")],
   [("step", .text "s1"), ("props", .texts ["P1"]), ("prop", .text "P1"), ("alt", .count 1)]]
#guard (kept live (secondRun proved)).map (·.repairs) =
  [repairsOf "LOG-ALT", repairsOf "LOG-CIRCULAR"]
-- The step has its finding of `LOG-GAP` too: the first form of the premise does not make it
-- valid.
#guard (gaps live).length = 1
-- A remote alternative gives no finding.
#guard shown worked (secondRun proved) = []
-- An alternative that makes a valid step not valid: with the other form as its first form,
-- the first step is valid, and its conclusion repeats its premise.
#guard (shown (withAlts "P1" [{ text := "all e. Event(e) -> ex c. Causes(c, e)", status := .live }]
    (premise "ex c. all e. Event(e) -> Causes(c, e)")) (secondRun proved)).map
    (fun finding => (finding.1, finding.2.2.1)) =
  [("LOG-CIRCULAR", "p01 [7, 14)"), ("LOG-ALT", "p01 [0, 5)")]
#guard ((shown (withAlts "P1" [{ text := "all e. Event(e) -> ex c. Causes(c, e)", status := .live }]
    (premise "ex c. all e. Event(e) -> Causes(c, e)")) (secondRun proved)).map (·.2.2.2)).drop 1 =
  ["The step s1 is not valid if P1 \"Each event has some cause.\" is read as its alternative " ++
   "1: \"for each thing x: if x is an event, then (for some thing y: y caused x)\". The " ++
   "reader gave this alternative as live."]
-- An alternative that does not change the verdict gives no finding: the step is not valid
-- with it.
#guard shown (withAlts "P1" [{ text := "ex e. Event(e)", status := .live }]) (secondRun proved) = []
-- An alternative that makes the step valid with a premise that the conclusion does not need:
-- the first step with a second premise, and the alternative of the first premise.
#guard ((shown (stepped [step "s1" ["P1", "P2"] "C1"]
    (withAlts "P1" [{ text := "(ex c. all e. Event(e) -> Causes(c, e)) & (ex e. Event(e))",
                      status := .live }]))).map (·.2.2.2)).drop 1 =
  ["On the reading that makes the step s1 valid (the alternative 1 of P1), the step does not " ++
   "need its premise P2: its other premises entail its conclusion."]
-- A proposition that no unit expresses: the finding is at the words of the step.
#guard (shown { live with units := live.units.map fun unit =>
    if unit.id == "u1" then { unit with props := [] } else unit } (secondRun proved)).map
    (·.2.2.1) = ["p01 [6, 7)", "p01 [7, 14)"]

/-! ## The verdicts for the labelling -/

-- A step with a countermodel is not valid, and a step with a proof is valid. A step with no
-- verdict is in no list.
#guard (validityOf doc found noRun worked).verdicts = { valid := [], invalid := ["s1"] }
#guard (validityOf doc found (secondRun proved) worked).verdicts =
  { valid := ["s2"], invalid := ["s1"] }
-- A step with premises that are inconsistent is valid.
#guard ((validityOf doc found noRun (premise "false")).verdicts.valid).take 1 = ["s1"]
-- A step that the text presents as probable, and a step with a proposition that has no
-- form, have no verdict.
#guard (validityOf doc found noRun (without ["C1"])).verdicts = {}
-- The verdicts of a reading are those of its reader. A reader with no well-formed reading
-- has none.
#guard (provedOf (validity doc found noRun [worked]) worked).verdicts = { invalid := ["s1"] }
#guard provedOf (validity doc found noRun [worked])
    { worked with reader := { worked.reader with id := "b2" } } = {}
#guard provedOf [] worked = {}

/-! ## One word with two symbols -/

-- The first step is not valid, and it is valid with one symbol for the word `event`. The
-- finding is at the second of the two places of the word.
#guard shown (firstOnly twoEvents) =
  [("LOG-EQUIVOC", "warn", "p01 [13, 14)",
    "The step s1 is not valid, and it is valid if the symbols Event and Occurs are one " ++
    "symbol. The reading gives the two symbols to the word \"event\": Event at p01 [1, 2), " ++
    "and Occurs at p01 [13, 14). So the step works only if the word means one thing in the " ++
    "two places, and the reading says that it does not.")]
#guard evidence (firstOnly twoEvents) =
  [([("step", .text "s1"), ("symbols", .texts ["Event", "Occurs"]), ("lemma", .text "event"),
     ("places", .texts ["p01 [1, 2)", "p01 [13, 14)"])], ["b1"])]
#guard (kept (firstOnly twoEvents)).map (·.repairs) = [repairsOf "LOG-EQUIVOC"]
-- The step has its finding of `LOG-GAP` too.
#guard (gaps (firstOnly twoEvents)).length = 1
-- The second step waits for the proof of the step with one symbol: it has no finding of the
-- word before the proof.
#guard ((shown twoEvents).map (·.1)) = ["LOG-EQUIVOC"]
#guard ((shown twoEvents (runsOf [secondOccurs] proved)).map fun finding =>
    (finding.1, finding.2.2.1)) =
  [("LOG-EQUIVOC", "p01 [13, 14)"), ("LOG-EQUIVOC", "p01 [19, 20)")]
#guard ((shown twoEvents (runsOf [secondOccurs] failed)).map (·.1)) = ["LOG-EQUIVOC"]
-- One symbol for the two that does not make the step valid gives no finding.
#guard shown (firstOnly (sensed
    { prop := "P1", text := some "all e. Event(e) -> ex c. Causes(c, e)"
      lex := [entry "Event" 1 2, entry "Causes" 2 5] }
    { prop := "C1", text := some "ex c. all e. Occurs(e) -> Causes(c, e)"
      lex := [entry "Causes" 11 12, entry "Occurs" 13 14] })) = []
-- Two forms of one word have one lemma in a syntax annotation: the finding rests on the
-- reader of the annotation too.
#guard shown (firstOnly twoCauses) = []
#guard ((validityOf parsed found noRun (firstOnly twoCauses)).findings.filter
    (·.check == "LOG-EQUIVOC")).map
    (fun finding => (wordsOf finding, finding.readers, (finding.message.splitOn ". ")[1]?)) =
  [("p01 [11, 12)", ["b1", "s1"],
    some ("The reading gives the two symbols to the word \"cause\": Causes at p01 [4, 5), " ++
          "and Makes at p01 [11, 12)"))]
-- The first of the two words is the later one in the text: the finding is at this word.
#guard (shown (firstOnly (sensed
    { prop := "P1", text := some "ex c. all e. Event(e) -> Causes(c, e)"
      lex := [entry "Event" 13 14, entry "Causes" 2 5] }
    { prop := "C1", text := some "ex c. all e. Occurs(e) -> Causes(c, e)"
      lex := [entry "Causes" 11 12, entry "Occurs" 1 2] }))).map (·.2.2.1) = ["p01 [13, 14)"]

/-! ## The words of a finding -/

/-- The reading with steps that the text does not signal. -/
def unmarked : Reading :=
  { without ["C1"] with map := { worked.map with
      steps := worked.map.steps.map fun step => { step with marker := none } } }

-- A step with no marker has its finding at the last unit that expresses its conclusion.
#guard (shown unmarked).map (·.2.2.1) = ["p01 [7, 14)", "p01 [28, 33)"]
#guard (shown { unmarked with
    units := unmarked.units ++
      [{ id := "u9", place := ⟨⟨2⟩, ⟨0, 2⟩⟩, force := .assert, holder := .author, ctx := .root
         props := ["C1"] }] }).map
    (·.2.2.1) = ["p02 [0, 2)", "p01 [28, 33)"]
-- A step whose conclusion no unit expresses has a finding about the document as a whole.
#guard (shown { unmarked with units := unmarked.units.map fun unit => { unit with props := [] } }).map
    (·.2.2.1) = ["-", "-"]
-- The marker of a step that is no obligation of the document gives no words.
#guard (shown (without ["C1"]) noRun { found with raised := {} }).map (·.2.2.1) =
  ["p01 [7, 14)", "p01 [28, 33)"]

/-! ## A paragraph with an open obligation -/

/-- The obligations of the document with a reference that the reading does not answer. -/
def more : Asked :=
  { found with raised := { obligations := found.obligations ++ [obligation .ref 30 31] } }

-- An obligation with no answer blocks its paragraph: the tier gives no finding at its
-- words, and the result has the verdict of each step.
#guard shown worked noRun more = []
#guard (validityOf doc more noRun worked).steps.map (·.verdictName) = ["invalid", "unknown"]
-- A finding about the document as a whole stays.
#guard (shown { unmarked with units := unmarked.units.map fun unit => { unit with props := [] } }
    noRun more).length = 2

/-! ## The readings of a version -/

/-- The reading of the tests of another reader. -/
def other (name : String) (independence : Independence := .fresh) : Reading :=
  { worked with reader := { worked.reader with id := name, independence } }

/-- The flags of the findings of each reading of a version: the worked example has a
finding for each of its two steps. -/
def flags (readings : List Reading) : List (String × List (List String)) :=
  (validity doc found noRun readings).map fun one => (one.reader, one.findings.map (·.flags))

-- One reader: the findings have no flag.
#guard flags [worked] = [("b1", [[], []])]
-- Two fresh readers with one finding at the same words corroborate each other.
#guard flags [worked, other "b2"] =
  [("b1", [[corroborated], [corroborated]]), ("b2", [[corroborated], [corroborated]])]
-- A reader who is not independent.
#guard flags [worked, other "a1" .shared] =
  [("b1", [[], []]), ("a1", [[notIndependent], [notIndependent]])]
-- A reading that is not well-formed has no part in the tier.
#guard flags [worked, { other "b2" with units := [] }] = [("b1", [[], []])]
#guard validity doc found noRun [] = []

/-! ## The kernel evaluates the checks -/

-- The examples read the first step only: the kernel takes much time for the search for a
-- countermodel of the second step, which reads each domain to its end.
example : (shown (stepped [step "s1" ["P1"] "C1"] (premise "false"))).map (·.1) =
    ["LOG-INCONSISTENT"] := by
  decide +kernel
example : (shown (stepped [step "s1" ["P1"] "C1"] (without ["P1"]))).map (·.1) =
    ["LOG-UNKNOWN"] := by
  decide +kernel
example : (shown weaker).map (·.1) = ["LOG-IDLE"] := by decide +kernel
example : (shown circle).map (·.1) = ["LOG-CIRCULAR"] := by decide +kernel
example : (gaps (stepped [step "s1" ["P1"] "C1"])).map (·.check) = ["LOG-GAP"] := by
  decide +kernel

end BarocoTest.Validity.Check
