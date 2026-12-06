import Baroco.Cert.Gen
import BarocoTest.Validity.Steps

/-!
# Tests for the theorems of a certificate file about the steps

The reading is that of the worked example of the specification, appendix C.
`mcp/tests/test_acceptance_certificate.py` runs Lean on the file of this
example.
-/

namespace BarocoTest.Cert.Steps

open Baroco
open Baroco.Cert
open Baroco.Logic (Form Runs Result)
open Baroco.Validity (stepForms alternativeForms)
open BarocoTest.Validity.Steps (worked withForms without oneCausedEach modal modalSig rain runsOf
  lettered)
open BarocoTest.Read.Wf (blocks)
open BarocoTest.Logic.Verdict (noRun proved)
open BarocoTest.Logic.Search (letter)

/-! ## The theorem of a verdict -/

/-- The theorem of the verdict `verdict` for a step with the premise `letter 0` and the
conclusion `letter 1`, or the reason for none. The premises are consistent if `consistency`
does not say another thing. -/
def stated (verdict : Logic.Verdict)
    (consistency : Logic.Consistency := .consistent { n := 0 }) : Except String Theorem :=
  verdictTheorem {} "step_s1" "The step s1" [letter 0] (letter 1) { consistency, verdict }

/-- The name, the statement and the proof of a theorem, or the reason for none. -/
def shown : Except String Theorem → String ⊕ (String × String × String)
  | .ok item => .inr (item.name, item.statement, item.proof)
  | .error why => .inl why

/-- The statement that the premise entails the conclusion. -/
def entailed : String :=
  "Baroco.Logic.Entails [Baroco.Logic.Form.atom 0 []] (Baroco.Logic.Form.atom 1 [])"

-- A step that is valid by its truth table has the soundness theorem of the table as its
-- proof, and a step that is valid by a run of Lean has the tactic set.
#guard shown (stated (.valid .table)) == .inr ("step_s1_valid", entailed,
  "Baroco.Logic.propValid_sound (by decide +kernel)")
#guard shown (stated (.valid .script)) == .inr ("step_s1_valid", entailed, "by baroco_fo")

-- A step with inconsistent premises is valid: the proof is that of the inconsistency.
#guard shown (stated .trivial (.inconsistent .table)) == .inr ("step_s1_valid", entailed,
  "Baroco.Logic.Entails.of_fls (Baroco.Logic.propValid_sound (by decide +kernel))")
#guard shown (stated .trivial (.inconsistent .script)) == .inr ("step_s1_valid", entailed,
  "Baroco.Logic.Entails.of_fls (by baroco_fo)")
#guard shown (stated .trivial) ==
  .inl "The step s1 has no theorem: the checks do not say how it is valid."

-- A step that is not valid has the denial as its statement, and the model in its proof.
#guard shown (stated (.invalid { n := 1, pred := [(0, [[]])] })) ==
  .inr ("step_s1_invalid", "¬ " ++ entailed,
    "Baroco.Logic.countermodel_refutes { n := 1, pred := [(0, [[]])], const := [] } " ++
    "(by decide +kernel)")
#guard (stated (.invalid { n := 1 })).toOption.map (·.states) == some (
  "The step s1 is not valid: its premises are true and its conclusion is false in a model " ++
  "with 2 things.")
#guard (stated (.invalid { n := 0 })).toOption.any fun item =>
  (item.states.splitOn "a model with 1 thing.").length == 2

-- A step with no verdict has no theorem, and a sentence says why.
#guard shown (stated (.unknown .modal)) == .inl (
  "The step s1 has no theorem: it has a modal operator with a term, an equality or a " ++
  "quantifier, and this build has no check for such a step.")
#guard shown (stated (.unknown (.pending true))) == .inl (
  "The step s1 has no theorem: its proof file has no run. Call check with the tier T4, and " ++
  "call certify again.")
#guard shown (stated (.unknown (.unproved true false))) ==
  .inl "The step s1 has no theorem: the checks found no proof and no countermodel."

-- The name of a theorem is a Lean identifier: an id with a hyphen is in quotation marks.
#guard ident "step_s1_valid" == "step_s1_valid" && ident "step_s-1_valid" == "«step_s-1_valid»"
#guard ((stated (.valid .table)).toOption.map fun item =>
  { item with name := "step_s-1_valid" }.text).any fun text =>
    (text.splitOn "\ntheorem «step_s-1_valid» :\n").length == 2

/-! ## The theorem of the verdict of a modal step -/

/-- The theorem of the verdict `verdict` for the modal step from `box[know] Rain` to `Rain`,
for the signature of the modal tests, or the reason for none. -/
def known (verdict : Logic.Verdict)
    (consistency : Logic.Consistency := .consistent { n := 0 }) : Except String Theorem :=
  verdictTheorem modalSig "step_s1" "The step s1" [.box 0 rain] rain { consistency, verdict }

/-- The statement that the premise entails the conclusion for the frame condition `S5` of
the first modality. The two other modalities have no condition. -/
def known_entailed : String :=
  "Baroco.Logic.ModalEntails [Baroco.Logic.Frame.s5, Baroco.Logic.Frame.k, " ++
  "Baroco.Logic.Frame.k] [Baroco.Logic.Form.box 0 (Baroco.Logic.Form.atom 3 [])] " ++
  "(Baroco.Logic.Form.atom 3 [])"

/-- The start of the proof of a modal step: the theorem that a proof of the first-order step
is a proof of the modal step, with the numbers of the signature. -/
def lifted : String := "Baroco.Logic.modalEntails_of_entails (base := 5) (here := 0) "

/-- The statement of the first-order step of the modal step of the tests, with the
conclusion `goal`. -/
def posed (goal : Form) : String :=
  entails (modalSig.pose [.box 0 rain] rain).1 goal

-- A modal step has the modal entailment for its frame conditions as its statement. The
-- proof is the proof of its first-order step, which the proof states.
#guard shown (known (.valid .table)) == .inr ("step_s1_valid", known_entailed,
  lifted ++ "(Baroco.Logic.propValid_sound (by decide +kernel))")
#guard shown (known (.valid .script)) == .inr ("step_s1_valid", known_entailed,
  lifted ++ s!"(by show {posed (modalSig.pose [.box 0 rain] rain).2}; baroco_fo)")
#guard shown (known .trivial (.inconsistent .table)) == .inr ("step_s1_valid", known_entailed,
  lifted ++ "(Baroco.Logic.Entails.of_fls (Baroco.Logic.propValid_sound (by decide +kernel)))")
#guard shown (known .trivial (.inconsistent .script)) == .inr ("step_s1_valid", known_entailed,
  lifted ++ s!"(Baroco.Logic.Entails.of_fls (by show {posed .fls}; baroco_fo))")
-- A modal step that is not valid has the denial, and the Kripke model in its proof.
#guard shown (known (.invalid { n := 1, pred := [(5, [[0, 0]])], const := [0] })) ==
  .inr ("step_s1_invalid", "¬ " ++ known_entailed,
    "Baroco.Logic.countermodel_refutes_modal (base := 5) (here := 0) " ++
    "{ n := 1, pred := [(5, [[0, 0]])], const := [0] } (by decide +kernel)")
-- The result of a modal step has its assumptions.
#guard (known (.valid .script)).toOption.map (·.states) == some (
  "The step s1 is valid: Lean checks a proof of the tactic set. The verdict assumes the " ++
  "frame condition S5 for the modality know.")
#guard (known (.invalid { n := 1 })).toOption.map (·.states) == some (
  "The step s1 is not valid: its premises are true and its conclusion is false in a world " ++
  "of a Kripke model with 2 worlds. The verdict assumes the frame condition S5 for the " ++
  "modality know.")
#guard (known (.valid .table)).toOption.map (·.says) == some (
  "The premises of the step entail its conclusion, for the frame conditions of its " ++
  "modalities.")
-- A step with a modal operator that the checks do not read has no theorem.
#guard shown (verdictTheorem modalSig "step_s1" "The step s1" [.box 0 (.all rain)] rain
    { consistency := .unknown .modal, verdict := .unknown .modal }) == .inl (
  "The step s1 has no theorem: it has a modal operator with a term, an equality or a " ++
  "quantifier, and this build has no check for such a step.")

-- The frame conditions of a modal step have a theorem: those of the signature of the
-- reading for the forms of the step. A step with no modal operator has none.
#guard (framesTheorem modalSig "step_s1" "The step s1" [.box 0 rain] rain).map
    (fun item => (item.name, item.statement, item.states, item.proof)) == some
  ("step_s1_frames",
   "Baroco.Logic.Signature.framesFor reading.forms.sig [Baroco.Logic.Form.atom 3 [], " ++
   "Baroco.Logic.Form.box 0 (Baroco.Logic.Form.atom 3 [])] = [Baroco.Logic.Frame.s5, " ++
   "Baroco.Logic.Frame.k, Baroco.Logic.Frame.k]",
   "The step s1 has the frame condition S5 for the modality know.",
   "by decide +kernel")
#guard ((framesTheorem modalSig "step_s1" "The step s1" [.box 2 rain] (.dia 1 rain)).map
    (·.states)) == some
  "The step s1 has the frame conditions K for the modality may and KD45 for the modality ought."
#guard (framesTheorem modalSig "step_s1" "The step s1" [rain] rain).isNone

/-! ## The forms of a step -/

-- The forms of a step are those of its propositions, and a step with a proposition that has
-- no form has none. The reading has no step with another id.
#guard (stepForms worked "s1").map (·.2) == some oneCausedEach
#guard (stepForms worked "s2").map (·.1.length) == some 2
#guard stepForms (without ["C1"]) "s1" == none && stepForms worked "s9" == none

/-- The reading where the alternative of the form of the first premise is live. -/
def withLive : Read.Reading :=
  withForms fun form =>
    some (if form.prop == "P1" then
      { form with alts := form.alts.map fun alt => { alt with status := .live } } else form)

-- The forms of a step with a live alternative have the alternative in the place of the first
-- form. An alternative that is not live gives no forms, and the numbers start at 1.
#guard alternativeForms withLive "s1" "P1" 1 == some ([oneCausedEach], oneCausedEach)
#guard alternativeForms worked "s1" "P1" 1 == none
#guard alternativeForms withLive "s1" "P1" 0 == none
#guard alternativeForms withLive "s1" "P1" 2 == none
#guard alternativeForms withLive "s9" "P1" 1 == none

/-! ## The theorems of the steps of a reading -/

/-- The subject of a certificate for a reading of the worked example. -/
def subject (reading : Read.Reading := worked) (runs : Runs := noRun) : Subject :=
  { source := [], parts := blocks.map .text, lexicon := { classes := [] }, documents := ["base"]
    settings := [], annotations := [], reading, runs }

/-- The names of the theorems of the steps, and the reasons for a step with none. -/
def named (subject : Subject) : List String × List String :=
  ((stepTheorems subject).1.map (·.name), omitted subject)

-- The first step is not valid. The second step waits for the run of its proof file: it has
-- a theorem for its forms, and none for its verdict.
#guard named subject ==
  (["step_s1_forms", "step_s1_invalid", "step_s2_forms"],
   ["The step s2 has no theorem: its proof file has no run. Call check with the tier T4, " ++
    "and call certify again."])

-- With a run that proves the second step, the step has its theorem, by the tactic set.
#guard ((stepTheorems (subject worked fun _ _ => some proved)).1.filter
  (·.name == "step_s2_valid")).map (·.proof) == ["by baroco_fo"]

-- A live alternative of a form has a theorem for its forms and one for its verdict: the
-- first step is valid with it, because its conclusion is then its premise.
#guard (named (subject withLive)).1 ==
  ["step_s1_forms", "step_s1_invalid", "alt_s1_1_forms", "alt_s1_1_valid", "step_s2_forms"]
#guard ((stepTheorems (subject withLive)).1.find? (·.name == "alt_s1_1_forms")).any fun item =>
  item.statement.startsWith "Baroco.Validity.alternativeForms reading \"s1\" \"P1\" 1 = some (["

-- A step with a proposition that has no form has no theorem.
#guard named (subject (without ["C1"])) ==
  ([], ["The step s1 has no theorem: C1 has no form.",
        "The step s2 has no theorem: C1 has no form."])
#guard (named (subject (without ["P2", "C2"]))).2 ==
  ["The step s2 has no theorem: P2, C2 have no form."]

/-! ## The theorems of the argument -/

-- The definition `proved` has the verdicts of the steps: the first step is not valid, and
-- with a run that proves it, the second step is valid.
#guard (subject worked fun _ _ => some proved).proved ==
  { verdicts := { valid := ["s2"], invalid := ["s1"] } }
#guard ((provedText subject).splitOn ("def proved : Baroco.State.Proved :=\n  " ++
  "{ verdicts := { valid := [], invalid := [\"s1\"] }, clash := none }\n")).length == 2

-- Each step with a verdict in the definition has the theorem of its verdict.
#guard (subject worked fun _ _ => some proved).proved.verdicts.valid.all fun id =>
  (named (subject worked fun _ _ => some proved)).1.contains s!"step_{id}_valid"
#guard subject.proved.verdicts.invalid.all fun id =>
  (named subject).1.contains s!"step_{id}_invalid"

-- The theorems of the labels state the label of each step, with the verdicts of the
-- definition: the logic refutes the first step, so it is out, and the second step with it.
#guard ((argumentTheorems subject).map fun item => (item.name, item.statement, item.states)) ==
  [("labels",
    "Baroco.Arg.ArgMap.labels reading.map proved.verdicts = " ++
    "[(\"s1\", Baroco.Arg.Label.out), (\"s2\", Baroco.Arg.Label.out)]",
    "Under the attacks of the map: s1 out, s2 out."),
   ("labels_questions",
    "Baroco.Arg.ArgMap.labelsWithQuestions reading.map proved.verdicts = " ++
    "[(\"s1\", Baroco.Arg.Label.out), (\"s2\", Baroco.Arg.Label.out)]",
    "With the critical questions that the reader raises: s1 out, s2 out.")]

/-- The reading where the second premise of the second step denies the first one. -/
def denial : Read.Reading :=
  withForms fun form =>
    some (if form.prop == "P2" then
      { form with text := some "~(ex c. all e. Event(e) -> Causes(c, e))" } else form)

-- If the logic refutes the commitments of the author, two theorems say so: one for the
-- forms of the commitments, and one for their inconsistency, by the truth table.
#guard ((argumentTheorems (subject denial)).map (·.name)).take 2 ==
  ["commitments_forms", "commitments_clash"]
#guard ((argumentTheorems (subject denial)).filter (·.name == "commitments_clash")).all
  fun item =>
    item.statement.startsWith "Baroco.Logic.Entails [" &&
    item.statement.endsWith "] (Baroco.Logic.Form.fls)" &&
    item.proof == "Baroco.Logic.propValid_sound (by decide +kernel)"
-- Commitments with modal forms that the logic refutes have a theorem for their frame
-- conditions, and their clash is a modal entailment.
#guard ((argumentTheorems (subject (lettered "box Rain" "Rain" "~Rain" "Wet"))).map (·.name)).take 3 ==
  ["commitments_forms", "commitments_frames", "commitments_clash"]
#guard ((argumentTheorems (subject (lettered "box Rain" "Rain" "~Rain" "Wet"))).filter
    (·.name == "commitments_clash")).all fun item =>
  item.statement.startsWith
    "Baroco.Logic.ModalEntails [Baroco.Logic.Frame.s5, Baroco.Logic.Frame.k, Baroco.Logic.Frame.k] [" &&
  item.statement.endsWith "] (Baroco.Logic.Form.fls)" &&
  item.proof == "Baroco.Logic.modalEntails_of_entails (base := 5) (here := 0) " ++
    "(Baroco.Logic.propValid_sound (by decide +kernel))" &&
  item.states == "The commitments of the author are inconsistent. The verdict assumes the " ++
    "frame condition S5 for the modality know."
#guard ((argumentTheorems (subject (lettered "box Rain" "Rain" "~Rain" "Wet"))).filter
    (·.name == "commitments_frames")).map (·.states) ==
  ["The commitments of the author have the frame condition S5 for the modality know."]
#guard ((argumentTheorems (subject denial)).filter (·.name == "commitments_forms")).all
  fun item =>
    item.statement.startsWith "Baroco.Validity.commitmentForms doc obligations reading = ["

/-- A profile that does not accept the word of the author. -/
def sceptic : State.Profile := { name := "sceptic", grounds := ["defined", "argued"] }

-- The theorem of a profile states each finding of tier T3 as its check, its severity and
-- its place, and its result has the number of the findings of each check.
#guard ((argumentTheorems { subject with profiles := [sceptic] }).filter
  (·.name == "trace_sceptic")).map (·.states) ==
  ["For the profile sceptic, the checks of the coherence of the text have 3 findings: " ++
   "ARG-THESIS-OUT 1, READ-CLAIM-BARE 2."]
#guard ((argumentTheorems { subject with profiles := [sceptic] }).filter
  (·.name == "trace_sceptic")).all fun item =>
    item.statement.startsWith ("Baroco.State.findings doc obligations profile_sceptic reading " ++
      "proved = [(\"READ-CLAIM-BARE\", Baroco.Report.Severity.warn, some { para := ")

-- The theorems of the argument are the last theorems of the file, after those of the steps.
#guard ((theorems subject).map (·.name)).drop ((theorems subject).length - 5) ==
  ["step_s1_forms", "step_s1_invalid", "step_s2_forms", "labels", "labels_questions"]

/-! ## The theorems of the modal steps of a reading -/

-- A modal step that waits for its proof has the theorem of its forms only.
#guard named (subject (modal "box Rain" "Rain")) ==
  (["step_s1_forms"],
   ["The step s1 has no theorem: its proof file has no run. Call check with the tier T4, " ++
    "and call certify again."])
-- With a run that proves the first-order step, it has the theorem of its frame conditions
-- and the theorem of its verdict.
#guard named (subject (modal "box Rain" "Rain")
    (runsOf [modalSig.pose [.box 0 rain] rain] proved)) ==
  (["step_s1_forms", "step_s1_frames", "step_s1_valid"], [])
#guard named (subject (modal "box[may] Rain" "Rain")) ==
  (["step_s1_forms", "step_s1_frames", "step_s1_invalid"], [])
-- A step with no modal operator in a reading with modalities has no theorem of frame
-- conditions.
#guard named (subject (modal "Rain" "Rain | Wet")) == (["step_s1_forms", "step_s1_valid"], [])

end BarocoTest.Cert.Steps
