import Baroco.Validity.Text
import Baroco.Validity.Commit
import BarocoTest.Validity.Check

/-!
# Tests for `Baroco.Validity.Commit`
-/

namespace BarocoTest.Validity.Commit

open Baroco
open Baroco.Read
open Baroco.Validity
open Baroco.Logic (Form)
open BarocoTest.Logic.Verdict (noRun proved failed)
open BarocoTest.Validity.Steps (worked withForms without doc runsOf premise eachHasACause
  oneCausedEach causeIsFirst oneIsFirst modalSig lettered rain)
open BarocoTest.Validity.Check (found)

/-- The name of what the checks know of the consistency of some commitments. -/
def named (known : Commitments) : String :=
  match known.consistency with
  | .consistent _ => "consistent"
  | .inconsistent .table => "inconsistent by the table"
  | .inconsistent .script => "inconsistent by a proof"
  | .unknown _ => "unknown"

/-- The reading with the unit `u3` as a denial of its proposition. -/
def denying (subject : Reading := worked) : Reading :=
  { subject with units := subject.units.map fun unit =>
      if unit.id == "u3" then { unit with force := .deny } else unit }

/-! ## The commitments of the author -/

-- The author of the worked example asserts its four propositions, in the order of the text.
#guard claimsOf doc found worked = [("P1", true), ("C1", true), ("P2", true), ("C2", true)]
-- A denial, a view of another holder and a supposition.
#guard claimsOf doc found (denying) = [("P1", true), ("C1", true), ("P2", false), ("C2", true)]
#guard claimsOf doc found { worked with units := worked.units.map fun unit =>
    if unit.id == "u1" then { unit with holder := .named "smith", force := .report } else unit } =
  [("C1", true), ("P2", true), ("C2", true)]
#guard claimsOf doc found { worked with units := worked.units.map fun unit =>
    if unit.id == "u1" then { unit with force := .suppose } else unit } =
  [("C1", true), ("P2", true), ("C2", true)]
#guard claimsOf doc found { reader := worked.reader } = []

/-! ## Their consistency -/

-- One situation makes each proposition of the worked example true.
#guard named (commitmentsOf noRun {} doc found worked) = "consistent"
#guard (commitmentsOf noRun {} doc found worked).forms =
  [eachHasACause, oneCausedEach, causeIsFirst, oneIsFirst]
#guard (commitmentsOf noRun {} doc found worked).awaited {} = none
#guard (commitmentsOf noRun {} doc found worked).clash? = none
-- A denial is the denial of the form.
#guard ((commitmentsOf noRun {} doc found denying).forms.drop 2).take 1 = [.not causeIsFirst]
-- Only a commitment with a form is read.
#guard (commitmentsOf noRun {} doc found (without ["C1", "P2"])).claims =
  [("P1", true), ("C2", true)]
#guard (commitmentsOf noRun {} doc found { worked with forms := {} }).claims = []
#guard named (commitmentsOf noRun {} doc found { worked with forms := {} }) = "consistent"

/-- The first premise as the denial of the first conclusion. -/
def clashing : Reading := premise "~(ex c. all e. Event(e) -> Causes(c, e))"

-- The truth table shows that two commitments are inconsistent: one is the denial of the
-- other.
#guard named (commitmentsOf noRun {} doc found clashing) = "inconsistent by the table"
#guard (commitmentsOf noRun {} doc found clashing).clash? =
  some { claims := [("P1", true), ("C1", true), ("P2", true), ("C2", true)], how := "table" }

/-- The first premise says that each event has no cause, and that one event is there: with
the first conclusion, no situation makes the two true, and the truth table does not show
it. -/
def refuted : Reading := premise "(all e. Event(e) -> ~(ex c. Causes(c, e))) & (ex e. Event(e))"

/-- The forms of the commitments of the reading `refuted`. -/
def refutedForms : List Form := (commitmentsOf noRun {} doc found refuted).forms

-- Commitments that need a proof of their inconsistency: the result waits for the proof
-- file that the forms entail the form that is never true.
#guard named (commitmentsOf noRun {} doc found refuted) = "unknown"
#guard (commitmentsOf noRun {} doc found refuted).awaited {} = some (refutedForms, .fls)
#guard named (commitmentsOf (runsOf [(refutedForms, .fls)] proved) {} doc found refuted) =
  "inconsistent by a proof"
#guard ((commitmentsOf (runsOf [(refutedForms, .fls)] proved) {} doc found refuted).clash?.map
    (·.how)) = some "script"
#guard named (commitmentsOf (runsOf [(refutedForms, .fls)] failed) {} doc found refuted) =
  "unknown"
#guard (commitmentsOf (runsOf [(refutedForms, .fls)] failed) {} doc found refuted).awaited {} = none
/-- The reading with a modal form of its first premise, for a signature with modalities. -/
def known : Reading :=
  let subject := premise "box Rain"
  { subject with forms := { subject.forms with sig := modalSig } }

-- A form with a modal operator among forms with quantifiers: the checks do not read the
-- commitments, so their consistency is unknown.
#guard (commitmentForms doc found known).any (·.isModal)
#guard named (commitmentsOf noRun {} doc found known) = "unknown"
#guard (commitmentsOf noRun {} doc found known).awaited modalSig = none
#guard (commitmentsOf noRun {} doc found known).frames = []

/-! ## Commitments with modal forms -/

/-- The author knows that it rains, and for all that the author knows it does not rain. -/
def doubting : Reading := lettered "box Rain" "Wet" "dia ~Rain" "Wet"

/-- The forms of the commitments of `doubting`, as the checks read them. -/
def doubted : List Form × Form :=
  ((modalSig.pose [.box 0 rain, .atom 4 [], .dia 0 (.not rain)] .fls).1, .fls)

-- Modal forms with letters only are read for Kripke models, with the frame conditions of
-- their modalities. One Kripke model makes these commitments true.
#guard named (commitmentsOf noRun {} doc found (lettered "box Rain" "Rain" "Wet" "Wet")) =
  "consistent"
#guard (commitmentsOf noRun {} doc found (lettered "box Rain" "Rain" "Wet" "Wet")).frames =
  [("know", .s5)]
-- What must be so with no frame condition, and what is not so: a Kripke model. With the
-- condition `S5`, the truth table does not show the clash, and the answer waits for a proof.
#guard named (commitmentsOf noRun {} doc found (lettered "box[may] Rain" "Wet" "~Rain" "Wet")) =
  "consistent"
#guard named (commitmentsOf noRun {} doc found doubting) = "unknown"
#guard (commitmentsOf noRun {} doc found doubting).awaited modalSig = some doubted
#guard named (commitmentsOf (runsOf [doubted] proved) {} doc found doubting) =
  "inconsistent by a proof"
-- The commitments for tier T3 have the assumptions of the answer.
#guard (commitmentsOf (runsOf [doubted] proved) {} doc found doubting).clash?.map
    (fun clash => (clash.how, clash.frames)) = some ("script", [("know", "S5")])
-- The truth table shows a clash of modal forms that have a letter and its denial.
#guard named (commitmentsOf noRun {} doc found (lettered "box Rain" "Rain" "~Rain" "Wet")) =
  "inconsistent by the table"
-- The line of the commitments has the assumptions.
#guard commitmentsLine (commitmentsOf noRun {} doc found (lettered "box Rain" "Rain" "Wet" "Wet")) =
  "Commitments of the author: 4 with a form; consistent (Kripke model with 1 world; know as S5)."
#guard commitmentsLine (commitmentsOf (runsOf [doubted] proved) {} doc found doubting) =
  "Commitments of the author: 4 with a form; inconsistent (proof that Lean checked; know as S5)."
#guard commitmentsLine (commitmentsOf noRun {} doc found doubting) =
  "Commitments of the author: 4 with a form; consistency unknown (proof not run; know as S5)."
#guard commitmentsLine (commitmentsOf noRun {} doc found known) =
  "Commitments of the author: 4 with a form; consistency unknown (modal operator with no check)."

/-! ## The result of a reading -/

-- What tier T4 knows of a reading has the commitments, and what the logic knows for tier T3
-- has the verdicts and the commitments that the logic refutes.
#guard (validityOf doc found noRun worked).commitments = commitmentsOf noRun {} doc found worked
#guard (validityOf doc found noRun clashing).proved.clash.map (·.how) = some "table"
#guard (validityOf doc found noRun worked).proved = { verdicts := { invalid := ["s1"] } }
#guard provedOf (validity doc found noRun [worked]) worked = { verdicts := { invalid := ["s1"] } }
#guard provedOf [] worked = {}

/-! ## The kernel evaluates the commitments -/

example : claimsOf doc found worked = [("P1", true), ("C1", true), ("P2", true), ("C2", true)] := by
  decide +kernel

end BarocoTest.Validity.Commit
