import Baroco.Logic.Verdict
import BarocoTest.Logic.Search

/-!
# Tests for `Baroco.Logic.Verdict`
-/

namespace BarocoTest.Logic.Verdict

open Baroco.Logic
open BarocoTest.Logic.Search (eachHasACause oneCausedEach causeIsFirst oneIsFirst letter)

/-- A run of a proof file that Lean accepted, with the three permitted axioms. -/
def proved : Run := { elaborated := true, axioms := ["propext", "Classical.choice", "Quot.sound"] }

/-- A run of a proof file that Lean did not accept. -/
def failed : Run := { elaborated := false, axioms := ["sorryAx"] }

/-- A run of a proof file that used its time. -/
def timedOut : Run := { elaborated := false, axioms := [], stopped := true }

/-- The server has no run. -/
def noRun : Runs := fun _ _ => none

/-- The server has the run `run` of the proof file of the step with the premises `Γ` and the
conclusion `φ`, and the runs `others` of other files. -/
def runOf (Γ : List Form) (φ : Form) (run : Run) (others : Runs := noRun) : Runs :=
  fun premises conclusion =>
    if premises == Γ && conclusion == φ then some run else others premises conclusion

/-- The number of the things of the model of a result with a countermodel, or 0. -/
def countermodelSize (result : Result) : Nat :=
  match result.verdict with
  | .invalid model => model.n + 1
  | _ => 0

/-- Is the consistency of a result a model in which each of the premises is true? -/
def hasModelOf (Γ : List Form) (result : Result) : Bool :=
  match result.consistency with
  | .consistent model => Γ.all (·.evalFin model [])
  | _ => false

/-! ## The steps of the worked example -/

/-- The first step, with the first form of its premise. -/
def first : Result := resultOf noRun [eachHasACause] oneCausedEach

-- The first step is not valid: its premise is true in a model with two things, and its
-- conclusion is false in this model. The premise has a model, so it is consistent.
#guard countermodelSize first = 2 && hasModelOf [eachHasACause] first
#guard match first.verdict with
  | .invalid model => eachHasACause.evalFin model [] && !oneCausedEach.evalFin model []
  | _ => false
#guard first.awaits [eachHasACause] oneCausedEach = none
-- With the other form of its premise, the step is valid by the truth table: the premise is
-- the conclusion.
#guard (resultOf noRun [oneCausedEach] oneCausedEach).verdict = .valid .table

/-- The premises of the second step. -/
def premises : List Form := [oneCausedEach, causeIsFirst]

-- The second step needs a proof: the truth table does not show it, and no model with four
-- things or less is a countermodel. Without a run, the procedure waits for the proof file
-- of the step.
#guard (resultOf noRun premises oneIsFirst).verdict = .unknown (.pending true)
#guard hasModelOf premises (resultOf noRun premises oneIsFirst)
#guard (resultOf noRun premises oneIsFirst).awaits premises oneIsFirst = some (premises, oneIsFirst)
-- With a run that proves, the step is valid.
#guard (resultOf (runOf premises oneIsFirst proved) premises oneIsFirst).verdict = .valid .script
#guard (resultOf (runOf premises oneIsFirst proved) premises oneIsFirst).awaits premises oneIsFirst = none
-- A run that Lean did not accept, a run that used its time and a run with an axiom that is
-- not permitted prove nothing.
#guard (resultOf (runOf premises oneIsFirst failed) premises oneIsFirst).verdict =
  .unknown (.unproved true false)
#guard (resultOf (runOf premises oneIsFirst timedOut) premises oneIsFirst).verdict =
  .unknown (.unproved true true)
#guard (resultOf (runOf premises oneIsFirst { proved with axioms := ["propext", "sorryAx"] })
    premises oneIsFirst).verdict = .unknown (.unproved true false)
#guard (resultOf (runOf premises oneIsFirst failed) premises oneIsFirst).awaits premises oneIsFirst = none
-- The run of another step is no run of this step.
#guard (resultOf (runOf [oneCausedEach] oneIsFirst proved) premises oneIsFirst).verdict =
  .unknown (.pending true)

/-! ## Forms without quantifiers -/

-- Modus ponens is valid by the truth table, and its premises have a model.
#guard (resultOf noRun [.imp (letter 0) (letter 1), letter 0] (letter 1)).verdict = .valid .table
#guard hasModelOf [.imp (letter 0) (letter 1), letter 0]
  (resultOf noRun [.imp (letter 0) (letter 1), letter 0] (letter 1))
-- The converse is not valid: a model with one thing is a countermodel.
#guard countermodelSize (resultOf noRun [.imp (letter 0) (letter 1), letter 1] (letter 0)) = 1
-- A step with no premise is valid if its conclusion is true in each model.
#guard (resultOf noRun [] (.or (letter 0) (.not (letter 0)))).verdict = .valid .table
#guard countermodelSize (resultOf noRun [] (letter 0)) = 1

/-! ## Premises that are not consistent -/

-- The truth table shows that the premises have no model: the step is valid for a trivial
-- reason, with each conclusion.
#guard resultOf noRun [letter 0, .not (letter 0)] (letter 1) =
  { consistency := .inconsistent .table, verdict := .trivial }
#guard (resultOf noRun [.fls] .fls).verdict = .trivial

/-- Each thing is an event, and one thing is no event. -/
def clash : List Form := [.all (.atom 0 [.var 0]), .ex (.not (.atom 0 [.var 0]))]

-- The truth table does not show that these premises have no model: the search finds no model
-- with four things or less, and the procedure waits for the proof that they have none.
#guard resultOf noRun clash (letter 3) =
  { consistency := .unknown (.pending true), verdict := .unknown (.pending true) }
#guard (resultOf noRun clash (letter 3)).awaits clash (letter 3) = some (clash, .fls)
-- With this proof, the step is valid for a trivial reason, and the procedure waits for
-- nothing.
#guard resultOf (runOf clash .fls proved) clash (letter 3) =
  { consistency := .inconsistent .script, verdict := .trivial }
#guard (resultOf (runOf clash .fls proved) clash (letter 3)).awaits clash (letter 3) = none
-- With no proof that the premises have no model, the procedure waits for the proof of the
-- step.
#guard resultOf (runOf clash .fls failed) clash (letter 3) =
  { consistency := .unknown (.unproved true false), verdict := .unknown (.pending true) }
#guard (resultOf (runOf clash .fls failed) clash (letter 3)).awaits clash (letter 3) =
  some (clash, letter 3)
#guard resultOf (runOf clash .fls timedOut (runOf clash (letter 3) proved)) clash (letter 3) =
  { consistency := .unknown (.unproved true true), verdict := .valid .script }
-- A step that the truth table shows waits for the answer about its premises too: with this
-- answer, the step is valid for a trivial reason.
#guard resultOf noRun clash (.all (.atom 0 [.var 0])) =
  { consistency := .unknown (.pending true), verdict := .valid .table }
#guard (resultOf noRun clash (.all (.atom 0 [.var 0]))).awaits clash (.all (.atom 0 [.var 0])) =
  some (clash, .fls)
#guard (resultOf (runOf clash .fls proved) clash (.all (.atom 0 [.var 0]))).verdict = .trivial

/-! ## Modal operators -/

-- The procedure reads forms with no modal operator: a form with one has no verdict.
#guard resultOf noRun [.box 0 (letter 0)] (letter 0) =
  { consistency := .unknown .modal, verdict := .unknown .modal }
#guard resultOf noRun [letter 0] (.all (.dia 0 (letter 0))) =
  { consistency := .unknown .modal, verdict := .unknown .modal }
#guard (resultOf noRun [.box 0 (letter 0)] (letter 0)).awaits [.box 0 (letter 0)] (letter 0) = none
#guard (resultOf (runOf [.box 0 (letter 0)] (letter 0) proved) [.box 0 (letter 0)] (letter 0)).verdict =
  .unknown .modal

/-! ## The steps of a signature -/

/-- A signature with two letters and the modalities `know` and `may`. -/
def modalSig : Signature :=
  { preds := [⟨"P", 0, "it rains"⟩, ⟨"Q", 0, "the street is wet"⟩]
    modals := [⟨"know", .s5, "it is known that {0}", "it can be that {0}"⟩,
               ⟨"may", .k, "it must be that {0}", "it may be that {0}"⟩] }

/-- What is known is so: the modal step and its first-order step. -/
def known : List Form × Form := modalSig.pose [.box 0 (letter 0)] (letter 0)

-- A modal step goes to the procedure as its first-order step: the result waits for the
-- proof file of this step, and a run of this file gives the verdict.
#guard (modalSig.resultOf noRun [.box 0 (letter 0)] (letter 0)).verdict = .unknown (.pending true)
#guard modalSig.awaits [.box 0 (letter 0)] (letter 0)
    (modalSig.resultOf noRun [.box 0 (letter 0)] (letter 0)) = some known
#guard (modalSig.resultOf (runOf known.1 known.2 proved) [.box 0 (letter 0)] (letter 0)).verdict =
  .valid .script
-- With no frame condition, what must be so can be false.
#guard countermodelSize (modalSig.resultOf noRun [.box 1 (letter 0)] (letter 0)) = 1
-- A step with no modal operator is as it is.
#guard modalSig.resultOf noRun [letter 0] (.or (letter 0) (letter 1)) =
  resultOf noRun [letter 0] (.or (letter 0) (letter 1))
-- A modal form with a quantifier has no check.
#guard (modalSig.resultOf noRun [.box 0 (.all (letter 0))] (letter 0)).verdict = .unknown .modal
#guard modalSig.awaits [.box 0 (.all (letter 0))] (letter 0)
    (modalSig.resultOf noRun [.box 0 (.all (letter 0))] (letter 0)) = none

-- The consistency of modal forms: a thing that is known, and that is not so, has no Kripke
-- model for the condition `S5`. With no frame condition, it has one.
#guard (match modalSig.consistencyOf noRun {} [.box 1 (letter 0), .not (letter 0)] with
  | .consistent model => model.n == 0
  | _ => false)
#guard modalSig.consistencyOf noRun {} [.box 0 (letter 0), .not (letter 0)] =
  .unknown (.pending true)
#guard modalSig.consistencyOf
    (runOf (modalSig.pose [.box 0 (letter 0), .not (letter 0)] .fls).1 .fls proved) {}
    [.box 0 (letter 0), .not (letter 0)] = .inconsistent .script
#guard modalSig.consistencyOf noRun {} [.box 0 (.all (letter 0))] = .unknown .modal
#guard modalSig.consistencyOf noRun {} [letter 0, .not (letter 0)] = .inconsistent .table

-- The need for a premise of a modal step: the other premises and the conclusion are a modal
-- step too.
#guard (match modalSig.needOf noRun [.box 1 (letter 1)] (.box 1 (letter 0)) with
  | .needed _ => true
  | _ => false)
#guard modalSig.needOf noRun [.box 1 (letter 0)] (.box 1 (letter 0)) = .idle .table
#guard modalSig.needOf noRun [.box 0 (letter 0)] (letter 0) = .unknown (.pending true)
#guard modalSig.needAwaits [.box 0 (letter 0)] (letter 0) (.unknown (.pending true)) = some known
#guard modalSig.needAwaits [.box 0 (letter 0)] (letter 0) (.idle .table) = none

/-! ## The limits of the search -/

-- A search that used its budget did not read each domain: the result says so.
#guard resultOf noRun [letter 0] (letter 1) { budget := 0 } =
  { consistency := .unknown (.pending false), verdict := .unknown (.pending false) }
#guard (resultOf noRun [letter 0] (letter 1) { budget := 0 }).awaits [letter 0] (letter 1) =
  some ([letter 0], .fls)
#guard resultOf (runOf [letter 0] .fls failed (runOf [letter 0] (letter 1) timedOut)) [letter 0]
    (letter 1) { budget := 0 } =
  { consistency := .unknown (.unproved false false), verdict := .unknown (.unproved false true) }

/-- Premises for which the search for a model needs more values than the search for a
countermodel of the step with the conclusion `letter 0`: with the first letter true, a part
with no model comes first. -/
def slow : List Form :=
  [.or (letter 0) (letter 1),
   .imp (letter 0) (.and (.and (.or (letter 2) (letter 3)) (.or (letter 2) (.not (letter 3))))
     (.and (.or (.not (letter 2)) (letter 3)) (.or (.not (letter 2)) (.not (letter 3)))))]

-- A countermodel is a model of the premises: with a countermodel, the premises are
-- consistent, also if the search for a model of the premises used its budget.
#guard Search.satisfy slow { budget := 6 } = .stopped
#guard Search.satisfy slow { budget := 18 } = .stopped
#guard Search.satisfy slow { budget := 19 } =
  .found { n := 0, pred := [(3, [[]]), (2, [[]]), (1, [[]])], const := [] }
#guard match resultOf noRun slow (letter 0) { budget := 6 } with
  | { consistency := .consistent model, verdict := .invalid countermodel } => model == countermodel
  | _ => false

/-! ## The need for a premise -/

/-- Each thing is an event. -/
def eachIsAnEvent : Form := .all (.atom 0 [.var 0])

/-- One thing is an event. -/
def oneIsAnEvent : Form := .ex (.atom 0 [.var 0])

-- The other premises entail the conclusion by the truth table: the conclusion does not need
-- the premise. With no other premise, the conclusion is true in each model.
#guard needOf noRun [letter 0] (letter 0) = .idle .table
#guard needOf noRun [] (.or (letter 0) (.not (letter 0))) = .idle .table
-- A model makes the other premises true and the conclusion false: the conclusion needs the
-- premise. Each premise of the second step of the worked example is such a premise.
#guard match needOf noRun [.imp (letter 0) (letter 1)] (letter 1) with
  | .needed model => (Form.imp (letter 0) (letter 1)).evalFin model [] && !(letter 1).evalFin model []
  | _ => false
#guard match needOf noRun [oneCausedEach] oneIsFirst, needOf noRun [causeIsFirst] oneIsFirst with
  | .needed _, .needed _ => true
  | _, _ => false
-- With no countermodel and no truth table, a run of the proof file says if the other
-- premises entail the conclusion: the procedure waits for this file.
#guard needOf noRun [eachIsAnEvent] oneIsAnEvent = .unknown (.pending true)
#guard (needOf noRun [eachIsAnEvent] oneIsAnEvent).awaits [eachIsAnEvent] oneIsAnEvent =
  some ([eachIsAnEvent], oneIsAnEvent)
#guard needOf (runOf [eachIsAnEvent] oneIsAnEvent proved) [eachIsAnEvent] oneIsAnEvent =
  .idle .script
#guard needOf (runOf [eachIsAnEvent] oneIsAnEvent failed) [eachIsAnEvent] oneIsAnEvent =
  .unknown (.unproved true false)
#guard needOf (runOf [eachIsAnEvent] oneIsAnEvent timedOut) [eachIsAnEvent] oneIsAnEvent =
  .unknown (.unproved true true)
-- Only a result that waits names a file.
#guard (needOf (runOf [eachIsAnEvent] oneIsAnEvent proved) [eachIsAnEvent] oneIsAnEvent).awaits
    [eachIsAnEvent] oneIsAnEvent = none
#guard (needOf (runOf [eachIsAnEvent] oneIsAnEvent failed) [eachIsAnEvent] oneIsAnEvent).awaits
    [eachIsAnEvent] oneIsAnEvent = none
#guard (needOf noRun [letter 0] (letter 0)).awaits [letter 0] (letter 0) = none
#guard (needOf noRun [] (letter 0)).awaits [] (letter 0) = none
-- A search that used its budget.
#guard needOf noRun [letter 0] (letter 1) { budget := 0 } = .unknown (.pending false)

/-! ## The kernel evaluates the procedure -/

example : resultOf noRun [.imp (letter 0) (letter 1), letter 0] (letter 1) =
    { consistency := .consistent { n := 0, pred := [(1, [[]]), (0, [[]])], const := [] }
      verdict := .valid .table } := by
  decide +kernel
example : countermodelSize first = 2 := by decide +kernel
-- A step that needs a proof: the search reads each domain to its end.
example : (resultOf (runOf [eachIsAnEvent] oneIsAnEvent proved) [eachIsAnEvent]
    oneIsAnEvent).verdict = .valid .script := by
  decide +kernel
example : needOf noRun [letter 0, letter 1] (letter 0) = .idle .table := by decide +kernel

end BarocoTest.Logic.Verdict
