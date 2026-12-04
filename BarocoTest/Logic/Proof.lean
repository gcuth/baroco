import Baroco.Logic.Proof

/-!
# Tests for `Baroco.Logic.Proof`

The files of `fixtures/proofs` are the proof files of two steps of the worked
example of the specification. The tests of the proof runner run Lean on them.
-/

namespace BarocoTest.Logic.Proof

open Baroco.Logic

/-- `all e. Event(e) -> ex c. Causes(c, e)`: each event has some cause. -/
def eachHasACause : Form := .all (.imp (.atom 0 [.var 0]) (.ex (.atom 1 [.var 0, .var 1])))

/-- `ex c. all e. Event(e) -> Causes(c, e)`: one thing caused each event. -/
def oneCausedEach : Form := .ex (.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 1, .var 0])))

/-- `all c. (all e. Event(e) -> Causes(c, e)) -> all y. y != c -> Before(c, y)`. -/
def causeIsFirst : Form :=
  .all (.imp (.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 1, .var 0])))
    (.all (.imp (Form.ne (.var 0) (.var 1)) (.atom 2 [.var 1, .var 0]))))

/-- `ex x. all y. y != x -> Before(x, y)`: one thing existed before each other thing. -/
def oneIsFirst : Form := .ex (.all (.imp (Form.ne (.var 0) (.var 1)) (.atom 2 [.var 1, .var 0])))

/-! ## Literals -/

#guard (Term.var 3).literal = "Term.var 3" && (Term.const 0).literal = "Term.const 0"
#guard eachHasACause.literal =
  "(Form.all (Form.imp (Form.atom 0 [Term.var 0]) (Form.ex (Form.atom 1 [Term.var 0, Term.var 1]))))"
#guard (Form.atom 2 []).literal = "(Form.atom 2 [])" && Form.fls.literal = "Form.fls"
#guard (Form.ne (.var 0) (.const 1)).literal = "(Form.not (Form.eq (Term.var 0) (Term.const 1)))"
#guard (Form.iff (.and .fls .fls) (.or .fls .fls)).literal =
  "(Form.iff (Form.and Form.fls Form.fls) (Form.or Form.fls Form.fls))"
#guard (Form.box 0 (.dia 2 .fls)).literal = "(Form.box 0 (Form.dia 2 Form.fls))"
-- The text of a literal is the form: Lean reads each literal of the tests as its form.
example : (Form.all (Form.imp (Form.atom 0 [Term.var 0]) (Form.ex (Form.atom 1 [Term.var 0, Term.var 1])))) =
    eachHasACause := rfl
example : (Form.not (Form.eq (Term.var 0) (Term.const 1))) = Form.ne (.var 0) (.const 1) := rfl

/-! ## Proof files -/

-- The file of the second step of the worked example, and the file of its first step.
#guard proofFile [oneCausedEach, causeIsFirst] oneIsFirst =
  include_str "../../fixtures/proofs/second-step.lean"
#guard proofFile [eachHasACause] oneCausedEach = include_str "../../fixtures/proofs/first-step.lean"
-- A step with no premise.
#guard proofFile [] (.or (.atom 0 []) (.not (.atom 0 []))) =
  "import Baroco.Logic.Tactic\n\nopen Baroco.Logic\n\ntheorem step : Entails\n    []\n" ++
  "    (Form.or (Form.atom 0 []) (Form.not (Form.atom 0 []))) := by\n  baroco_fo\n\n" ++
  "#print axioms step\n"

/-! ## Runs -/

-- A run proves a step if Lean accepted the file, with permitted axioms only.
#guard ({ elaborated := true, axioms := ["propext", "Classical.choice", "Quot.sound"] } : Run).proves
#guard ({ elaborated := true, axioms := [] } : Run).proves
#guard !({ elaborated := false, axioms := [] } : Run).proves
#guard !({ elaborated := true, axioms := ["propext", "sorryAx"] } : Run).proves
#guard !({ elaborated := true, axioms := ["Lean.ofReduceBool"] } : Run).proves
#guard permittedAxioms.length = 3

end BarocoTest.Logic.Proof
