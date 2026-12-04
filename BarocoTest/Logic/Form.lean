import Baroco.Logic.Form

/-!
# Tests for `Baroco.Logic.Form`
-/

namespace BarocoTest.Logic.Form

open Baroco.Logic

/-- The signature of the tests: the predicates of the worked example of the specification,
and one constant. -/
def sig : Signature :=
  { preds := [⟨"Event", 1, "{0} is an event"⟩, ⟨"Causes", 2, "{0} caused {1}"⟩,
              ⟨"Before", 2, "{0} existed before {1}"⟩]
    consts := [⟨"socrates", "Socrates"⟩] }

/-- `all e. Event(e) -> ex c. Causes(c, e)`: each event has some cause. -/
def eachHasACause : Form := .all (.imp (.atom 0 [.var 0]) (.ex (.atom 1 [.var 0, .var 1])))

/-- `ex c. all e. Event(e) -> Causes(c, e)`: one thing caused each event. -/
def oneCausedEach : Form := .ex (.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 1, .var 0])))

/-! ## Forms -/

-- A form has no names: the two readings of the sentence differ in their structure.
#guard eachHasACause != oneCausedEach
#guard Form.tru = .not .fls && Form.ne (.var 0) (.const 0) = .not (.eq (.var 0) (.const 0))
-- The size of a form is the number of its operators, its quantifiers and its atoms.
#guard eachHasACause.size = 5 && Form.fls.size = 1 && (Form.eq (.var 0) (.var 1)).size = 1
#guard (Form.iff (.and .fls .fls) (.or .fls (.not .fls))).size = 8
-- A form with a modal operator at any depth is modal.
#guard !eachHasACause.isModal && (Form.box 0 .fls).isModal && (Form.dia 1 .fls).isModal
#guard (Form.all (.imp .fls (.not (.dia 0 (.atom 0 [.var 0]))))).isModal
#guard (Form.and (.or .fls .fls) (.iff .fls (.ex (.box 2 .fls)))).isModal

/-! ## Closed forms -/

-- A form is closed if a quantifier of the form binds each of its variables.
#guard eachHasACause.isClosed && oneCausedEach.isClosed && Form.fls.isClosed
#guard !(Form.atom 0 [.var 0]).isClosed && (Form.atom 0 [.const 0]).isClosed
-- The variable with the index 1 needs two quantifiers.
#guard !(Form.all (.atom 1 [.var 0, .var 1])).isClosed
#guard (Form.all (.ex (.atom 1 [.var 0, .var 1]))).isClosed
#guard !(Form.and (.all (.atom 0 [.var 0])) (.eq (.var 0) (.const 0))).isClosed
#guard (Form.atom 1 [.var 0, .var 1]).isClosedBelow 2
#guard !(Form.box 0 (.eq (.var 2) (.var 0))).isClosedBelow 2
#guard (Term.var 0).isClosedBelow 1 && !(Term.var 1).isClosedBelow 1
#guard (Term.const 7).isClosedBelow 0

/-! ## Signatures -/

#guard sig.predIndex? "Causes" = some 1 && sig.predIndex? "causes" = none
#guard sig.constIndex? "socrates" = some 0 && sig.constIndex? "Event" = none
#guard sig.symbols = ["Event", "Causes", "Before", "socrates"]
-- A form fits a signature if each predicate has its number of arguments, and the signature
-- declares each predicate and each constant.
#guard eachHasACause.fits sig && oneCausedEach.fits sig && Form.fls.fits sig
#guard (Form.atom 2 [.const 0, .var 0]).fits sig
#guard !(Form.atom 1 [.var 0]).fits sig && !(Form.atom 0 [.var 0, .var 1]).fits sig
#guard !(Form.atom 3 [.var 0]).fits sig && !(Form.atom 0 [.const 1]).fits sig
#guard !(Form.eq (.var 0) (.const 1)).fits sig && (Form.eq (.var 0) (.const 0)).fits sig
#guard !(Form.all (.or .fls (.not (.box 0 (.atom 0 []))))).fits sig
#guard !eachHasACause.fits {}

/-! ## The symbols of a form -/

-- The symbols of a form are the names of its predicates and of its constants, in the order
-- of the form, each one time. A variable is no symbol.
#guard eachHasACause.symbols sig = ["Event", "Causes"]
#guard (Form.atom 2 [.const 0, .var 0]).symbols sig = ["Before", "socrates"]
#guard (Form.and (.eq (.const 0) (.var 0)) (.or (.atom 0 [.const 0]) (.atom 2 [.var 0, .var 1]))).symbols
    sig = ["socrates", "Event", "Before"]
#guard (Form.iff (.not (.box 0 (.atom 1 []))) (.dia 0 (.imp .fls (.ex (.atom 0 []))))).symbols sig =
  ["Causes", "Event"]
#guard Form.fls.symbols sig = [] && Form.tru.symbols sig = []
-- A number with no declaration in the signature has no name.
#guard (Form.atom 7 [.const 3, .const 0]).symbols sig = ["socrates"] && eachHasACause.symbols {} = []

/-! ## A form with other numbers of its symbols -/

-- The predicate 1 becomes the predicate 0, and each other symbol stays.
#guard eachHasACause.rename (fun p => if p == 1 then 0 else p) id =
  .all (.imp (.atom 0 [.var 0]) (.ex (.atom 0 [.var 0, .var 1])))
#guard eachHasACause.rename id id = eachHasACause
-- The constant 0 becomes the constant 3, in an atom and in an equation.
#guard (Form.and (.eq (.const 0) (.var 0)) (.atom 2 [.const 0, .const 1])).rename id
    (fun c => if c == 0 then 3 else c) =
  .and (.eq (.const 3) (.var 0)) (.atom 2 [.const 3, .const 1])
-- Each operator keeps its place.
#guard (Form.iff (.not (.box 0 (.atom 1 []))) (.dia 2 (.or .fls (.atom 0 [])))).rename (· + 1) id =
  .iff (.not (.box 0 (.atom 2 []))) (.dia 2 (.or .fls (.atom 1 [])))

/-! ## The kernel evaluates the functions -/

example : eachHasACause.isClosed = true ∧ eachHasACause.fits sig = true := by decide +kernel
example : (Form.all (.atom 1 [.var 0, .var 1])).isClosed = false := by decide +kernel
example : (Form.dia 1 (.all .fls)).isModal = true ∧ eachHasACause.size = 5 := by decide +kernel
example : (eachHasACause.symbols sig).length = 2 := by decide +kernel
example : (eachHasACause.rename (fun _ => 0) id).symbols sig = ["Event"] := by decide +kernel

end BarocoTest.Logic.Form
