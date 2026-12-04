import Baroco.Logic.FinModel

/-!
# Tests for `Baroco.Logic.FinModel`
-/

namespace BarocoTest.Logic.FinModel

open Baroco.Logic

/-- The model of the worked example of the specification: two things, each an event, and
each caused the other one. The predicate 0 is `Event`, and the predicate 1 is `Causes`. -/
def twoEvents : FinModel :=
  { n := 1, pred := [(0, [[0], [1]]), (1, [[0, 1], [1, 0]])] }

/-- `all e. Event(e) -> ex c. Causes(c, e)`: each event has some cause. -/
def eachHasACause : Form := .all (.imp (.atom 0 [.var 0]) (.ex (.atom 1 [.var 0, .var 1])))

/-- `ex c. all e. Event(e) -> Causes(c, e)`: one thing caused each event. -/
def oneCausedEach : Form := .ex (.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 1, .var 0])))

/-- A model with three things and two constants: the constant 0 is the thing 2, and the
constant 1 has a number that is no thing of the domain. The table of the predicate 0 has a
row with such a number too. -/
def three : FinModel :=
  { n := 2, pred := [(0, [[0], [2], [5]]), (1, [[0, 1], [1, 2]])], const := [2, 7] }

/-! ## The data of a model -/

#guard twoEvents.things.map (·.val) = [0, 1] && three.things.length = 3
#guard twoEvents.table 1 = [[0, 1], [1, 0]] && twoEvents.table 2 = []
#guard twoEvents.holds 1 [0, 1] && !twoEvents.holds 1 [0, 0] && !twoEvents.holds 2 [0]
-- A predicate is true of a list of things with the right length only.
#guard !twoEvents.holds 1 [0] && !twoEvents.holds 0 [0, 1] && !twoEvents.holds 0 []
-- A constant has its thing. A constant with a number outside the domain, or with no number,
-- has the thing 0.
#guard (three.thing 0).val = 2 && (three.thing 1).val = 0 && (three.thing 9).val = 0
#guard (twoEvents.thing 0).val = 0

/-! ## The truth of a form -/

-- In the model of the two events, each event has a cause, and nothing caused each event.
#guard eachHasACause.evalFin twoEvents [] && !oneCausedEach.evalFin twoEvents []
-- With one thing that caused each event, the two forms are true.
#guard oneCausedEach.evalFin { n := 1, pred := [(0, [[0], [1]]), (1, [[0, 0], [0, 1]])] } []
#guard eachHasACause.evalFin { n := 1, pred := [(0, [[0], [1]]), (1, [[0, 0], [0, 1]])] } []
-- A model with no event makes the two forms true.
#guard eachHasACause.evalFin { n := 0 } [] && oneCausedEach.evalFin { n := 0 } []
-- Terms: a variable has the thing of the environment, and the default thing if it has none.
#guard ((Term.var 1).evalFin three [0, 2]).val = 2 && ((Term.var 4).evalFin three [1]).val = 0
#guard ((Term.const 0).evalFin three []).val = 2
-- Atoms, equations and the connectives.
#guard (Form.atom 0 [.const 0]).evalFin three [] && !(Form.atom 0 [.var 0]).evalFin three [1]
#guard (Form.eq (.const 0) (.var 0)).evalFin three [2] && !(Form.eq (.const 0) (.const 1)).evalFin three []
#guard (Form.ne (.const 0) (.const 1)).evalFin three [] && !Form.fls.evalFin three []
#guard Form.tru.evalFin three [] && (Form.imp .fls .fls).evalFin three []
#guard (Form.and Form.tru (.or .fls Form.tru)).evalFin three []
#guard (Form.iff .fls (.not Form.tru)).evalFin three [] && !(Form.iff .fls Form.tru).evalFin three []
-- Quantifiers go through each thing of the domain.
#guard (Form.ex (.atom 1 [.var 0, .const 0])).evalFin three []
#guard !(Form.all (.ex (.atom 1 [.var 1, .var 0]))).evalFin three []
#guard (Form.all (.or (.atom 0 [.var 0]) (.ex (.atom 1 [.var 1, .var 0])))).evalFin three []
#guard (Form.all (.all (.imp (.atom 1 [.var 1, .var 0]) (Form.ne (.var 1) (.var 0))))).evalFin three []
-- A modal operator is true where its body is true.
#guard (Form.box 0 Form.tru).evalFin three [] && !(Form.dia 0 .fls).evalFin three []

/-! ## The computation agrees with the meaning -/

-- The meaning of a form in the model of the data is what the computation gives.
example : eachHasACause.den twoEvents.toModel [] :=
  (evalFin_iff twoEvents [] eachHasACause).mp (by decide +kernel)
example : ¬ oneCausedEach.den twoEvents.toModel [] := fun holds =>
  absurd ((evalFin_iff twoEvents [] oneCausedEach).mpr holds) (by decide +kernel)
example : (Form.ex (.atom 1 [.var 0, .const 0])).den three.toModel [] :=
  (evalFin_iff three [] _).mp (by decide +kernel)

/-! ## A finite model refutes a step, and shows that premises are consistent -/

-- The first step of the worked example is not valid: the model of the two events has the
-- premise, and it does not have the conclusion.
example : ¬ Entails [eachHasACause] oneCausedEach :=
  countermodel_refutes twoEvents (by decide +kernel)
-- A step with no premise that is not a law of logic.
example : ¬ Entails [] (.atom 0 [.const 0]) := countermodel_refutes { n := 0 } (by decide +kernel)
-- Each thing is the one thing: true in a domain of one thing, and not in a domain of two.
example : ¬ Entails [] (.all (.all (.eq (.var 0) (.var 1)))) :=
  countermodel_refutes { n := 1 } (by decide +kernel)
-- The premises of the worked example are consistent: a model with one thing and no event.
example : ¬ Entails [eachHasACause,
    .all (.imp (.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 1, .var 0])))
      (.all (.imp (Form.ne (.var 0) (.var 1)) (.atom 2 [.var 1, .var 0]))))] .fls :=
  model_satisfies { n := 0 } (by decide +kernel)
-- A form and its denial have no model: the condition of the theorem is false for each one.
#guard !([Form.atom 0 [], .not (.atom 0 [])].all (·.evalFin { n := 0, pred := [(0, [[]])] } []))
#guard !([Form.atom 0 [], .not (.atom 0 [])].all (·.evalFin { n := 0 } []))

/-! ## The kernel evaluates the computation -/

example : eachHasACause.evalFin twoEvents [] = true ∧ oneCausedEach.evalFin twoEvents [] = false := by
  decide +kernel
example : (three.thing 1).val = 0 ∧ three.holds 1 [1, 2] = true := by decide +kernel

end BarocoTest.Logic.FinModel
