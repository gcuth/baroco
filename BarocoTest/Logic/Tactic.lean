import Baroco.Logic.Tactic

/-!
# Tests for `Baroco.Logic.Tactic`

Each statement has literal forms, as the server writes them for a step.
-/

namespace BarocoTest.Logic.Tactic

open Baroco.Logic

/-! ## Steps that the tactic set proves -/

-- Propositional steps: modus ponens, a dilemma, and a law with no premise.
example : Entails [.imp (.atom 0 []) (.atom 1 []), .atom 0 []] (.atom 1 []) := by baroco_fo
example : Entails [.or (.atom 0 []) (.atom 1 []), .imp (.atom 0 []) (.atom 2 []),
    .imp (.atom 1 []) (.atom 2 [])] (.atom 2 []) := by baroco_fo
example : Entails [] (.or (.atom 0 []) (.not (.atom 0 []))) := by baroco_fo
example : Entails [.iff (.atom 0 []) (.atom 1 []), .not (.atom 1 [])] (.not (.atom 0 [])) := by
  baroco_fo
-- From each thing to one thing, and from one thing to some thing.
example : Entails [.all (.atom 0 [.var 0])] (.atom 0 [.const 0]) := by baroco_fo
example : Entails [.atom 0 [.const 0]] (.ex (.atom 0 [.var 0])) := by baroco_fo
example : Entails [.all (.atom 0 [.var 0])] (.ex (.atom 0 [.var 0])) := by baroco_fo
-- Syllogisms: each M is P and each S is M, so each S is P; no M is P and some S is M, so
-- some S is not P.
example : Entails [.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 0])),
    .all (.imp (.atom 2 [.var 0]) (.atom 0 [.var 0]))]
    (.all (.imp (.atom 2 [.var 0]) (.atom 1 [.var 0]))) := by baroco_fo
example : Entails [.all (.imp (.atom 0 [.var 0]) (.not (.atom 1 [.var 0]))),
    .ex (.and (.atom 2 [.var 0]) (.atom 0 [.var 0]))]
    (.ex (.and (.atom 2 [.var 0]) (.not (.atom 1 [.var 0])))) := by baroco_fo
-- Each man is mortal, and Socrates is a man: Socrates is mortal.
example : Entails [.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 0])), .atom 0 [.const 0]]
    (.atom 1 [.const 0]) := by baroco_fo
-- Equality: what is true of a thing is true of the same thing with another name.
example : Entails [.eq (.const 0) (.const 1), .atom 0 [.const 0]] (.atom 0 [.const 1]) := by
  baroco_fo
example : Entails [.eq (.const 0) (.const 1), .eq (.const 1) (.const 2)]
    (.eq (.const 2) (.const 0)) := by baroco_fo
-- The order of two quantifiers: one thing for each thing gives some thing for each thing.
example : Entails [.ex (.all (.atom 0 [.var 1, .var 0]))] (.all (.ex (.atom 0 [.var 0, .var 1]))) := by
  baroco_fo
-- A relation with a law: what is before a thing that is before a third thing is before it.
example : Entails [.all (.all (.all (.imp (.and (.atom 0 [.var 2, .var 1]) (.atom 0 [.var 1, .var 0]))
      (.atom 0 [.var 2, .var 0])))),
    .atom 0 [.const 0, .const 1], .atom 0 [.const 1, .const 2]]
    (.atom 0 [.const 0, .const 2]) := by baroco_fo
-- The denial of a quantifier.
example : Entails [.not (.ex (.atom 0 [.var 0]))] (.all (.not (.atom 0 [.var 0]))) := by baroco_fo
example : Entails [.not (.all (.atom 0 [.var 0]))] (.ex (.not (.atom 0 [.var 0]))) := by baroco_fo

/-! ## The worked example of the specification -/

-- The second step: one thing caused each event, and what caused each event existed before
-- each other thing, so one thing existed before each other thing. The thing of the first
-- premise is the thing that the conclusion needs.
example : Entails
    [.ex (.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 1, .var 0]))),
     .all (.imp (.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 1, .var 0])))
       (.all (.imp (Form.ne (.var 0) (.var 1)) (.atom 2 [.var 1, .var 0]))))]
    (.ex (.all (.imp (Form.ne (.var 0) (.var 1)) (.atom 2 [.var 1, .var 0])))) := by
  baroco_fo
-- The first step with the other reading of its premise: the premise is the conclusion.
example : Entails [.ex (.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 1, .var 0])))]
    (.ex (.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 1, .var 0])))) := by baroco_fo
-- One thing that caused each event gives a cause to each event.
example : Entails [.ex (.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 1, .var 0])))]
    (.all (.imp (.atom 0 [.var 0]) (.ex (.atom 1 [.var 0, .var 1])))) := by baroco_fo

/-! ## Steps that are not valid -/

-- The tactic set proves no step that is not valid: each script fails.
example : True := by
  fail_if_success
    have : Entails [.imp (.atom 0 []) (.atom 1 []), .atom 1 []] (.atom 0 []) := by baroco_fo
  trivial
example : True := by
  fail_if_success
    have : Entails [.all (.imp (.atom 0 [.var 0]) (.ex (.atom 1 [.var 0, .var 1])))]
        (.ex (.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 1, .var 0])))) := by baroco_fo
  trivial
example : True := by
  fail_if_success
    have : Entails [] (.atom 0 [.const 0]) := by baroco_fo
  trivial

end BarocoTest.Logic.Tactic
