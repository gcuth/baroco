import Baroco.Logic.Den

/-!
# Tests for `Baroco.Logic.Den`
-/

namespace BarocoTest.Logic.Den

open Baroco.Logic

/-- A model with the numbers as its domain: the predicate 0 is true of the even numbers, the
predicate 1 is true of two numbers if the first one is smaller, and the constant with the
number `c` is the number `c`. -/
def numbers : Model Nat :=
  { pred := fun p args => match p, args with
      | 0, [n] => n % 2 = 0
      | 1, [a, b] => a < b
      | _, _ => False
    const := id }

/-! ## Denotation -/

-- A constant has the thing of the model, and a variable has the thing of the environment.
example : (Term.const 3).den numbers [] = 3 := rfl
example : (Term.var 1).den numbers [5, 7] = 7 := rfl
-- A variable with no thing in the environment has the default thing of the domain.
example : (Term.var 2).den numbers [5, 7] = 0 := rfl

-- An atom is true if the relation of the model has the things of its terms.
example : (Form.atom 0 [.const 4]).den numbers [] := by simp [Form.den, Term.den, numbers]
example : ¬ (Form.atom 0 [.const 3]).den numbers [] := by simp [Form.den, Term.den, numbers]
example : (Form.atom 1 [.var 0, .const 9]).den numbers [2] := by
  simp [Form.den, Term.den, numbers]
-- The connectives have their truth tables, and `fls` is never true.
example : ¬ Form.fls.den numbers [] := by simp [Form.den]
example : Form.tru.den numbers [] := by simp [Form.tru, Form.den]
example : (Form.imp .fls (.atom 0 [.const 3])).den numbers [] := by simp [Form.den]
example : (Form.and Form.tru (.eq (.const 2) (.const 2))).den numbers [] := by
  simp [Form.tru, Form.den, Term.den]
example : (Form.or .fls (Form.ne (.const 1) (.const 2))).den numbers [] := by
  simp [Form.ne, Form.den, Term.den, numbers]
example : (Form.iff .fls (.atom 0 [.const 3])).den numbers [] := by
  simp [Form.den, Term.den, numbers]
-- A quantifier puts a thing before the environment: each number is smaller than a number,
-- and no number is smaller than each number.
example : (Form.all (.ex (.atom 1 [.var 1, .var 0]))).den numbers [] := by
  simp only [Form.den, Term.den, numbers, List.map, List.getD_cons_zero, List.getD_cons_succ]
  exact fun thing => ⟨thing + 1, Nat.lt_succ_self thing⟩
example : ¬ (Form.ex (.all (.atom 1 [.var 1, .var 0]))).den numbers [] := by
  simp only [Form.den, Term.den, numbers, List.map, List.getD_cons_zero, List.getD_cons_succ]
  exact fun ⟨least, isLeast⟩ => Nat.lt_irrefl least (isLeast least)
-- A modal operator is true where its body is true.
example : (Form.box 0 Form.tru).den numbers [] ∧ ¬ (Form.dia 0 .fls).den numbers [] := by
  simp [Form.tru, Form.den]

/-! ## Entailment -/

/-- A predicate with no argument. -/
def letter (p : Nat) : Form := .atom p []

-- A premise entails itself, and more premises entail what fewer premises entail.
example : Entails [letter 0, letter 1] (letter 1) := Entails.of_mem (by simp)
example : Entails [letter 2, letter 0] (letter 0) :=
  Entails.mono (Γ := [letter 0]) (by simp) (Entails.of_mem (by simp))
-- Modus ponens, and a step from each thing to one thing.
example : Entails [.imp (letter 0) (letter 1), letter 0] (letter 1) := by
  intro D _ M holds
  have implies := holds (.imp (letter 0) (letter 1)) (by simp)
  have given := holds (letter 0) (by simp)
  exact implies given
example : Entails [.all (.atom 0 [.var 0])] (.atom 0 [.const 0]) := by
  intro D _ M holds
  have each := holds (.all (.atom 0 [.var 0])) (by simp)
  simpa [Form.den, Term.den] using each (M.const 0)
-- A conclusion can be a premise of the next step.
example : Entails [.imp (letter 0) (letter 1), .imp (letter 1) (letter 2), letter 0] (letter 2) := by
  refine Entails.cut (φ := letter 1) ?_ ?_
  · intro D _ M holds
    exact holds (.imp (letter 0) (letter 1)) (by simp) (holds (letter 0) (by simp))
  · intro D _ M holds
    exact holds (.imp (letter 1) (letter 2)) (by simp) (holds (letter 1) (by simp))
-- A model in which the premises are true and the conclusion is not true refutes a step: the
-- letter 0 does not entail the letter 1.
example : ¬ Entails [letter 0] (letter 1) := by
  intro entails
  let model : Model Unit := { pred := fun p _ => p = 0, const := fun _ => () }
  have holds := entails Unit model (by simp [letter, Form.den, model])
  simp [letter, Form.den, model] at holds
-- Each event has a cause, and nothing caused each event: the first step of the worked
-- example of the specification is not valid. The model has two events, and each caused the
-- other one.
example : ¬ Entails [.all (.imp (.atom 0 [.var 0]) (.ex (.atom 1 [.var 0, .var 1])))]
    (.ex (.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 1, .var 0])))) := by
  intro entails
  let model : Model Bool :=
    { pred := fun p args => match p, args with
        | 0, [_] => True
        | 1, [cause, event] => cause ≠ event
        | _, _ => False
      const := fun _ => false }
  have holds := entails Bool model (by
    simp only [List.mem_singleton, forall_eq, Form.den, Term.den, model, List.map,
      List.getD_cons_zero, List.getD_cons_succ]
    exact fun event _ => ⟨!event, by cases event <;> simp⟩)
  simp only [Form.den, Term.den, model, List.map, List.getD_cons_zero, List.getD_cons_succ] at holds
  obtain ⟨cause, causedEach⟩ := holds
  exact causedEach cause trivial rfl

end BarocoTest.Logic.Den
