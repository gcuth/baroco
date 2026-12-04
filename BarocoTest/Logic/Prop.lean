import Baroco.Logic.Prop

/-!
# Tests for `Baroco.Logic.Prop`
-/

namespace BarocoTest.Logic.Prop

open Baroco.Logic

/-- A predicate with no argument. -/
def letter (p : Nat) : Form := .atom p []

/-- `all x. P(x)`, for the predicate with the number `p`. -/
def each (p : Nat) : Form := .all (.atom p [.var 0])

/-! ## Letters and rows -/

-- A letter is a part of a form that is no connective: an atom, an equation, and a form with
-- a quantifier or a modal operator at its top.
#guard (Form.imp (.and (letter 0) (.not (letter 1))) (.or (each 2) .fls)).letters =
  [letter 0, letter 1, each 2]
#guard (Form.iff (.eq (.const 0) (.const 1)) (.box 0 (.and (letter 0) (letter 1)))).letters =
  [.eq (.const 0) (.const 1), .box 0 (.and (letter 0) (letter 1))]
#guard (each 0).letters = [each 0] && (Form.ex (.not (letter 0))).letters.length = 1
#guard Form.fls.letters = [] && Form.tru.letters = []
-- The letters of a step are in the list one time each.
#guard lettersOf [.imp (letter 0) (letter 1), letter 0] (letter 1) = [letter 0, letter 1]
#guard distinct [1, 2, 1, 3, 2] = [1, 3, 2] && distinct ([] : List Nat) = []
-- A table of `n` letters has `2 ^ n` rows.
#guard subsets [1, 2] = [[], [2], [1], [1, 2]] && (subsets (List.range 10)).length = 1024
-- The value of a form in a row.
#guard (Form.imp (letter 0) (letter 1)).evalProp (fun found => found == letter 1)
#guard !(Form.imp (letter 0) (letter 1)).evalProp (fun found => found == letter 0)
#guard (Form.iff (letter 0) (.not (letter 1))).evalProp (fun found => found == letter 0)
#guard (each 0).evalProp (fun found => found == each 0) && !Form.fls.evalProp (fun _ => true)

/-! ## Valid steps -/

-- Modus ponens, modus tollens and a chain of two conditionals.
#guard propValid [.imp (letter 0) (letter 1), letter 0] (letter 1)
#guard propValid [.imp (letter 0) (letter 1), .not (letter 1)] (.not (letter 0))
#guard propValid [.imp (letter 0) (letter 1), .imp (letter 1) (letter 2)]
  (.imp (letter 0) (letter 2))
-- A dilemma, the two directions of a biconditional, and a law with no premise.
#guard propValid [.or (letter 0) (letter 1), .imp (letter 0) (letter 2), .imp (letter 1) (letter 2)]
  (letter 2)
#guard propValid [.iff (letter 0) (letter 1), letter 1] (letter 0)
#guard propValid [] (.or (letter 0) (.not (letter 0))) && propValid [] Form.tru
-- Premises that cannot be true together entail each form.
#guard propValid [letter 0, .not (letter 0)] (letter 7) && propValid [.fls] (each 3)
-- A form with a quantifier is a letter: the step is valid for each such form.
#guard propValid [.imp (each 0) (letter 1), each 0] (letter 1)
#guard propValid [each 0] (each 0) && propValid [.and (each 0) (.ex (letter 2))] (.ex (letter 2))
#guard propValid [.eq (.const 0) (.const 1)] (.or (.eq (.const 0) (.const 1)) (letter 0))

/-! ## Steps that this test does not show to be valid -/

-- A conditional with its consequent, and a conclusion with no premise.
#guard !propValid [.imp (letter 0) (letter 1), letter 1] (letter 0)
#guard !propValid [] (letter 0) && !propValid [letter 0] (.and (letter 0) (letter 1))
#guard !propValid [.or (letter 0) (letter 1)] (letter 0)
-- A step that is valid by the meaning of a quantifier or of equality is not valid by
-- propositional reasoning: the letters are different.
#guard !propValid [each 0] (.atom 0 [.const 0])
#guard !propValid [.eq (.const 0) (.const 1)] (.eq (.const 1) (.const 0))
#guard !propValid [.all (.all (.atom 1 [.var 0, .var 1]))] (.all (.all (.atom 1 [.var 1, .var 0])))
-- A table with more than `maxLetters` letters is not read.
#guard maxLetters = 16
#guard propValid ((List.range 16).map letter) (letter 3)
#guard !propValid ((List.range 17).map letter) (letter 3)

/-! ## Soundness -/

-- A step that is valid by propositional reasoning is valid, in each model.
example : Entails [.imp (letter 0) (letter 1), letter 0] (letter 1) :=
  propValid_sound (by decide +kernel)
example : Entails [.imp (each 0) (letter 1), .not (letter 1)] (.not (each 0)) :=
  propValid_sound (by decide +kernel)
example : Entails [.or (letter 0) (letter 1), .imp (letter 0) (letter 2),
    .imp (letter 1) (letter 2)] (letter 2) :=
  propValid_sound (by decide +kernel)

/-! ## The kernel evaluates the test -/

example : propValid [.iff (letter 0) (letter 1), letter 1] (letter 0) = true := by decide +kernel
example : propValid [each 0] (.atom 0 [.const 0]) = false := by decide +kernel

end BarocoTest.Logic.Prop
