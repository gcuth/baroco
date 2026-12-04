import Baroco.Logic.Search

/-!
# Tests for `Baroco.Logic.Search`
-/

namespace BarocoTest.Logic.Search

open Baroco.Logic
open Baroco.Logic.Search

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

/-- A predicate with no argument. -/
def letter (p : Nat) : Form := .atom p []

/-- The number of things of the model that a search found, or 0 for no model. -/
def sizeOf : Outcome → Nat
  | .found model => model.n + 1
  | _ => 0

/-- Does a search give a model in which each of the forms is true? -/
def gives (forms : List Form) (limits : Limits := {}) : Bool :=
  match satisfy forms limits with
  | .found model => forms.all (·.evalFin model [])
  | _ => false

/-! ## Forms without quantifiers -/

-- A form about each thing is a conjunction, and a form about some thing is a disjunction.
#guard ground 2 [] [] (.all (.atom 0 [.var 0])) = .and (.atom 0 [0]) (.atom 0 [1])
#guard ground 2 [] [] (.ex (.atom 0 [.var 0])) = .or (.atom 0 [0]) (.atom 0 [1])
#guard ground 1 [] [] eachHasACause = .or (.not (.atom 0 [0])) (.atom 1 [0, 0])
-- An equation has a known value, and a form with a known part is smaller.
#guard ground 2 [] [] (.all (.all (.eq (.var 0) (.var 1)))) = .known false
#guard ground 1 [] [] (.all (.all (.eq (.var 0) (.var 1)))) = .known true
#guard ground 2 [] [] (.all (.imp (Form.ne (.var 0) (.const 0)) (.atom 0 [.var 0]))) = .atom 0 [1]
#guard ground 3 [2, 0] [] (.atom 1 [.const 0, .const 1]) = .atom 1 [2, 0]
#guard ground 2 [] [] (.iff .fls (.atom 0 [])) = .not (.atom 0 [])
#guard ground 2 [] [] (.not (.not (.atom 0 []))) = .atom 0 []
-- A modal operator is read as its body.
#guard ground 2 [] [] (.box 0 (.dia 1 (.atom 0 []))) = .atom 0 []
-- The value of a ground form with some values, and an atom with no value that it needs.
#guard (Ground.and (.atom 0 [0]) (.atom 0 [1])).value [((0, [0]), false)] = some false
#guard (Ground.and (.atom 0 [0]) (.atom 0 [1])).value [((0, [0]), true)] = none
#guard (Ground.or (.atom 0 [0]) (.atom 0 [1])).value [((0, [1]), true)] = some true
#guard (Ground.iff (.atom 0 [0]) (.not (.atom 0 [1]))).value [((0, [1]), true), ((0, [0]), false)] =
  some true
#guard (Ground.and (.atom 0 [0]) (.atom 0 [1])).pending [((0, [0]), true)] = some (0, [1])
#guard (Ground.or (.known false) (.atom 2 [1, 1])).pending [] = some (2, [1, 1])
#guard choices 2 2 = [[0, 0], [1, 0], [0, 1], [1, 1]] && choices 3 0 = [[]]
#guard constCount (.and (.atom 0 [.const 2, .var 0]) (.eq (.const 0) (.var 1))) = 3
#guard constCount eachHasACause = 0

/-! ## Models -/

-- A letter has a model with one thing, and a letter with its denial has no model.
#guard sizeOf (satisfy [letter 0]) = 1 && gives [letter 0, .not (letter 1)]
#guard satisfy [letter 0, .not (letter 0)] = .absent && satisfy [.fls] = .absent
#guard gives [] && sizeOf (satisfy []) = 1
-- The premises of the worked example are consistent.
#guard gives [eachHasACause, causeIsFirst] && sizeOf (satisfy [eachHasACause, causeIsFirst]) = 1
-- The search finds the smallest domain: two things that are not one thing, and three.
#guard sizeOf (satisfy [.ex (.ex (Form.ne (.var 0) (.var 1)))]) = 2
#guard sizeOf (satisfy [.ex (.ex (.ex (.and (Form.ne (.var 0) (.var 1))
    (.and (Form.ne (.var 0) (.var 2)) (Form.ne (.var 1) (.var 2))))))]) = 3
-- Five things that are five need a domain that the search does not read.
#guard satisfy [.ex (.ex (Form.ne (.var 0) (.var 1)))] { maxDomain := 1 } = .absent
-- A relation with no end: each thing is before some thing, no thing is before itself, and
-- the relation is transitive. No finite model has it.
#guard satisfy [.all (.ex (.atom 0 [.var 1, .var 0])), .all (.not (.atom 0 [.var 0, .var 0])),
    .all (.all (.all (.imp (.and (.atom 0 [.var 2, .var 1]) (.atom 0 [.var 1, .var 0]))
      (.atom 0 [.var 2, .var 0]))))] { maxDomain := 3 } = .absent
-- Constants: two constants that are two things, and a predicate that is true of one only.
#guard gives [Form.ne (.const 0) (.const 1)] && sizeOf (satisfy [Form.ne (.const 0) (.const 1)]) = 2
#guard gives [.atom 0 [.const 0], .not (.atom 0 [.const 1])]
#guard satisfy [.eq (.const 0) (.const 1), .atom 0 [.const 0], .not (.atom 0 [.const 1])] = .absent

/-! ## Countermodels -/

-- The first step of the worked example is not valid, and its smallest countermodel has two
-- things: no countermodel with one thing exists.
#guard sizeOf (countermodel [eachHasACause] oneCausedEach) = 2
#guard countermodel [eachHasACause] oneCausedEach { maxDomain := 1 } = .absent
#guard match countermodel [eachHasACause] oneCausedEach with
  | .found model => eachHasACause.evalFin model [] && !oneCausedEach.evalFin model []
  | _ => false
-- The step in the other direction is valid, and so is the second step of the worked
-- example: no countermodel with at most three things exists.
#guard countermodel [oneCausedEach] eachHasACause = .absent
#guard countermodel [oneCausedEach, causeIsFirst] oneIsFirst { maxDomain := 3 } = .absent
-- A conditional with its consequent does not give its antecedent.
#guard sizeOf (countermodel [.imp (letter 0) (letter 1), letter 1] (letter 0)) = 1
#guard countermodel [.imp (letter 0) (letter 1), letter 0] (letter 1) = .absent

/-! ## The budget -/

-- With no budget, the search has no answer. With a small budget, it has none for a form
-- that needs many values.
#guard satisfy [letter 0] { budget := 0 } = .stopped
#guard sizeOf (satisfy [letter 0] { budget := 1 }) = 1
#guard countermodel [oneCausedEach, causeIsFirst] oneIsFirst { budget := 50 } = .stopped
-- A search with no domain reads nothing.
#guard satisfy [letter 0] { maxDomain := 0 } = .absent

/-! ## The kernel evaluates the search -/

example : sizeOf (countermodel [eachHasACause] oneCausedEach) = 2 := by decide +kernel
example : satisfy [letter 0, .not (letter 0)] = .absent := by decide +kernel

end BarocoTest.Logic.Search
