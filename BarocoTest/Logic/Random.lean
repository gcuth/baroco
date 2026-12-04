import Baroco.Logic.Prop
import Baroco.Logic.Search

/-!
# Random tests of the logic

The specification, section 17.1: `propValid` and the search for countermodels
are compared with brute-force enumeration, on random forms over at most three
letters and domains of at most two things.

The forms come from a fixed rule (a linear congruential generator), so each
run of the tests reads the same forms. The enumeration is that of the finite
models: each model with one thing or two things, each table of each
predicate, and each thing of the one constant. A step is valid on these
models if no such model has its premises and not its conclusion.
-/

namespace BarocoTest.Logic.Random

open Baroco.Logic
open Baroco.Logic.Search

/-- The next number of the pseudo-random series after `seed`. -/
def next (seed : Nat) : Nat := (seed * 1103515245 + 12345) % 2147483648

/-- A number below `bound` from a seed. The low bits of the series have a short period, so
the number comes from the high bits. -/
def pick (seed bound : Nat) : Nat := (seed / 65536) % bound

/-! ## Propositional forms -/

/-- A random form over the three letters with the numbers 0, 1 and 2, with at most `depth`
connectives on a path, and the seed after it. -/
def letterForm : Nat → Nat → Form × Nat
  | 0, seed => (.atom (pick seed 3) [], next seed)
  | depth + 1, seed =>
    let (left, afterLeft) := letterForm depth (next seed)
    let (right, afterRight) := letterForm depth afterLeft
    match pick seed 8 with
    | 0 => (.atom (pick (next seed) 3) [], afterLeft)
    | 1 => (.not left, afterLeft)
    | 2 => (.and left right, afterRight)
    | 3 => (.or left right, afterRight)
    | 4 => (.imp left right, afterRight)
    | 5 => (.iff left right, afterRight)
    | 6 => (.fls, next seed)
    | _ => (.imp left right, afterRight)

/-- The models of the three letters: a domain of one thing, and each choice of the letters
that are true. -/
def rows : List FinModel :=
  (subsets [0, 1, 2]).map fun chosen => { n := 0, pred := chosen.map (·, [[]]) }

/-- A random step over the three letters: at most two premises and a conclusion. -/
def letterStep (seed : Nat) : List Form × Form :=
  let (first, afterFirst) := letterForm 3 (next seed)
  let (second, afterSecond) := letterForm 3 afterFirst
  let (conclusion, _) := letterForm 3 afterSecond
  ((([first, second]).take (pick seed 3)), conclusion)

/-- Is the step valid on each row: has no row its premises and not its conclusion? -/
def validOnRows (step : List Form × Form) : Bool :=
  rows.all fun row => !(step.1.all (·.evalFin row [])) || step.2.evalFin row []

/-- The seeds of the random steps. -/
def seeds (count : Nat) : List Nat := (List.range count).map fun number => next (number * 7919 + 1)

#guard rows.length = 8
-- `propValid` gives the answer of the enumeration for each of 600 random steps.
#guard (seeds 600).all fun seed =>
  let step := letterStep seed
  propValid step.1 step.2 == validOnRows step
-- The sample has valid steps and steps that are not valid, with no premise, one and two.
#guard ((seeds 600).filter fun seed => validOnRows (letterStep seed)).length > 100
#guard ((seeds 600).filter fun seed => !validOnRows (letterStep seed)).length > 100
#guard ((seeds 600).map fun seed => (letterStep seed).1.length).eraseDups.length = 3

/-! ## Forms with quantifiers -/

/-- A random term with `scope` quantifiers around it: a variable of one of them, or the
constant 0. -/
def term (scope seed : Nat) : Term :=
  if scope == 0 || pick seed 5 == 0 then .const 0 else .var (pick (next seed) scope)

/-- A random atom over three predicates: the predicates 0 and 1 have one argument, and the
predicate 2 has two. One atom in six is an equation. -/
def atom (scope seed : Nat) : Form :=
  let first := term scope (next seed)
  let second := term scope (next (next seed))
  match pick seed 6 with
  | 0 | 1 => .atom 0 [first]
  | 2 | 3 => .atom 1 [first]
  | 4 => .atom 2 [first, second]
  | _ => .eq first second

/-- A random form over the three predicates, with at most `depth` operators on a path and
`scope` quantifiers around it, and the seed after it. The form is closed. -/
def predForm : Nat → Nat → Nat → Form × Nat
  | 0, scope, seed => (atom scope seed, next (next (next seed)))
  | depth + 1, scope, seed =>
    let (left, afterLeft) := predForm depth scope (next seed)
    let (right, afterRight) := predForm depth scope afterLeft
    let (body, afterBody) := predForm depth (scope + 1) (next seed)
    match pick seed 9 with
    | 0 => (atom scope (next seed), afterLeft)
    | 1 => (.not left, afterLeft)
    | 2 => (.and left right, afterRight)
    | 3 => (.or left right, afterRight)
    | 4 => (.imp left right, afterRight)
    | 5 => (.iff left right, afterRight)
    | 6 | 7 => (.all body, afterBody)
    | _ => (.ex body, afterBody)

/-- A random step over the three predicates: at most two premises and a conclusion. -/
def predStep (seed : Nat) : List Form × Form :=
  let (first, afterFirst) := predForm 3 0 (next seed)
  let (second, afterSecond) := predForm 3 0 afterFirst
  let (conclusion, _) := predForm 3 0 afterSecond
  ((([first, second]).take (pick seed 3)), conclusion)

/-- Each finite model with `size` things for the three predicates and the one constant. -/
def modelsOf (size : Nat) : List FinModel :=
  let things := List.range size
  let pairs := things.flatMap fun first => things.map fun second => [first, second]
  (subsets (things.map ([·]))).flatMap fun zero =>
    (subsets (things.map ([·]))).flatMap fun one =>
      (subsets pairs).flatMap fun two =>
        things.map fun thing =>
          { n := size - 1, pred := [(0, zero), (1, one), (2, two)], const := [thing] }

/-- The models of the enumeration: those with one thing, and then those with two. -/
def models : List FinModel := modelsOf 1 ++ modelsOf 2

/-- Does a model have the premises of a step, and not its conclusion? -/
def refutes (step : List Form × Form) (model : FinModel) : Bool :=
  step.1.all (·.evalFin model []) && !step.2.evalFin model []

/-- Does the search agree with the enumeration about a step? If a model of the enumeration
refutes the step, the search finds a model that refutes it, with no more things than the
smallest such model. If no model refutes the step, the search says so. -/
def agrees (step : List Form × Form) : Bool :=
  match countermodel step.1 step.2 { maxDomain := 2, budget := 100000 } with
  | .found model =>
    refutes step model &&
      (models.find? (refutes step)).any fun smallest => model.n == smallest.n
  | .absent => !models.any (refutes step)
  | .stopped => false

#guard (modelsOf 1).length = 8 && (modelsOf 2).length = 512
-- A form of the generator is closed, and it has no modal operator.
#guard (seeds 300).all fun seed =>
  let step := predStep seed
  (step.2 :: step.1).all fun form => form.isClosed && !form.isModal
-- The search gives the answer of the enumeration for each of 300 random steps.
#guard (seeds 300).all fun seed => agrees (predStep seed)
-- The sample has steps with a countermodel of one thing, steps whose smallest countermodel
-- has two things, and steps with no countermodel.
#guard ((seeds 300).filter fun seed =>
    (models.find? (refutes (predStep seed))).any (·.n == 0)).length > 30
#guard ((seeds 300).filter fun seed =>
    (models.find? (refutes (predStep seed))).any (·.n == 1)).length > 5
#guard ((seeds 300).filter fun seed => !models.any (refutes (predStep seed))).length > 30
-- A step that is valid by propositional reasoning has no countermodel in the enumeration.
#guard (seeds 300).all fun seed =>
  let step := predStep seed
  !propValid step.1 step.2 || !models.any (refutes step)

end BarocoTest.Logic.Random
