import Baroco.Logic.FinModel

/-!
# Finite model search

`satisfy` looks for a finite model where every form in a list is true. A
model of a step's premises shows that they are consistent. A model of the
premises and the negated conclusion is a countermodel: it shows that the step
is not valid (`countermodel`).

The search tries domains of 1, 2, … up to `maxDomain` elements. For each
domain and each assignment of elements to constants, it removes the
quantifiers: a universal becomes a conjunction over the domain, and an
existential a disjunction. What remains is a problem over the truth values of
ground atoms (predicates applied to elements). The search assigns one ground
atom at a time, evaluates the forms under the values so far, and backtracks
when a form becomes false.

The result needs no trust. Every form is true in a returned model by
computation (`Form.evalFin`): `satisfy` checks this before it returns a
model, and a certificate checks it again in the kernel.

The search has a budget: the number of values it may assign to ground atoms.
A step count instead of a clock makes every run return the same result on
every machine; the server separately stops a process that runs too long. If
the budget runs out, the search has no answer (`Outcome.stopped`). If every
domain is exhausted, no model with at most `maxDomain` elements exists
(`Outcome.absent`).
-/

namespace Baroco.Logic.Search

/-- A form without quantifiers or terms: ground atoms and connectives. -/
inductive Ground where
  /-- Predicate `p` is true of the given elements. -/
  | atom (p : Nat) (things : List Nat)
  /-- A form with a known truth value. -/
  | known (value : Bool)
  /-- The form is not true. -/
  | not (a : Ground)
  /-- Both forms are true. -/
  | and (a b : Ground)
  /-- At least one of the forms is true. -/
  | or (a b : Ground)
  /-- Both forms have the same truth value. -/
  | iff (a b : Ground)
  deriving DecidableEq, Repr

namespace Ground

/-- Negates a ground form, simplifying to a known value where possible. -/
def neg : Ground → Ground
  | .known value => .known !value
  | .not a => a
  | a => .not a

/-- Conjoins two ground forms, simplifying to a known value where the parts allow it. -/
def conj : Ground → Ground → Ground
  | .known true, b => b
  | .known false, _ => .known false
  | a, .known true => a
  | _, .known false => .known false
  | a, b => .and a b

/-- Disjoins two ground forms, simplifying to a known value where the parts allow it. -/
def disj : Ground → Ground → Ground
  | .known false, b => b
  | .known true, _ => .known true
  | a, .known false => a
  | _, .known true => .known true
  | a, b => .or a b

/-- The ground form that says two ground forms have the same truth value, simplified where a
part is known. -/
def same : Ground → Ground → Ground
  | .known true, b => b
  | .known false, b => b.neg
  | a, .known true => a
  | a, .known false => a.neg
  | a, b => .iff a b

end Ground

/-- The element a term denotes, given the elements of the constants and an environment. A
variable or constant without an element denotes 0. -/
def thingOf (consts env : List Nat) : Term → Nat
  | .var i => env.getD i 0
  | .const c => consts.getD c 0

/-- Removes the quantifiers of a form over a domain of `size` elements, given the elements
of the constants and an environment. A modal operator reads as its body, as in
`Form.den`. -/
def ground (size : Nat) (consts : List Nat) : List Nat → Form → Ground
  | env, .atom p args => .atom p (args.map (thingOf consts env))
  | env, .eq a b => .known (thingOf consts env a == thingOf consts env b)
  | _, .fls => .known false
  | env, .not a => (ground size consts env a).neg
  | env, .imp a b => (ground size consts env a).neg.disj (ground size consts env b)
  | env, .and a b => (ground size consts env a).conj (ground size consts env b)
  | env, .or a b => (ground size consts env a).disj (ground size consts env b)
  | env, .iff a b => (ground size consts env a).same (ground size consts env b)
  | env, .all body =>
    (List.range size).foldl (fun done thing => done.conj (ground size consts (thing :: env) body))
      (.known true)
  | env, .ex body =>
    (List.range size).foldl (fun done thing => done.disj (ground size consts (thing :: env) body))
      (.known false)
  | env, .box _ a => ground size consts env a
  | env, .dia _ a => ground size consts env a

/-- The values a search has assigned to ground atoms: the predicate, its arguments and the
value. -/
abbrev Values := List ((Nat × List Nat) × Bool)

/-- The truth value of a ground form under the assigned values, if they determine one. -/
def Ground.value (values : Values) : Ground → Option Bool
  | .atom p things => values.lookup (p, things)
  | .known value => some value
  | .not a => (a.value values).map (!·)
  | .and a b =>
    match a.value values, b.value values with
    | some false, _ | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | .or a b =>
    match a.value values, b.value values with
    | some true, _ | _, some true => some true
    | some false, some false => some false
    | _, _ => none
  | .iff a b =>
    match a.value values, b.value values with
    | some left, some right => some (left == right)
    | _, _ => none

/-- An unassigned ground atom of a form, for the search to assign next. It descends through a
negation, and into the left part of a binary connective if that part has no value, otherwise
into the right part. A form without a value always yields an atom. A form with a value may
yield one too, from a part that no longer matters, such as the right part of an `or` whose left
part is true. -/
def Ground.pending (values : Values) : Ground → Option (Nat × List Nat)
  | .atom p things => if (values.lookup (p, things)).isSome then none else some (p, things)
  | .known _ => none
  | .not a => a.pending values
  | .and a b | .or a b | .iff a b =>
    if (a.value values).isNone then a.pending values else b.pending values

/-- What a search found. -/
inductive Outcome where
  /-- A model where every form is true. -/
  | found (model : FinModel)
  /-- No model with at most `maxDomain` elements makes every form true. -/
  | absent
  /-- The search ran out of budget and has no answer. -/
  | stopped
  deriving DecidableEq, Repr

/-- Finds values for the ground atoms that make every form in `goals` true, if it can.
`depth` bounds the number of assigned atoms, and `budget` is the number of values the search
may still assign. Also returns the budget left. -/
def solve (goals : List Ground) : Nat → Nat → Values → Option Values × Nat
  | 0, budget, _ => (none, budget)
  | depth + 1, budget, values =>
    if goals.any (·.value values == some false) then (none, budget)
    else
      match goals.findSome? (·.pending values) with
      | none => (some values, budget)
      | some atom =>
        match budget with
        | 0 => (none, 0)
        | budget + 1 =>
          match solve goals depth budget ((atom, true) :: values) with
          | (some found, left) => (some found, left)
          | (none, 0) => (none, 0)
          | (none, left + 1) => solve goals depth left ((atom, false) :: values)

/-- The model over a domain of `size` elements, with `consts` as the elements of the
constants, where exactly the ground atoms assigned `true` are true. -/
def modelOf (size : Nat) (consts : List Nat) (values : Values) : FinModel :=
  let trueOf := (values.filter (·.2)).map (·.1)
  let preds := (trueOf.map (·.1)).eraseDups
  { n := size - 1
    pred := preds.map fun p => (p, (trueOf.filter (·.1 == p)).map (·.2))
    const := consts }

/-- Every list of `count` elements of a domain of `size` elements: all ways to assign an
element to each of `count` constants. -/
def choices (size : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | count + 1 => (choices size count).flatMap fun rest => (List.range size).map (· :: rest)

/-- Number of ground atoms in a ground form, counting repeats: a bound on how many atoms a
search assigns. -/
def Ground.atoms : Ground → Nat
  | .atom .. => 1
  | .known _ => 0
  | .not a => a.atoms
  | .and a b | .or a b | .iff a b => a.atoms + b.atoms

/-- Searches the domain of `size` elements, trying each assignment of elements to constants
in `ways`. Returns the model, if found, and the budget left, which shows whether the search
ran out. -/
def searchSize (forms : List Form) (size : Nat) : List (List Nat) → Nat → Option FinModel × Nat
  | [], budget => (none, budget)
  | consts :: ways, budget =>
    let goals := forms.map (ground size consts [])
    let depth := (goals.map (·.atoms)).sum + 1
    match solve goals depth budget [] with
    | (some values, left) =>
      let model := modelOf size consts values
      if forms.all (·.evalFin model []) then (some model, left) else searchSize forms size ways left
    | (none, 0) => (none, 0)
    | (none, left) => searchSize forms size ways left

/-- One more than the index of the constant in a term, or 0 for a variable. -/
def Term.constCount : Term → Nat
  | .var _ => 0
  | .const c => c + 1

/-- Number of constants a form needs: one more than the largest constant index in the
form. -/
def constCount : Form → Nat
  | .atom _ args => (args.map Term.constCount).foldl max 0
  | .eq a b => max (Term.constCount a) (Term.constCount b)
  | .fls => 0
  | .not a | .all a | .ex a | .box _ a | .dia _ a => constCount a
  | .imp a b | .and a b | .or a b | .iff a b => max (constCount a) (constCount b)

/-- Limits of a search. -/
structure Limits where
  /-- Largest domain size the search tries. -/
  maxDomain : Nat := 4
  /-- Number of values the search may assign to ground atoms. -/
  budget : Nat := 20000
  deriving DecidableEq, Repr

/-- Searches the domains of the given sizes, in order. -/
def searchSizes (forms : List Form) (consts : Nat) : List Nat → Nat → Outcome
  | [], _ => .absent
  | size :: sizes, budget =>
    match searchSize forms size (choices size consts) budget with
    | (some model, _) => .found model
    | (none, 0) => .stopped
    | (none, left) => searchSizes forms consts sizes left

/-- Searches for a finite model where every form in `forms` is true, within the limits. The
search tries domain sizes from 1 to `maxDomain`. -/
def satisfy (forms : List Form) (limits : Limits := {}) : Outcome :=
  searchSizes forms ((forms.map constCount).foldl max 0)
    ((List.range limits.maxDomain).map (· + 1)) limits.budget

/-- Searches for a finite model where every premise of `Γ` is true and the conclusion `φ` is
false, within the limits. -/
def countermodel (Γ : List Form) (φ : Form) (limits : Limits := {}) : Outcome :=
  satisfy (Γ ++ [.not φ]) limits

/-! ## Soundness: the search returns only models -/

/-- Every form is true in a model that the search of one domain returns. -/
theorem searchSize_sound {forms : List Form} {size : Nat} {model : FinModel} :
    ∀ {ways : List (List Nat)} {budget left : Nat},
      searchSize forms size ways budget = (some model, left) →
        forms.all (·.evalFin model []) = true
  | [], _, _, found => by simp [searchSize] at found
  | consts :: ways, budget, left, found => by
    simp only [searchSize] at found
    split at found
    · split at found
      · next isModel =>
        have same := (Prod.mk.inj found).1
        rw [Option.some.injEq] at same
        rw [← same]
        exact isModel
      · exact searchSize_sound found
    · simp at found
    · exact searchSize_sound found

/-- Every form is true in a model that the search of several domains returns. -/
theorem searchSizes_sound {forms : List Form} {consts : Nat} {model : FinModel} :
    ∀ {sizes : List Nat} {budget : Nat},
      searchSizes forms consts sizes budget = .found model →
        forms.all (·.evalFin model []) = true
  | [], _, found => by simp [searchSizes] at found
  | size :: sizes, budget, found => by
    simp only [searchSizes] at found
    split at found
    · next isFound =>
      rw [Outcome.found.injEq] at found
      rw [← found]
      exact searchSize_sound isFound
    · simp at found
    · exact searchSizes_sound found

/-- Every form is true in a model that `satisfy` returns. -/
theorem satisfy_sound {forms : List Form} {limits : Limits} {model : FinModel}
    (found : satisfy forms limits = .found model) : forms.all (·.evalFin model []) = true :=
  searchSizes_sound found

/-- In a model that `countermodel` returns, every premise is true and the conclusion is
false. -/
theorem countermodel_sound {Γ : List Form} {φ : Form} {limits : Limits} {model : FinModel}
    (found : countermodel Γ φ limits = .found model) :
    (Γ.all (·.evalFin model []) && !φ.evalFin model []) = true := by
  have each := satisfy_sound found
  simpa [List.all_append, Form.evalFin] using each

end Baroco.Logic.Search
