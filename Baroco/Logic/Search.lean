import Baroco.Logic.FinModel

/-!
# The search for finite models

`satisfy` looks for a finite model in which each form of a list is true (the
specification, section 11.6). A model of the premises of a step shows that
they are consistent. A model of the premises and of the denial of the
conclusion is a countermodel: it shows that the step is not valid
(`countermodel`).

The search reads the domains with 1 thing, with 2 things, and so on to
`maxDomain` things. For a domain and a thing for each constant, it writes
each form without quantifiers: a form about each thing is a conjunction, and
a form about some thing is a disjunction. What stays is a question about the
truth values of the ground atoms: the predicates with things as their
arguments. The search gives a value to one ground atom at a time, reads the
forms with the values that it has, and goes back when a form is false.

The result of a search needs no trust. A model that the search gives is true
of each form by computation (`Form.evalFin`): `satisfy` computes this before
it gives a model, and a certificate computes it again in the kernel.

The search has a budget: the number of values that it can give to ground
atoms. The specification gives the search a time. A count of steps gives
each run the same result on each machine, and the server stops a process
that takes too much time. With the budget at its end, the search has no
answer (`Outcome.stopped`). With each domain read to its end, no model with
at most `maxDomain` things exists (`Outcome.absent`).
-/

namespace Baroco.Logic.Search

/-- A form without quantifiers and without terms: ground atoms and connectives. -/
inductive Ground where
  /-- The predicate with the number `p` is true of these things. -/
  | atom (p : Nat) (things : List Nat)
  /-- A form with a known truth value. -/
  | known (value : Bool)
  /-- The form is not true. -/
  | not (a : Ground)
  /-- The two forms are true. -/
  | and (a b : Ground)
  /-- One of the two forms is true. -/
  | or (a b : Ground)
  /-- The two forms have one truth value. -/
  | iff (a b : Ground)
  deriving DecidableEq, Repr

namespace Ground

/-- The denial of a ground form, with a known value where the form has one. -/
def neg : Ground → Ground
  | .known value => .known !value
  | .not a => a
  | a => .not a

/-- The conjunction of two ground forms, with a known value where the parts give one. -/
def conj : Ground → Ground → Ground
  | .known true, b => b
  | .known false, _ => .known false
  | a, .known true => a
  | _, .known false => .known false
  | a, b => .and a b

/-- The disjunction of two ground forms, with a known value where the parts give one. -/
def disj : Ground → Ground → Ground
  | .known false, b => b
  | .known true, _ => .known true
  | a, .known false => a
  | _, .known true => .known true
  | a, b => .or a b

/-- The ground form that says that two ground forms have one truth value. -/
def same : Ground → Ground → Ground
  | .known true, b => b
  | .known false, b => b.neg
  | a, .known true => a
  | a, .known false => a.neg
  | a, b => .iff a b

end Ground

/-- The thing of a term in a domain, for the things of the constants and an environment. A
variable or a constant with no thing has the thing 0. -/
def thingOf (consts env : List Nat) : Term → Nat
  | .var i => env.getD i 0
  | .const c => consts.getD c 0

/-- A form without its quantifiers, for a domain of `size` things, the things of the
constants and an environment. A modal operator is read as its body, as in `Form.den`. -/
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

/-- The values that a search gave to ground atoms: the predicate, its things and the
value. -/
abbrev Values := List ((Nat × List Nat) × Bool)

/-- The truth value of a ground form with some values, if these values give it one. -/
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

/-- A ground atom with no value on which the value of a ground form depends, if the form has
no value yet: the first such atom in a part of the form with no value. -/
def Ground.pending (values : Values) : Ground → Option (Nat × List Nat)
  | .atom p things => if (values.lookup (p, things)).isSome then none else some (p, things)
  | .known _ => none
  | .not a => a.pending values
  | .and a b | .or a b | .iff a b =>
    if (a.value values).isNone then a.pending values else b.pending values

/-- What a search found. -/
inductive Outcome where
  /-- A model in which each form is true. -/
  | found (model : FinModel)
  /-- No model with at most `maxDomain` things makes each form true. -/
  | absent
  /-- The search used its budget, and it has no answer. -/
  | stopped
  deriving DecidableEq, Repr

/-- The values of the ground atoms that make each ground form of `goals` true, if the search
finds them. `depth` bounds the number of the atoms with a value, and `budget` is the number
of values that the search can still give. The result has the budget that is left. -/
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

/-- The model of a domain of `size` things with the things `consts` of the constants, in
which the ground atoms with the value `true` are true. -/
def modelOf (size : Nat) (consts : List Nat) (values : Values) : FinModel :=
  let trueOf := (values.filter (·.2)).map (·.1)
  let preds := (trueOf.map (·.1)).eraseDups
  { n := size - 1
    pred := preds.map fun p => (p, (trueOf.filter (·.1 == p)).map (·.2))
    const := consts }

/-- Each list of `count` things of a domain of `size` things: the ways to give a thing to
each of `count` constants. -/
def choices (size : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | count + 1 => (choices size count).flatMap fun rest => (List.range size).map (· :: rest)

/-- The number of the ground atoms of some ground forms, with repetition: a bound on the
number of the atoms that a search gives a value to. -/
def Ground.atoms : Ground → Nat
  | .atom .. => 1
  | .known _ => 0
  | .not a => a.atoms
  | .and a b | .or a b | .iff a b => a.atoms + b.atoms

/-- The search in the domain of `size` things, for each way to give things to the constants
in `ways`. The result has the budget that is left, and says if the search stopped at its
budget. -/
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

/-- The largest number of a constant in a term, plus one. -/
def Term.constCount : Term → Nat
  | .var _ => 0
  | .const c => c + 1

/-- The number of the constants that a form needs: the largest number of a constant in the
form, plus one. -/
def constCount : Form → Nat
  | .atom _ args => (args.map Term.constCount).foldl max 0
  | .eq a b => max (Term.constCount a) (Term.constCount b)
  | .fls => 0
  | .not a | .all a | .ex a | .box _ a | .dia _ a => constCount a
  | .imp a b | .and a b | .or a b | .iff a b => max (constCount a) (constCount b)

/-- The limits of a search. -/
structure Limits where
  /-- The largest number of things of a domain that the search reads. -/
  maxDomain : Nat := 4
  /-- The number of values that the search can give to ground atoms. -/
  budget : Nat := 20000
  deriving DecidableEq, Repr

/-- The search in the domains with the sizes `sizes`, in this order. -/
def searchSizes (forms : List Form) (consts : Nat) : List Nat → Nat → Outcome
  | [], _ => .absent
  | size :: sizes, budget =>
    match searchSize forms size (choices size consts) budget with
    | (some model, _) => .found model
    | (none, 0) => .stopped
    | (none, left) => searchSizes forms consts sizes left

/-- A finite model in which each form of `forms` is true, if the search finds one within its
limits. The search reads the domains from 1 thing to `maxDomain` things. -/
def satisfy (forms : List Form) (limits : Limits := {}) : Outcome :=
  searchSizes forms ((forms.map constCount).foldl max 0)
    ((List.range limits.maxDomain).map (· + 1)) limits.budget

/-- A finite model in which each premise of `Γ` is true and the conclusion `φ` is false, if
the search finds one within its limits. -/
def countermodel (Γ : List Form) (φ : Form) (limits : Limits := {}) : Outcome :=
  satisfy (Γ ++ [.not φ]) limits

/-! ## The search gives models only -/

/-- Each form is true in a model that the search in one domain gives. -/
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

/-- Each form is true in a model that the search in some domains gives. -/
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

/-- Each form is true in a model that `satisfy` gives. -/
theorem satisfy_sound {forms : List Form} {limits : Limits} {model : FinModel}
    (found : satisfy forms limits = .found model) : forms.all (·.evalFin model []) = true :=
  searchSizes_sound found

/-- In a model that `countermodel` gives, each premise is true and the conclusion is
false. -/
theorem countermodel_sound {Γ : List Form} {φ : Form} {limits : Limits} {model : FinModel}
    (found : countermodel Γ φ limits = .found model) :
    (Γ.all (·.evalFin model []) && !φ.evalFin model []) = true := by
  have each := satisfy_sound found
  simpa [List.all_append, Form.evalFin] using each

end Baroco.Logic.Search
