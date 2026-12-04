import Baroco.Logic.Den

/-!
# Finite models

A finite model is a model as data (the specification, section 11.5). Its
domain is the numbers from 0 to `n`, so it has one thing at least. A
predicate has a table: the lists of numbers of which it is true. A constant
has the number of its thing.

`Form.evalFin` computes the truth of a form in a finite model. `evalFin_iff`
is the proof that this computation agrees with the meaning of the form
(`Form.den`) in the model that the data describes (`FinModel.toModel`). So a
finite model in which the premises of a step are true and its conclusion is
false refutes the step (`countermodel_refutes`), and a finite model in which
some premises are true shows that they are consistent (`model_satisfies`).
The kernel can check the two conditions by computation.

The data can have a number that is no thing of the domain. A row of a table
with such a number is true of no things. A constant with such a number, or
with no number, has the thing 0.
-/

namespace Baroco.Logic

/-- A finite model: the domain is the numbers from 0 to `n`. -/
structure FinModel where
  /-- The largest thing of the domain: the domain has `n + 1` things. -/
  n : Nat
  /-- The table of each predicate: the number of the predicate, and the lists of things of
  which it is true. A predicate with no table is true of nothing. -/
  pred : List (Nat × List (List Nat)) := []
  /-- The thing of each constant, in the order of the constants of the signature. -/
  const : List Nat := []
  deriving DecidableEq, Repr

namespace FinModel

/-- The table of the predicate with the number `p`. -/
def table (M : FinModel) (p : Nat) : List (List Nat) :=
  ((M.pred.find? (·.1 == p)).map (·.2)).getD []

/-- Is the predicate with the number `p` true of these things? -/
def holds (M : FinModel) (p : Nat) (things : List (Fin (M.n + 1))) : Bool :=
  (M.table p).contains (things.map (·.val))

/-- The thing of the constant with the number `c`. -/
def thing (M : FinModel) (c : Nat) : Fin (M.n + 1) :=
  let given := M.const.getD c 0
  if inDomain : given < M.n + 1 then ⟨given, inDomain⟩ else 0

/-- The things of the domain, from 0. -/
def things (M : FinModel) : List (Fin (M.n + 1)) := List.finRange (M.n + 1)

/-- The model that the data of a finite model describes. -/
def toModel (M : FinModel) : Model (Fin (M.n + 1)) :=
  { pred := fun p args => M.holds p args = true
    const := M.thing }

end FinModel

/-- The thing of a term in a finite model, for an environment. -/
def Term.evalFin (M : FinModel) (env : List (Fin (M.n + 1))) : Term → Fin (M.n + 1)
  | .var i => env.getD i default
  | .const c => M.thing c

/-- The truth of a form in a finite model, for an environment: a computation. -/
def Form.evalFin (M : FinModel) : List (Fin (M.n + 1)) → Form → Bool
  | env, .atom p args => M.holds p (args.map (·.evalFin M env))
  | env, .eq a b => decide (a.evalFin M env = b.evalFin M env)
  | _, .fls => false
  | env, .imp a b => !a.evalFin M env || b.evalFin M env
  | env, .and a b => a.evalFin M env && b.evalFin M env
  | env, .or a b => a.evalFin M env || b.evalFin M env
  | env, .not a => !a.evalFin M env
  | env, .iff a b => a.evalFin M env == b.evalFin M env
  | env, .all body => M.things.all fun thing => body.evalFin M (thing :: env)
  | env, .ex body => M.things.any fun thing => body.evalFin M (thing :: env)
  | env, .box _ a => a.evalFin M env
  | env, .dia _ a => a.evalFin M env

/-- The thing that the computation gives to a term is the thing of the term in the model of
the data. -/
theorem Term.evalFin_eq (M : FinModel) (env : List (Fin (M.n + 1))) (term : Term) :
    term.evalFin M env = term.den M.toModel env := by
  cases term <;> rfl

/-- The computation of the truth of a form in a finite model agrees with the meaning of the
form in the model of the data. -/
theorem evalFin_iff (M : FinModel) :
    ∀ (env : List (Fin (M.n + 1))) (φ : Form), φ.evalFin M env = true ↔ φ.den M.toModel env
  | env, .atom p args => by
    have sameThings : args.map (·.evalFin M env) = args.map (·.den M.toModel env) :=
      List.map_congr_left fun term _ => Term.evalFin_eq M env term
    simp [Form.evalFin, Form.den, FinModel.toModel, sameThings]
  | env, .eq a b => by
    simp [Form.evalFin, Form.den, Term.evalFin_eq]
  | _, .fls => by simp [Form.evalFin, Form.den]
  | env, .not a => by
    have inner := evalFin_iff M env a
    simp only [Form.evalFin, Form.den, ← inner]
    cases a.evalFin M env <;> simp
  | env, .imp a b => by
    have left := evalFin_iff M env a
    have right := evalFin_iff M env b
    simp only [Form.evalFin, Form.den, ← left, ← right]
    cases a.evalFin M env <;> cases b.evalFin M env <;> simp
  | env, .and a b => by
    have left := evalFin_iff M env a
    have right := evalFin_iff M env b
    simp only [Form.evalFin, Form.den, ← left, ← right]
    cases a.evalFin M env <;> cases b.evalFin M env <;> simp
  | env, .or a b => by
    have left := evalFin_iff M env a
    have right := evalFin_iff M env b
    simp only [Form.evalFin, Form.den, ← left, ← right]
    cases a.evalFin M env <;> cases b.evalFin M env <;> simp
  | env, .iff a b => by
    have left := evalFin_iff M env a
    have right := evalFin_iff M env b
    simp only [Form.evalFin, Form.den, ← left, ← right]
    cases a.evalFin M env <;> cases b.evalFin M env <;> simp
  | env, .all body => by
    simp only [Form.evalFin, Form.den, List.all_eq_true, FinModel.things, List.mem_finRange,
      forall_const]
    exact forall_congr' fun thing => evalFin_iff M (thing :: env) body
  | env, .ex body => by
    simp only [Form.evalFin, Form.den, List.any_eq_true, FinModel.things, List.mem_finRange,
      true_and]
    exact exists_congr fun thing => evalFin_iff M (thing :: env) body
  | env, .box _ a => by
    simpa [Form.evalFin, Form.den] using evalFin_iff M env a
  | env, .dia _ a => by
    simpa [Form.evalFin, Form.den] using evalFin_iff M env a

/-- A finite model in which each premise is true and the conclusion is false refutes a step:
the premises do not entail the conclusion. -/
theorem countermodel_refutes {Γ : List Form} {φ : Form} (M : FinModel)
    (refutes : (Γ.all (·.evalFin M []) && !φ.evalFin M []) = true) : ¬ Entails Γ φ := by
  intro entails
  have ⟨premises, conclusion⟩ := (Bool.and_eq_true _ _).mp refutes
  have holds := entails (Fin (M.n + 1)) M.toModel fun γ isPremise =>
    (evalFin_iff M [] γ).mp (List.all_eq_true.mp premises γ isPremise)
  simp [(evalFin_iff M [] φ).mpr holds] at conclusion

/-- A finite model in which each premise is true shows that the premises are consistent:
they do not entail the form that is never true. -/
theorem model_satisfies {Γ : List Form} (M : FinModel)
    (satisfies : Γ.all (·.evalFin M []) = true) : ¬ Entails Γ .fls :=
  countermodel_refutes M (by simp [satisfies, Form.evalFin])

end Baroco.Logic
