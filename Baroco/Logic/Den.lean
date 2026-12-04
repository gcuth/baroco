import Baroco.Logic.Form

/-!
# Models, denotation and entailment

The meaning of a form is its truth in a model (the specification, section
11.5). A model has a domain of things, a relation for each predicate and a
thing for each constant. The domain is a type with one thing at least. A
predicate with the number `p` is true of a list of things, or not. A model
gives each number a relation and each number a thing, so it is a model for
each signature.

`Form.den` is the truth of a form in a model, for an environment: the list
of the things of the bound variables, innermost first. A variable with no
quantifier around it has the default thing of the domain, so the function is
total. The forms of a reading are closed, and their truth does not depend on
this choice.

`Entails` says that a conclusion is true in each model in which each premise
is true. A verdict of the logic is a proof or a refutation of such a
statement.

The modal operators have no meaning of their own here: `box` and `dia` are
true where their body is true. No check of this build accepts a form with a
modal operator, so no verdict rests on this clause. The modal steps of a
later milestone give the operators their meaning, with worlds in the models.
-/

namespace Baroco.Logic

/-- A model with the domain `D`: a relation for each predicate, and a thing for each
constant. -/
structure Model (D : Type) where
  /-- Is the predicate with the number `p` true of these things? -/
  pred : Nat → List D → Prop
  /-- The thing of the constant with the number `c`. -/
  const : Nat → D

/-- The thing of a term in a model, for an environment. A variable with no thing in the
environment has the default thing of the domain. -/
def Term.den {D : Type} [Inhabited D] (M : Model D) (env : List D) : Term → D
  | .var i => env.getD i default
  | .const c => M.const c

/-- The truth of a form in a model, for an environment: the things of the bound variables,
innermost first. -/
def Form.den {D : Type} [Inhabited D] (M : Model D) : List D → Form → Prop
  | env, .atom p args => M.pred p (args.map (·.den M env))
  | env, .eq a b => a.den M env = b.den M env
  | _, .fls => False
  | env, .imp a b => a.den M env → b.den M env
  | env, .and a b => a.den M env ∧ b.den M env
  | env, .or a b => a.den M env ∨ b.den M env
  | env, .not a => ¬ a.den M env
  | env, .iff a b => (a.den M env ↔ b.den M env)
  | env, .all body => ∀ thing : D, body.den M (thing :: env)
  | env, .ex body => ∃ thing : D, body.den M (thing :: env)
  | env, .box _ a => a.den M env
  | env, .dia _ a => a.den M env

/-- The premises `Γ` entail the conclusion `φ`: the conclusion is true in each model in
which each premise is true. -/
def Entails (Γ : List Form) (φ : Form) : Prop :=
  ∀ (D : Type) [Inhabited D] (M : Model D), (∀ γ ∈ Γ, γ.den M []) → φ.den M []

/-- A premise entails itself. -/
theorem Entails.of_mem {Γ : List Form} {φ : Form} (isPremise : φ ∈ Γ) : Entails Γ φ :=
  fun _ _ _ holds => holds φ isPremise

/-- More premises entail what fewer premises entail. -/
theorem Entails.mono {Γ Δ : List Form} {φ : Form} (isPart : ∀ γ ∈ Γ, γ ∈ Δ)
    (entails : Entails Γ φ) : Entails Δ φ :=
  fun D _ M holds => entails D M fun γ isPremise => holds γ (isPart γ isPremise)

/-- Premises that entail the form that is never true entail each form. -/
theorem Entails.of_fls {Γ : List Form} {φ : Form} (absurd : Entails Γ .fls) : Entails Γ φ :=
  fun D _ M holds => (absurd D M holds).elim

/-- Premises that entail a form and the form itself entail what the premises with this form
entail: a conclusion can be a premise of the next step. -/
theorem Entails.cut {Γ : List Form} {φ ψ : Form} (first : Entails Γ φ)
    (second : Entails (φ :: Γ) ψ) : Entails Γ ψ :=
  fun D _ M holds => second D M fun γ isPremise => by
    cases isPremise with
    | head => exact first D M holds
    | tail _ isRest => exact holds γ isRest

end Baroco.Logic
