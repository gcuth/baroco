import Baroco.Logic.Form

/-!
# Models, denotation and entailment

The meaning of a form is its truth in a model. A model has a domain, a
relation for each predicate and an element for each constant. The domain is
any inhabited type. A model interprets every predicate index and every
constant index, so one model serves every signature.

`Form.den` is the truth of a form in a model under an environment: the values
of the bound variables, innermost first. A variable that the environment does
not cover takes the domain's default element, which keeps the function total.
The forms of a reading are closed, so their truth does not depend on this
choice.

`Entails` states that the conclusion is true in every model where every
premise is true. Every verdict of the logic proves or refutes such a
statement.

Here the modal operators are transparent: `box` and `dia` are true exactly
where their body is true. No verdict relies on this clause.
`Baroco.Logic.Modal` gives the operators their meaning with worlds, and
translates a modal step into a step without modal operators.
-/

namespace Baroco.Logic

/-- A model with domain `D`: a relation for each predicate and an element for each
constant. -/
structure Model (D : Type) where
  /-- Whether predicate `p` holds of the given elements. -/
  pred : Nat → List D → Prop
  /-- The element that constant `c` denotes. -/
  const : Nat → D

/-- The element a term denotes in a model under an environment. A variable outside the
environment denotes the domain's default element. -/
def Term.den {D : Type} [Inhabited D] (M : Model D) (env : List D) : Term → D
  | .var i => env.getD i default
  | .const c => M.const c

/-- The truth of a form in a model under an environment: the values of the bound variables,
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

/-- The premises `Γ` entail the conclusion `φ`: `φ` is true in every model where every
premise is true. -/
def Entails (Γ : List Form) (φ : Form) : Prop :=
  ∀ (D : Type) [Inhabited D] (M : Model D), (∀ γ ∈ Γ, γ.den M []) → φ.den M []

/-- A premise entails itself. -/
theorem Entails.of_mem {Γ : List Form} {φ : Form} (isPremise : φ ∈ Γ) : Entails Γ φ :=
  fun _ _ _ holds => holds φ isPremise

/-- Adding premises keeps every entailment. -/
theorem Entails.mono {Γ Δ : List Form} {φ : Form} (isPart : ∀ γ ∈ Γ, γ ∈ Δ)
    (entails : Entails Γ φ) : Entails Δ φ :=
  fun D _ M holds => entails D M fun γ isPremise => holds γ (isPart γ isPremise)

/-- Premises that entail falsehood entail every form. -/
theorem Entails.of_fls {Γ : List Form} {φ : Form} (absurd : Entails Γ .fls) : Entails Γ φ :=
  fun D _ M holds => (absurd D M holds).elim

/-- If the premises entail `φ`, and the premises together with `φ` entail `ψ`, the premises
alone entail `ψ`. So a conclusion can serve as a premise of the next step. -/
theorem Entails.cut {Γ : List Form} {φ ψ : Form} (first : Entails Γ φ)
    (second : Entails (φ :: Γ) ψ) : Entails Γ ψ :=
  fun D _ M holds => second D M fun γ isPremise => by
    cases isPremise with
    | head => exact first D M holds
    | tail _ isRest => exact holds γ isRest

end Baroco.Logic
