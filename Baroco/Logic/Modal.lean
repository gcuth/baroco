import Baroco.Logic.FinModel

/-!
# Modal logic: Kripke models and the standard translation

A modal form says that something is necessary (`box`) or possible (`dia`).
Its meaning is its truth at a world of a Kripke model. A Kripke model has a
set of worlds, an accessibility relation for each modality, and, for each
letter, the worlds where the letter is true. `box` says that its body is true
at every world accessible from the current one; `dia` says that its body is
true at some such world.

Modal logic covers propositional letters only: a letter is a predicate with
no arguments. A form with terms, equality or quantifiers is not a modal form
in this sense (`Form.isModalProp`). `Form.holds` still reads every form: an
atom is read as its letter whatever its arguments, and equality and the
quantifiers are false at every world. Neither case affects a verdict: a step
is translated only if every form is a propositional modal form
(`isModalStep`).

Each modality has a frame condition on its accessibility relation (`Frame`),
declared in the reading's signature. The conditions are those of the systems
`K` (none), `T` (reflexive), `S4` (reflexive and transitive), `S5`
(reflexive, symmetric and transitive) and `KD45` (serial, transitive and
euclidean).

`ModalEntails frames Γ φ` states that the premises `Γ` entail the conclusion
`φ` under the frame conditions `frames`: in every Kripke model whose relations
meet the conditions, the conclusion is true at every world where every
premise is true. Modality `m` takes the condition at index `m` of the list,
or `K` if the list is too short.

## The translation

The checks of the logic work on first-order forms, so a modal step becomes a
first-order step (`modalStep`) by the standard translation:

* A world is an element of the domain. A letter becomes a one-place
  predicate: the letter is true at a world. The relation of modality `m`
  becomes the two-place predicate `base + m`, where `base` is larger than the
  index of every letter.
* `Form.world` translates a modal form into a form about the world a term
  denotes. `box` becomes a statement about every element the relation links
  to that world, and `dia` a statement about at least one such element.
* `Form.atHere` translates a form at the world of the constant `here`, the
  world of the step. A connective outside every modal operator stays a
  connective at the top of the result, so the truth table still sees it; a
  modal operator with its body becomes a letter of the table.
* The frame conditions become premises (`Frame.axioms`).

Two theorems prove the translation correct. A proof of the first-order step
proves the modal step (`modalEntails_of_entails`). A finite countermodel of
the first-order step refutes the modal step (`countermodel_refutes_modal`):
its elements are the worlds of a Kripke model on a finite frame. So the truth
table, the model search and the tactic set handle modal steps too, and a
verdict about a modal step needs no trust in the translation.

`Signature.pose` returns a step in the shape the checks read: the
first-order translation for a modal step (`isModalStep`), and any other step
unchanged.
-/

namespace Baroco.Logic

/-- A Kripke model with worlds `W`. -/
structure Kripke (W : Type) where
  /-- Whether the second world is accessible from the first, for modality `m`. -/
  acc : Nat → W → W → Prop
  /-- Whether letter `p` is true at the world. -/
  val : Nat → W → Prop

/-- The truth of a form at a world of a Kripke model. -/
def Form.holds {W : Type} (K : Kripke W) : W → Form → Prop
  | w, .atom p _ => K.val p w
  | _, .eq .. => False
  | _, .fls => False
  | w, .imp a b => a.holds K w → b.holds K w
  | w, .and a b => a.holds K w ∧ b.holds K w
  | w, .or a b => a.holds K w ∨ b.holds K w
  | w, .not a => ¬ a.holds K w
  | w, .iff a b => (a.holds K w ↔ b.holds K w)
  | _, .all _ => False
  | _, .ex _ => False
  | w, .box m a => ∀ v, K.acc m w v → a.holds K v
  | w, .dia m a => ∃ v, K.acc m w v ∧ a.holds K v

/-- Whether an accessibility relation meets a frame condition. -/
def Frame.holds {W : Type} (R : W → W → Prop) : Frame → Prop
  | .k => True
  | .t => ∀ x, R x x
  | .s4 => (∀ x, R x x) ∧ ∀ x y z, R x y ∧ R y z → R x z
  | .s5 => (∀ x, R x x) ∧ (∀ x y, R x y → R y x) ∧ ∀ x y z, R x y ∧ R y z → R x z
  | .kd45 => (∀ x, ∃ y, R x y) ∧ (∀ x y z, R x y ∧ R y z → R x z) ∧
      ∀ x y z, R x y ∧ R x z → R y z

/-- The premises `Γ` entail the conclusion `φ` under the frame conditions `frames`: in every
Kripke model whose relations meet the conditions, `φ` is true at every world where every
premise is true. Modality `m` takes the condition at index `m` of the list, or none. -/
def ModalEntails (frames : List Frame) (Γ : List Form) (φ : Form) : Prop :=
  ∀ (W : Type) (K : Kripke W), (∀ m, (frames.getD m .k).holds (K.acc m)) →
    ∀ w : W, (∀ γ ∈ Γ, γ.holds K w) → φ.holds K w

/-- Whether the form is a propositional modal form: letters, connectives and modal operators,
without terms, equality or quantifiers. -/
def Form.isModalProp : Form → Bool
  | .atom _ args => args.isEmpty
  | .fls => true
  | .eq .. | .all _ | .ex _ => false
  | .not a | .box _ a | .dia _ a => a.isModalProp
  | .imp a b | .and a b | .or a b | .iff a b => a.isModalProp && b.isModalProp

/-- Shifts a term under one more quantifier: a variable's index goes up by one, and a
constant stays the same. -/
def Term.lift : Term → Term
  | .var i => .var (i + 1)
  | .const c => .const c

/-- The standard translation of a modal form into a first-order form about the world that the
term `world` denotes. A letter becomes a predicate of that world, and the relation of
modality `m` becomes predicate `base + m`. `box` becomes a statement about every world the
relation links to this world, and `dia` about at least one such world; the body is then
about the world of the new variable. An atom loses its arguments, and equality and the
quantifiers become falsehood; `isModalStep` keeps forms with them out of the translation. -/
def Form.world (base : Nat) : Form → Term → Form
  | .atom p _, world => .atom p [world]
  | .eq .., _ => .fls
  | .fls, _ => .fls
  | .imp a b, world => .imp (a.world base world) (b.world base world)
  | .and a b, world => .and (a.world base world) (b.world base world)
  | .or a b, world => .or (a.world base world) (b.world base world)
  | .not a, world => .not (a.world base world)
  | .iff a b, world => .iff (a.world base world) (b.world base world)
  | .all _, _ => .fls
  | .ex _, _ => .fls
  | .box m a, world =>
    .all (.imp (.atom (base + m) [world.lift, .var 0]) (a.world base (.var 0)))
  | .dia m a, world =>
    .ex (.and (.atom (base + m) [world.lift, .var 0]) (a.world base (.var 0)))

/-- The translation of a modal form as a closed form, at the world of the constant `here`.
Every connective outside a modal operator stays a connective of the result, so the truth
table sees it. -/
def Form.atHere (base here : Nat) (a : Form) : Form := a.world base (.const here)

namespace Frame

/-- `rel` relates every element to itself. -/
def reflexive (rel : Nat) : Form := .all (.atom rel [.var 0, .var 0])

/-- If `rel` relates a first element to a second, and the second to a third, it relates the
first to the third. -/
def transitive (rel : Nat) : Form :=
  .all (.all (.all (.imp (.and (.atom rel [.var 2, .var 1]) (.atom rel [.var 1, .var 0]))
    (.atom rel [.var 2, .var 0]))))

/-- Whenever `rel` holds in one direction, it holds in the other. -/
def symmetric (rel : Nat) : Form :=
  .all (.all (.imp (.atom rel [.var 1, .var 0]) (.atom rel [.var 0, .var 1])))

/-- `rel` relates every element to some element. -/
def serial (rel : Nat) : Form := .all (.ex (.atom rel [.var 1, .var 0]))

/-- Any two elements that `rel` reaches from the same element are related by `rel`. -/
def euclidean (rel : Nat) : Form :=
  .all (.all (.all (.imp (.and (.atom rel [.var 2, .var 1]) (.atom rel [.var 2, .var 0]))
    (.atom rel [.var 1, .var 0]))))

/-- A frame condition as first-order forms about relation `rel`. -/
def axioms (rel : Nat) : Frame → List Form
  | .k => []
  | .t => [reflexive rel]
  | .s4 => [reflexive rel, transitive rel]
  | .s5 => [reflexive rel, symmetric rel, transitive rel]
  | .kd45 => [serial rel, transitive rel, euclidean rel]

end Frame

/-- The frame conditions of a list of frames as first-order forms: the first frame belongs to
modality `m`, the next to modality `m + 1`, and so on. -/
def frameAxioms (base : Nat) : Nat → List Frame → List Form
  | _, [] => []
  | m, frame :: rest => frame.axioms (base + m) ++ frameAxioms base (m + 1) rest

/-- The first-order step that translates a modal step: its premises and its conclusion. The
premises are the frame conditions followed by the modal premises, and both the premises and
the conclusion are translated at the world of the constant `here`. -/
def modalStep (base here : Nat) (frames : List Frame) (Γ : List Form) (φ : Form) :
    List Form × Form :=
  (frameAxioms base 0 frames ++ Γ.map (·.atHere base here), φ.atHere base here)

/-- Whether a step is a modal step: at least one of its forms has a modal operator, and every
form is a propositional modal form. -/
def isModalStep (Γ : List Form) (φ : Form) : Bool :=
  (φ :: Γ).any (·.isModal) && (φ :: Γ).all (·.isModalProp)

/-- The frame conditions that a step over the given forms assumes: for each modality of the
signature, in index order, its declared condition if the forms use it, and `K` otherwise. -/
def Signature.framesFor (sig : Signature) (forms : List Form) : List Frame :=
  let used := forms.flatMap (·.modalities)
  sig.modals.zipIdx.map fun (modality, index) =>
    if used.contains index then modality.frame else .k

/-- The step in the shape the checks read, for forms over a signature. A modal step becomes
its first-order translation: the relation of modality `m` is predicate `m` after the
signature's predicates, the world of the step is the constant just after the signature's
constants, and the frame conditions are those of the modalities the step uses
(`Signature.framesFor`). Every other step is returned unchanged. -/
def Signature.pose (sig : Signature) (Γ : List Form) (φ : Form) : List Form × Form :=
  if isModalStep Γ φ then
    modalStep sig.preds.length sig.consts.length (sig.framesFor (φ :: Γ)) Γ φ
  else (Γ, φ)

/-- The Kripke model that a first-order model describes: its elements are the worlds,
predicate `base + m` is the relation of modality `m`, and one-place predicate `p` holds where
letter `p` is true. -/
def Model.kripke {D : Type} (base : Nat) (M : Model D) : Kripke D :=
  { acc := fun m x y => M.pred (base + m) [x, y], val := fun p x => M.pred p [x] }

/-- Lifting a term under one more quantifier does not change what it denotes. -/
theorem Term.lift_den {D : Type} [Inhabited D] (M : Model D) (thing : D) (env : List D) :
    ∀ world : Term, world.lift.den M (thing :: env) = world.den M env
  | .var _ => by simp [Term.lift, Term.den]
  | .const _ => by simp [Term.lift, Term.den]

/-- The translation of a form about the world of a term is true in a first-order model if
and only if the form is true at the world the term denotes, in the Kripke model that the
first-order model describes. -/
theorem world_iff {D : Type} [Inhabited D] (base : Nat) (M : Model D) :
    ∀ (a : Form) (world : Term) (env : List D),
      (a.world base world).den M env ↔ a.holds (M.kripke base) (world.den M env)
  | .atom _ _, _, _ => by simp [Form.world, Form.den, Form.holds, Model.kripke]
  | .eq .., _, _ => by simp [Form.world, Form.den, Form.holds]
  | .fls, _, _ => by simp [Form.world, Form.den, Form.holds]
  | .all _, _, _ => by simp [Form.world, Form.den, Form.holds]
  | .ex _, _, _ => by simp [Form.world, Form.den, Form.holds]
  | .not a, world, env => by
    simp only [Form.world, Form.den, Form.holds, world_iff base M a world env]
  | .imp a b, world, env => by
    simp only [Form.world, Form.den, Form.holds, world_iff base M a world env,
      world_iff base M b world env]
  | .and a b, world, env => by
    simp only [Form.world, Form.den, Form.holds, world_iff base M a world env,
      world_iff base M b world env]
  | .or a b, world, env => by
    simp only [Form.world, Form.den, Form.holds, world_iff base M a world env,
      world_iff base M b world env]
  | .iff a b, world, env => by
    simp only [Form.world, Form.den, Form.holds, world_iff base M a world env,
      world_iff base M b world env]
  | .box m a, world, env => by
    simp only [Form.world, Form.den, Form.holds, List.map_cons, List.map_nil, Term.lift_den]
    refine forall_congr' fun thing => imp_congr ?_ ?_
    · simp [Term.den, Model.kripke]
    · simpa [Term.den] using world_iff base M a (.var 0) (thing :: env)
  | .dia m a, world, env => by
    simp only [Form.world, Form.den, Form.holds, List.map_cons, List.map_nil, Term.lift_den]
    refine exists_congr fun thing => and_congr ?_ ?_
    · simp [Term.den, Model.kripke]
    · simpa [Term.den] using world_iff base M a (.var 0) (thing :: env)

/-- The closed translation of a form is true in a first-order model if and only if the form
is true at the world of the constant `here`. -/
theorem atHere_iff {D : Type} [Inhabited D] (base here : Nat) (M : Model D) (a : Form) :
    (a.atHere base here).den M [] ↔ a.holds (M.kripke base) (M.const here) := by
  simpa [Form.atHere, Term.den] using world_iff base M a (.const here) []

/-- The forms of a frame condition are true in a first-order model if and only if the
relation meets the condition. -/
theorem axioms_iff {D : Type} [Inhabited D] (M : Model D) (rel : Nat) (frame : Frame) :
    (∀ γ ∈ frame.axioms rel, γ.den M []) ↔ frame.holds fun x y => M.pred rel [x, y] := by
  cases frame <;>
    simp [Frame.axioms, Frame.holds, Frame.reflexive, Frame.transitive, Frame.symmetric,
      Frame.serial, Frame.euclidean, Form.den, Term.den]

/-- The forms of a list of frame conditions are true in a first-order model if and only if
every relation of the described Kripke model meets its condition. -/
theorem frameAxioms_iff {D : Type} [Inhabited D] (base : Nat) (M : Model D) :
    ∀ (frames : List Frame) (m : Nat),
      (∀ γ ∈ frameAxioms base m frames, γ.den M []) ↔
        ∀ i, (frames.getD i .k).holds ((M.kripke base).acc (m + i))
  | [], m => by simp [frameAxioms, Frame.holds]
  | frame :: rest, m => by
    have here := axioms_iff M (base + m) frame
    have later := frameAxioms_iff base M rest (m + 1)
    simp only [frameAxioms, List.mem_append]
    constructor
    · intro all i
      cases i with
      | zero => exact here.mp fun γ isAxiom => all γ (.inl isAxiom)
      | succ i =>
        have := later.mp (fun γ isAxiom => all γ (.inr isAxiom)) i
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
    · intro all γ isAxiom
      cases isAxiom with
      | inl isHere => exact here.mpr (all 0) γ isHere
      | inr isLater =>
        refine later.mpr (fun i => ?_) γ isLater
        have := all (i + 1)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- A proof of the first-order step proves the modal step: if the translated premises entail
the translated conclusion, the premises entail the conclusion under the frame conditions.
The proof reads a Kripke model with a chosen world as a first-order model in which every
constant denotes that world. -/
theorem modalEntails_of_entails {base here : Nat} {frames : List Frame} {Γ : List Form}
    {φ : Form}
    (entails : Entails (modalStep base here frames Γ φ).1 (modalStep base here frames Γ φ).2) :
    ModalEntails frames Γ φ := by
  intro W K framed w premises
  let M : Model W :=
    { pred := fun q args => match args with
        | [x] => K.val q x
        | [x, y] => K.acc (q - base) x y
        | _ => False
      const := fun _ => w }
  have same : M.kripke base = K := by
    show Kripke.mk _ _ = K
    cases K
    simp [M, Nat.add_sub_cancel_left]
  haveI : Inhabited W := ⟨w⟩
  have concluded := entails W M (by
    intro γ isPremise
    simp only [modalStep, List.mem_append, List.mem_map] at isPremise
    cases isPremise with
    | inl isAxiom =>
      exact (frameAxioms_iff base M frames 0).mpr (by simpa [same] using framed) γ isAxiom
    | inr isGiven =>
      obtain ⟨given, isMember, rfl⟩ := isGiven
      exact (atHere_iff base here M given).mpr (by simpa [same, M] using premises given isMember))
  simpa [same, M] using (atHere_iff base here M φ).mp concluded

/-- A finite countermodel of the first-order step refutes the modal step: its elements are
the worlds of a Kripke model on a finite frame whose relations meet the frame conditions, and
at the world of the constant `here` every premise is true and the conclusion is false. -/
theorem countermodel_refutes_modal {base here : Nat} {frames : List Frame} {Γ : List Form}
    {φ : Form} (M : FinModel)
    (refutes : ((modalStep base here frames Γ φ).1.all (·.evalFin M []) &&
      !(modalStep base here frames Γ φ).2.evalFin M []) = true) :
    ¬ ModalEntails frames Γ φ := by
  intro entails
  have ⟨premises, conclusion⟩ := (Bool.and_eq_true _ _).mp refutes
  have truth (γ : Form) (isPremise : γ ∈ (modalStep base here frames Γ φ).1) :
      γ.den M.toModel [] :=
    (evalFin_iff M [] γ).mp (List.all_eq_true.mp premises γ isPremise)
  have framed := (frameAxioms_iff base M.toModel frames 0).mp fun γ isAxiom =>
    truth γ (by simp [modalStep, isAxiom])
  have holds := entails _ (M.toModel.kripke base) (by simpa using framed) (M.toModel.const here)
    fun γ isGiven => (atHere_iff base here M.toModel γ).mp <| truth _ <| by
      simp only [modalStep, List.mem_append, List.mem_map]
      exact .inr ⟨γ, isGiven, rfl⟩
  have := (evalFin_iff M [] _).mpr ((atHere_iff base here M.toModel φ).mpr holds)
  simp [modalStep, this] at conclusion

end Baroco.Logic
