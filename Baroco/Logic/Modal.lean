import Baroco.Logic.FinModel

/-!
# Modal logic: Kripke models and the translation of a modal step

A modal form says that a thing is necessary or possible (`box`, `dia`). Its
meaning is its truth at a world of a Kripke model (the specification, section
11.9). A Kripke model has a set of worlds, a relation of accessibility for
each modality, and for each letter the worlds at which the letter is true.
`box` says that its body is true at each world that is possible from the
world of the form, and `dia` says that its body is true at one such world at
least.

This build has modal logic for propositional letters: a predicate with no
argument is a letter. A form with a term, an equality or a quantifier is no
modal form of this build (`Form.isModalProp`), and it is false at each world.

A modality has a frame condition: a property of its relation of
accessibility (`Frame`). The signature of a reading declares the condition
of each of its modalities. The conditions are those of the systems `K` (no
condition), `T` (each world is possible from itself), `S4` (`T`, and what is
possible from a possible world is possible), `S5` (`S4`, and the relation
goes in the two directions) and `KD45` (each world has a possible world, with
the conditions of transitivity and of the Euclidean property).

`ModalEntails frames Γ φ` says that the premises `Γ` entail the conclusion
`φ` for the frame conditions `frames`: in each Kripke model whose relations
have the conditions, the conclusion is true at each world at which each
premise is true. The condition of the modality with the number `m` is the
item `m` of the list, and a modality with no item has the condition `K`.

## The translation

The checks of the logic read first-order forms. So a modal step becomes a
first-order step (`modalStep`), by the standard translation:

* A world is a thing. A letter becomes a predicate of one argument: the
  letter is true at a world. The relation of the modality `m` becomes the
  predicate with the number `base + m`, of two arguments. `base` is a number
  that is larger than the number of each letter.
* `Form.world` writes a modal form as a form about the world of a term.
  `box` becomes a statement about each thing that the relation joins to
  this world, and `dia` a statement about one such thing.
* `Form.atHere` is the form about the world of the constant `here`, the
  world of the step. A connective that is in no modal operator stays a
  connective at the top of the form, so the truth table reads it: a modal
  operator with its body is a letter of the table.
* The frame conditions become premises (`Frame.axioms`).

Two theorems say that the translation is correct. A proof of the first-order
step is a proof of the modal step (`modalEntails_of_entails`). A finite
countermodel of the first-order step refutes the modal step
(`countermodel_refutes_modal`): the things of the model are the worlds of a
Kripke model on a finite frame. So the truth table, the search for a finite
model and the tactic set do the work for a modal step too, and a verdict
about a modal step needs no trust in the translation.

`Signature.pose` gives a step as the checks read it: the first-order step of
a modal step of this build (`isModalStep`), and each other step as it is.
-/

namespace Baroco.Logic

/-- A Kripke model with the worlds `W`. -/
structure Kripke (W : Type) where
  /-- Is the second world possible from the first one, for the modality with the number `m`? -/
  acc : Nat → W → W → Prop
  /-- Is the letter with the number `p` true at the world? -/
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

/-- Does a relation of accessibility have the condition of a frame? -/
def Frame.holds {W : Type} (R : W → W → Prop) : Frame → Prop
  | .k => True
  | .t => ∀ x, R x x
  | .s4 => (∀ x, R x x) ∧ ∀ x y z, R x y ∧ R y z → R x z
  | .s5 => (∀ x, R x x) ∧ (∀ x y, R x y → R y x) ∧ ∀ x y z, R x y ∧ R y z → R x z
  | .kd45 => (∀ x, ∃ y, R x y) ∧ (∀ x y z, R x y ∧ R y z → R x z) ∧
      ∀ x y z, R x y ∧ R x z → R y z

/-- The premises `Γ` entail the conclusion `φ` for the frame conditions `frames`: in each
Kripke model whose relations have the conditions, the conclusion is true at each world at
which each premise is true. The modality with the number `m` has the condition with this
number in the list, or no condition. -/
def ModalEntails (frames : List Frame) (Γ : List Form) (φ : Form) : Prop :=
  ∀ (W : Type) (K : Kripke W), (∀ m, (frames.getD m .k).holds (K.acc m)) →
    ∀ w : W, (∀ γ ∈ Γ, γ.holds K w) → φ.holds K w

/-- Is the form a modal form of this build: letters, connectives and modal operators, with
no term, no equality and no quantifier? -/
def Form.isModalProp : Form → Bool
  | .atom _ args => args.isEmpty
  | .fls => true
  | .eq .. | .all _ | .ex _ => false
  | .not a | .box _ a | .dia _ a => a.isModalProp
  | .imp a b | .and a b | .or a b | .iff a b => a.isModalProp && b.isModalProp

/-- A term under one quantifier more: a variable has the next number, and a constant stays. -/
def Term.lift : Term → Term
  | .var i => .var (i + 1)
  | .const c => .const c

/-- The standard translation of a modal form: a first-order form about the world of the
term `world`. A letter is a predicate of this world, and the relation of the modality `m` is
the predicate with the number `base + m`. `box` is a statement about each world that the
relation joins to this world, and `dia` about one such world: the body is then about the
world of the new variable. A form that is no modal form of this build becomes the form that
is never true. -/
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

/-- The translation of a modal form as a closed form: the form about the world of the
constant `here`. Each connective of the modal form that is in no modal operator is a
connective of this form, so the truth table reads it. -/
def Form.atHere (base here : Nat) (a : Form) : Form := a.world base (.const here)

namespace Frame

/-- Each thing has the relation `rel` to itself. -/
def reflexive (rel : Nat) : Form := .all (.atom rel [.var 0, .var 0])

/-- The relation `rel` goes from a first thing to a third one, if it goes from the first to
a second and from the second to the third. -/
def transitive (rel : Nat) : Form :=
  .all (.all (.all (.imp (.and (.atom rel [.var 2, .var 1]) (.atom rel [.var 1, .var 0]))
    (.atom rel [.var 2, .var 0]))))

/-- The relation `rel` goes in the two directions. -/
def symmetric (rel : Nat) : Form :=
  .all (.all (.imp (.atom rel [.var 1, .var 0]) (.atom rel [.var 0, .var 1])))

/-- Each thing has the relation `rel` to some thing. -/
def serial (rel : Nat) : Form := .all (.ex (.atom rel [.var 1, .var 0]))

/-- Two things to which one thing has the relation `rel` have the relation to each other. -/
def euclidean (rel : Nat) : Form :=
  .all (.all (.all (.imp (.and (.atom rel [.var 2, .var 1]) (.atom rel [.var 2, .var 0]))
    (.atom rel [.var 1, .var 0]))))

/-- The condition of a frame as first-order forms about the relation with the number
`rel`. -/
def axioms (rel : Nat) : Frame → List Form
  | .k => []
  | .t => [reflexive rel]
  | .s4 => [reflexive rel, transitive rel]
  | .s5 => [reflexive rel, symmetric rel, transitive rel]
  | .kd45 => [serial rel, transitive rel, euclidean rel]

end Frame

/-- The conditions of some frames as first-order forms: the first frame is that of the
modality with the number `m`, the second one that of the modality `m + 1`, and so on. -/
def frameAxioms (base : Nat) : Nat → List Frame → List Form
  | _, [] => []
  | m, frame :: rest => frame.axioms (base + m) ++ frameAxioms base (m + 1) rest

/-- The first-order step of a modal step: its premises and its conclusion. The premises are
the frame conditions, and then the premises of the modal step, each about the world of the
constant `here`. -/
def modalStep (base here : Nat) (frames : List Frame) (Γ : List Form) (φ : Form) :
    List Form × Form :=
  (frameAxioms base 0 frames ++ Γ.map (·.atHere base here), φ.atHere base here)

/-- Is a step a modal step of this build: has one of its forms a modal operator, and is each
of its forms a modal form of this build? -/
def isModalStep (Γ : List Form) (φ : Form) : Bool :=
  (φ :: Γ).any (·.isModal) && (φ :: Γ).all (·.isModalProp)

/-- The frame conditions that a step with some forms of a signature assumes: the condition
of each modality of the signature that the forms have, in the order of the numbers of the
modalities. A modality that the forms do not have has no condition. -/
def Signature.framesFor (sig : Signature) (forms : List Form) : List Frame :=
  let used := forms.flatMap (·.modalities)
  sig.modals.zipIdx.map fun (modality, index) =>
    if used.contains index then modality.frame else .k

/-- The step as the checks read it, for the forms of a signature. A modal step of this
build is its first-order step: the relation of the modality `m` is the predicate with the
number `m` after the predicates of the signature, the world of the step is the constant
after the constants of the signature, and the frame conditions are those of the modalities
of the step (`Signature.framesFor`). Each other step is as it is. -/
def Signature.pose (sig : Signature) (Γ : List Form) (φ : Form) : List Form × Form :=
  if isModalStep Γ φ then
    modalStep sig.preds.length sig.consts.length (sig.framesFor (φ :: Γ)) Γ φ
  else (Γ, φ)

/-- The Kripke model that a first-order model describes: its things are the worlds, the
predicate `base + m` is the relation of the modality `m`, and the predicate `p` of one thing
says where the letter `p` is true. -/
def Model.kripke {D : Type} (base : Nat) (M : Model D) : Kripke D :=
  { acc := fun m x y => M.pred (base + m) [x, y], val := fun p x => M.pred p [x] }

/-- The thing of a term under one quantifier more is its thing. -/
theorem Term.lift_den {D : Type} [Inhabited D] (M : Model D) (thing : D) (env : List D) :
    ∀ world : Term, world.lift.den M (thing :: env) = world.den M env
  | .var _ => by simp [Term.lift, Term.den]
  | .const _ => by simp [Term.lift, Term.den]

/-- The translation of a form about the world of a term is true in a first-order model if
and only if the form is true at the thing of the term, in the Kripke model that the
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
relation has the condition. -/
theorem axioms_iff {D : Type} [Inhabited D] (M : Model D) (rel : Nat) (frame : Frame) :
    (∀ γ ∈ frame.axioms rel, γ.den M []) ↔ frame.holds fun x y => M.pred rel [x, y] := by
  cases frame <;>
    simp [Frame.axioms, Frame.holds, Frame.reflexive, Frame.transitive, Frame.symmetric,
      Frame.serial, Frame.euclidean, Form.den, Term.den]

/-- The forms of some frame conditions are true in a first-order model if and only if each
relation of the Kripke model has its condition. -/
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

/-- A proof of the first-order step is a proof of the modal step: if the translated
premises entail the translated conclusion, the premises entail the conclusion for the frame
conditions. A Kripke model with a world is a first-order model, with the world as the thing
of each constant. -/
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

/-- A finite countermodel of the first-order step refutes the modal step: the things of the
model are the worlds of a Kripke model on a finite frame, its relations have the frame
conditions, and at the world of the constant `here` each premise is true and the conclusion
is false. -/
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
