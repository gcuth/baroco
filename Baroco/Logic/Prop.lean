import Baroco.Logic.Den

/-!
# Propositional validity

`propValid` decides if some premises entail a conclusion by propositional
reasoning alone (the specification, section 11.5). Each part of a form that
is no connective is a letter: an atom, an equation, a form with a quantifier
at its top, or a form with a modal operator at its top. The step is valid in
this sense if the conclusion is true in each row of the truth table of the
letters in which each premise is true.

`propValid_sound` is the proof that such a step is valid: the premises entail
the conclusion in each model. A model gives each letter a truth value, and
this is one row of the table.

A table with `n` letters has `2 ^ n` rows. `propValid` reads a table of at
most `maxLetters` letters, and says `false` for a step with more: the answer
`false` says only that this test did not show the step to be valid.
-/

namespace Baroco.Logic

/-- The letters of a form for propositional reasoning: its largest parts that are no
connective, in the order of the text. A letter can be in the list more than one time. -/
def Form.letters : Form → List Form
  | .atom p args => [.atom p args]
  | .eq a b => [.eq a b]
  | .fls => []
  | .imp a b => a.letters ++ b.letters
  | .and a b => a.letters ++ b.letters
  | .or a b => a.letters ++ b.letters
  | .not a => a.letters
  | .iff a b => a.letters ++ b.letters
  | .all body => [.all body]
  | .ex body => [.ex body]
  | .box m a => [.box m a]
  | .dia m a => [.dia m a]

/-- The truth value of a form in the row of a truth table that gives the value `row letter`
to each letter. -/
def Form.evalProp (row : Form → Bool) : Form → Bool
  | .atom p args => row (.atom p args)
  | .eq a b => row (.eq a b)
  | .fls => false
  | .imp a b => !a.evalProp row || b.evalProp row
  | .and a b => a.evalProp row && b.evalProp row
  | .or a b => a.evalProp row || b.evalProp row
  | .not a => !a.evalProp row
  | .iff a b => a.evalProp row == b.evalProp row
  | .all body => row (.all body)
  | .ex body => row (.ex body)
  | .box m a => row (.box m a)
  | .dia m a => row (.dia m a)

/-- The value of a form depends only on the values of its letters. -/
theorem Form.evalProp_congr {first second : Form → Bool} :
    ∀ {φ : Form}, (∀ letter ∈ φ.letters, first letter = second letter) →
      φ.evalProp first = φ.evalProp second
  | .atom .., agree | .eq .., agree | .all _, agree | .ex _, agree | .box .., agree
  | .dia .., agree => agree _ (by simp [Form.letters])
  | .fls, _ => rfl
  | .not a, agree => by
    simp only [Form.evalProp]
    rw [Form.evalProp_congr (φ := a) agree]
  | .imp a b, agree | .and a b, agree | .or a b, agree | .iff a b, agree => by
    simp only [Form.evalProp]
    rw [Form.evalProp_congr (φ := a) fun letter isLetter =>
          agree letter (by simp [Form.letters, isLetter]),
        Form.evalProp_congr (φ := b) fun letter isLetter =>
          agree letter (by simp [Form.letters, isLetter])]

/-- The items of a list, each one time: the last copy of an item stays. -/
def distinct {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | item :: rest => if item ∈ distinct rest then distinct rest else item :: distinct rest

/-- The list of the distinct items has each item of the list, and no other item. -/
theorem mem_distinct {α : Type} [DecidableEq α] {item : α} :
    ∀ {items : List α}, item ∈ distinct items ↔ item ∈ items
  | [] => by simp [distinct]
  | first :: rest => by
    have inRest := mem_distinct (item := item) (items := rest)
    by_cases isKnown : first ∈ distinct rest
    · simp only [distinct, isKnown, ite_true, List.mem_cons, inRest]
      constructor
      · exact Or.inr
      · rintro (rfl | isLater)
        · exact mem_distinct.mp isKnown
        · exact isLater
    · simp [distinct, isKnown, inRest]

/-- Each list of some items of a list, in the order of the list: the rows of a truth table,
where a row is the list of the letters that are true in it. -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | item :: rest => subsets rest ++ (subsets rest).map (item :: ·)

/-- The items of a list that have a property are one of the lists of `subsets`. -/
theorem filter_mem_subsets {α : Type} (keep : α → Bool) :
    ∀ items : List α, items.filter keep ∈ subsets items
  | [] => by simp [subsets]
  | item :: rest => by
    have inRest := filter_mem_subsets keep rest
    by_cases isKept : keep item = true
    · simp only [List.filter, isKept, subsets, List.mem_append, List.mem_map]
      exact Or.inr ⟨rest.filter keep, inRest, rfl⟩
    · simp only [List.filter, isKept, subsets, List.mem_append]
      exact Or.inl inRest

/-- The largest number of letters of a truth table that `propValid` reads. -/
def maxLetters : Nat := 16

/-- The letters of some premises and of a conclusion, each one time. -/
def lettersOf (Γ : List Form) (φ : Form) : List Form :=
  distinct (Γ.flatMap (·.letters) ++ φ.letters)

/-- Is the conclusion `φ` true in each row of the truth table in which each premise of `Γ`
is true? Each part of a form that is no connective is a letter. A step with more than
`maxLetters` letters has the answer `false`. -/
def propValid (Γ : List Form) (φ : Form) : Bool :=
  let letters := lettersOf Γ φ
  letters.length ≤ maxLetters &&
  (subsets letters).all fun chosen =>
    let row : Form → Bool := fun letter => decide (letter ∈ chosen)
    !(Γ.all (·.evalProp row)) || φ.evalProp row

open Classical in
/-- The row of the truth table that a model gives: a letter is true if it is true in the
model. -/
private noncomputable def rowOf {D : Type} [Inhabited D] (M : Model D) : Form → Bool :=
  fun letter => decide (letter.den M [])

/-- A form is true in the row of a model if and only if it is true in the model. -/
private theorem evalProp_rowOf {D : Type} [Inhabited D] (M : Model D) :
    ∀ φ : Form, φ.evalProp (rowOf M) = true ↔ φ.den M []
  | .atom .. | .eq .. | .all _ | .ex _ | .box .. | .dia .. => by
    simp [Form.evalProp, rowOf]
  | .fls => by simp [Form.evalProp, Form.den]
  | .not a => by
    have inner := evalProp_rowOf M a
    simp only [Form.evalProp, Form.den, Bool.not_eq_true', ← inner]
    cases a.evalProp (rowOf M) <;> simp
  | .imp a b => by
    have left := evalProp_rowOf M a
    have right := evalProp_rowOf M b
    simp only [Form.evalProp, Form.den, ← left, ← right]
    cases a.evalProp (rowOf M) <;> cases b.evalProp (rowOf M) <;> simp
  | .and a b => by
    have left := evalProp_rowOf M a
    have right := evalProp_rowOf M b
    simp only [Form.evalProp, Form.den, ← left, ← right]
    cases a.evalProp (rowOf M) <;> cases b.evalProp (rowOf M) <;> simp
  | .or a b => by
    have left := evalProp_rowOf M a
    have right := evalProp_rowOf M b
    simp only [Form.evalProp, Form.den, ← left, ← right]
    cases a.evalProp (rowOf M) <;> cases b.evalProp (rowOf M) <;> simp
  | .iff a b => by
    have left := evalProp_rowOf M a
    have right := evalProp_rowOf M b
    simp only [Form.evalProp, Form.den, ← left, ← right]
    cases a.evalProp (rowOf M) <;> cases b.evalProp (rowOf M) <;> simp

/-- A step that is valid by propositional reasoning is valid: its premises entail its
conclusion. -/
theorem propValid_sound {Γ : List Form} {φ : Form} (valid : propValid Γ φ = true) :
    Entails Γ φ := by
  intro D _ M holds
  have rows := (Bool.and_eq_true _ _).mp valid |>.2
  -- The row of the model, as the list of the letters of the step that are true in the model.
  let chosen := (lettersOf Γ φ).filter (rowOf M)
  let row : Form → Bool := fun letter => decide (letter ∈ chosen)
  have agrees : ∀ letter ∈ lettersOf Γ φ, row letter = rowOf M letter := by
    intro letter isLetter
    by_cases isTrue : rowOf M letter = true
    · simp [row, chosen, List.mem_filter, isLetter, isTrue]
    · simp [row, chosen, List.mem_filter, isTrue]
  have sameValue : ∀ ψ : Form, (∀ letter ∈ ψ.letters, letter ∈ lettersOf Γ φ) →
      ψ.evalProp row = ψ.evalProp (rowOf M) := fun ψ isPart =>
    Form.evalProp_congr fun letter isLetter => agrees letter (isPart letter isLetter)
  have inRow := List.all_eq_true.mp rows chosen (filter_mem_subsets (rowOf M) (lettersOf Γ φ))
  have premises : Γ.all (·.evalProp row) = true := by
    refine List.all_eq_true.mpr fun γ isPremise => ?_
    rw [sameValue γ fun letter isLetter => mem_distinct.mpr (List.mem_append.mpr (Or.inl
      (List.mem_flatMap.mpr ⟨γ, isPremise, isLetter⟩)))]
    exact (evalProp_rowOf M γ).mpr (holds γ isPremise)
  have conclusion : φ.evalProp row = true := by
    simpa [row, premises] using inRow
  rw [sameValue φ fun letter isLetter =>
    mem_distinct.mpr (List.mem_append.mpr (Or.inr isLetter))] at conclusion
  exact (evalProp_rowOf M φ).mp conclusion

end Baroco.Logic
