import Baroco.Logic.Den

/-!
# Propositional validity

`propValid` decides whether premises entail a conclusion by propositional
reasoning alone. Every maximal part of a form whose top is not a connective is
a letter: an atom, an equation, a quantified form or a modal form. The step is
propositionally valid if the conclusion is true in every row of the letters'
truth table where every premise is true.

`propValid_sound` proves that such a step is valid in the full sense: the
premises entail the conclusion in every model. A model assigns each letter a
truth value, and that assignment is one row of the table.

A table with `n` letters has `2 ^ n` rows. `propValid` checks tables of at
most `maxLetters` letters and returns `false` for a step with more. So
`false` means only that this test did not show the step valid.
-/

namespace Baroco.Logic

/-- The letters of a form for propositional reasoning: its maximal parts whose top is not a
connective, in text order. A letter can appear more than once. -/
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

/-- The truth value of a form in the truth-table row that assigns `row letter` to each
letter. -/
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

/-- Removes duplicates from a list, keeping the last copy of each item. -/
def distinct {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | item :: rest => if item ∈ distinct rest then distinct rest else item :: distinct rest

/-- `distinct` keeps exactly the items of the list. -/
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

/-- Every sublist of a list, each in the list's order. These are the rows of a truth table:
a row is the list of letters that are true in it. -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | item :: rest => subsets rest ++ (subsets rest).map (item :: ·)

/-- Filtering a list by any predicate yields one of its `subsets`. -/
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

/-- Maximum number of letters in a truth table that `propValid` checks. -/
def maxLetters : Nat := 16

/-- The letters of the premises and the conclusion, without duplicates. -/
def lettersOf (Γ : List Form) (φ : Form) : List Form :=
  distinct (Γ.flatMap (·.letters) ++ φ.letters)

/-- Whether the conclusion `φ` is true in every truth-table row where every premise of `Γ`
is true. A step with more than `maxLetters` letters returns `false`. -/
def propValid (Γ : List Form) (φ : Form) : Bool :=
  let letters := lettersOf Γ φ
  letters.length ≤ maxLetters &&
  (subsets letters).all fun chosen =>
    let row : Form → Bool := fun letter => decide (letter ∈ chosen)
    !(Γ.all (·.evalProp row)) || φ.evalProp row

open Classical in
/-- The truth-table row of a model: a letter is true if it is true in the model. -/
private noncomputable def rowOf {D : Type} [Inhabited D] (M : Model D) : Form → Bool :=
  fun letter => decide (letter.den M [])

/-- A form is true in a model's row if and only if it is true in the model. -/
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

/-- Soundness: if a step is propositionally valid, its premises entail its conclusion. -/
theorem propValid_sound {Γ : List Form} {φ : Form} (valid : propValid Γ φ = true) :
    Entails Γ φ := by
  intro D _ M holds
  have rows := (Bool.and_eq_true _ _).mp valid |>.2
  -- The model's row, as the list of the step's letters that are true in the model.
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
