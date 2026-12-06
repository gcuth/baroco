import Baroco.Logic.Modal
import Baroco.Logic.Proof
import Baroco.Logic.Prop
import Baroco.Logic.Search

/-!
# Step verdicts

A step has premises `Γ` and a conclusion `φ`. `resultOf` computes what the
checks know about the step: whether its premises are consistent, and its
verdict. It works in this order:

* Consistency. The search looks for a finite model of the premises; a model
  shows that they are consistent. Without one, the truth table and then a run
  of the tactic set try to show that the premises entail falsehood. If they
  do, the premises are inconsistent and the step is trivially valid
  (`Verdict.trivial`).
* Truth table. If `propValid` holds, the step is valid.
* Countermodel. If the search finds a finite model where every premise is
  true and the conclusion is false, the step is invalid. A countermodel is
  also a model of the premises, so they are consistent.
* Proof. If Lean accepted the step's proof file (`proofFile`) using only
  permitted axioms, the step is valid.
* Otherwise the step has no verdict (`Unknown`).

The procedure starts no process. The server runs Lean on proof files, and the
procedure reads the records of those runs (`Runs`). If a run it needs is
missing, the result is unknown and `Result.awaits` names the file. For each
step the procedure asks for one file at a time: first the proof that the
premises are inconsistent, if the search found no model of them, then the
proof of the step. So the server does not run the proof of a step that is
trivially valid.

For a valid step, `needOf` decides whether the conclusion needs a given
premise: the truth table, the countermodel search and a Lean run check
whether the other premises entail the conclusion.

Verdicts that need no Lean run are proved sound here: a step with a
countermodel is invalid (`resultOf_invalid`), a step the truth table
validates is valid (`resultOf_table`), premises with a model are consistent
(`resultOf_consistent`), and premises the truth table shows inconsistent make
the step valid (`resultOf_inconsistent`). The same holds for the need for a
premise (`needOf_idle`, `needOf_needed`). A verdict from a run rests on that
run: Lean checked the proof.

The procedure itself works on forms without modal operators. A modal step
over letters reaches it as its first-order translation (`Signature.pose`):
`Signature.resultOf`, `Signature.consistencyOf`, `Signature.needOf` and
`Signature.awaits` pose a step over the signature's forms and then call the
procedure, so proof files and their runs belong to the posed step. There is
no check for a modal form with terms, equality or quantifiers; a step with
such a form gets no verdict (`Unknown.modal`).
-/

namespace Baroco.Logic

/-- The proof-file runs the server holds: for given premises and conclusion, the run of their
proof file (`proofFile`), if there is one. -/
abbrev Runs := List Form → Form → Option Run

/-- How the checks know that premises entail a form. -/
inductive Proof where
  /-- By propositional reasoning: no truth-table row makes the premises true and the
  conclusion false (`propValid`). -/
  | table
  /-- By a Lean run that accepted the tactic-set proof, using only permitted axioms. -/
  | script
  deriving DecidableEq, Repr

/-- Why the checks cannot answer a question about a step. -/
inductive Unknown where
  /-- A form of the step has a modal operator, but the step is not a modal step
  (`isModalStep`) because some form has terms, equality or quantifiers. -/
  | modal
  /-- The server has no run of the proof file yet. `exhausted` records whether the search
  covered every domain without finding a model; otherwise it ran out of budget. -/
  | pending (exhausted : Bool)
  /-- The run of the proof file found no proof. `stopped` records whether the run hit its
  time limit. -/
  | unproved (exhausted stopped : Bool)
  deriving DecidableEq, Repr

/-- What the checks know about whether a step's premises are consistent. -/
inductive Consistency where
  /-- Every premise is true in the model. -/
  | consistent (model : FinModel)
  /-- The premises entail falsehood. -/
  | inconsistent (how : Proof)
  /-- The checks do not know. -/
  | unknown (why : Unknown)
  deriving DecidableEq, Repr

/-- The verdict of a step. -/
inductive Verdict where
  /-- The premises entail the conclusion. -/
  | valid (how : Proof)
  /-- The premises are inconsistent, so they entail every form: the step is trivially
  valid. -/
  | trivial
  /-- The premises do not entail the conclusion: every premise is true in the model, and the
  conclusion is false. -/
  | invalid (model : FinModel)
  /-- The checks have no verdict. -/
  | unknown (why : Unknown)
  deriving DecidableEq, Repr

/-- Whether the verdict says the step is valid: its premises entail its conclusion. -/
def Verdict.isValid : Verdict → Bool
  | .valid _ | .trivial => true
  | .invalid _ | .unknown _ => false

/-- What the checks know about a step: whether its premises are consistent, and its
verdict. -/
structure Result where
  /-- Consistency of the premises. -/
  consistency : Consistency
  /-- The verdict. -/
  verdict : Verdict
  deriving DecidableEq, Repr

/-- Looks up the run of the proof file for the premises and a form. `exhausted` records
whether a search covered every domain without finding a model; an `Unknown` answer carries
it. -/
def scriptOf (runs : Runs) (exhausted : Bool) (Γ : List Form) (φ : Form) : Except Unknown Proof :=
  match runs Γ φ with
  | some run => if run.proves then .ok .script else .error (.unproved exhausted run.stopped)
  | none => .error (.pending exhausted)

/-- Tries to prove that the premises entail a form: first by the truth table, then by the run
of the proof file. -/
def proofOf (runs : Runs) (exhausted : Bool) (Γ : List Form) (φ : Form) : Except Unknown Proof :=
  if propValid Γ φ then .ok .table else scriptOf runs exhausted Γ φ

/-- Decides the consistency of premises without modal operators. -/
def consistencyOf (runs : Runs) (limits : Search.Limits) (Γ : List Form) : Consistency :=
  match Search.satisfy Γ limits with
  | .found model => .consistent model
  | found =>
    match proofOf runs (found == .absent) Γ .fls with
    | .ok how => .inconsistent how
    | .error why => .unknown why

/-- What the checks know about the step with premises `Γ` and conclusion `φ`, given the
proof-file runs the server holds. -/
def resultOf (runs : Runs) (Γ : List Form) (φ : Form) (limits : Search.Limits := {}) : Result :=
  if Γ.any (·.isModal) || φ.isModal then
    { consistency := .unknown .modal, verdict := .unknown .modal }
  else
    match consistencyOf runs limits Γ with
    | .inconsistent how => { consistency := .inconsistent how, verdict := .trivial }
    | consistency =>
      if propValid Γ φ then { consistency, verdict := .valid .table }
      else
        match Search.countermodel Γ φ limits with
        | .found model =>
          { consistency := match consistency with
              | .consistent known => .consistent known
              | _ => .consistent model
            verdict := .invalid model }
        | found =>
          let exhausted := found == .absent
          { consistency
            verdict := match consistency with
              | .unknown (.pending _) => .unknown (.pending exhausted)
              | _ =>
                match scriptOf runs exhausted Γ φ with
                | .ok how => .valid how
                | .error why => .unknown why }

/-- The proof file that a step's result waits for, as the file's premises and conclusion:
the file that would show the premises inconsistent, or the step's own file. It is `none`
unless the result is pending on a run. -/
def Result.awaits (Γ : List Form) (φ : Form) (result : Result) : Option (List Form × Form) :=
  match result.consistency, result.verdict with
  | .unknown (.pending _), _ => some (Γ, .fls)
  | _, .unknown (.pending _) => some (Γ, φ)
  | _, _ => none

/-- What the checks know about whether a valid step needs one of its premises: whether the
other premises entail its conclusion. -/
inductive Need where
  /-- The conclusion needs the premise: every other premise is true in the model, and the
  conclusion is false. -/
  | needed (model : FinModel)
  /-- The conclusion does not need the premise: the other premises entail it. -/
  | idle (how : Proof)
  /-- The checks do not know. -/
  | unknown (why : Unknown)
  deriving DecidableEq, Repr

/-- Decides whether a valid step needs one premise; `rest` holds the other premises and `φ`
is the conclusion. The truth table comes first. Then the search looks for a countermodel: if
it finds one, the conclusion needs the premise and no Lean run is necessary. Otherwise the
run of the proof file decides whether the other premises entail the conclusion. -/
def needOf (runs : Runs) (rest : List Form) (φ : Form) (limits : Search.Limits := {}) : Need :=
  if propValid rest φ then .idle .table
  else
    match Search.countermodel rest φ limits with
    | .found model => .needed model
    | found =>
      match scriptOf runs (found == .absent) rest φ with
      | .ok how => .idle how
      | .error why => .unknown why

/-- The proof file that the answer about a premise waits for, as the file's premises and
conclusion. -/
def Need.awaits (rest : List Form) (φ : Form) : Need → Option (List Form × Form)
  | .unknown (.pending _) => some (rest, φ)
  | _ => none

/-! ## Steps over a signature

A step over a signature's forms reaches the procedure in the shape that `Signature.pose`
gives it. -/

namespace Signature

/-- What the checks know about the step with premises `Γ` and conclusion `φ`, which are forms
over the signature. -/
def resultOf (sig : Signature) (runs : Runs) (Γ : List Form) (φ : Form)
    (limits : Search.Limits := {}) : Result :=
  let (premises, conclusion) := sig.pose Γ φ
  Logic.resultOf runs premises conclusion limits

/-- What the checks know about the consistency of forms over the signature. Modal forms with
terms, equality or quantifiers get no answer. -/
def consistencyOf (sig : Signature) (runs : Runs) (limits : Search.Limits) (Γ : List Form) :
    Consistency :=
  let premises := (sig.pose Γ .fls).1
  if premises.any (·.isModal) then .unknown .modal
  else Logic.consistencyOf runs limits premises

/-- What the checks know about whether a valid step over the signature needs one premise:
whether the other premises `rest` entail the conclusion `φ`. -/
def needOf (sig : Signature) (runs : Runs) (rest : List Form) (φ : Form)
    (limits : Search.Limits := {}) : Need :=
  let (premises, conclusion) := sig.pose rest φ
  Logic.needOf runs premises conclusion limits

/-- The proof file that the result of a step over the signature waits for
(`Result.awaits`). -/
def awaits (sig : Signature) (Γ : List Form) (φ : Form) (result : Result) :
    Option (List Form × Form) :=
  let (premises, conclusion) := sig.pose Γ φ
  result.awaits premises conclusion

/-- The proof file that the answer about a premise of a step over the signature waits for
(`Need.awaits`). -/
def needAwaits (sig : Signature) (rest : List Form) (φ : Form) (need : Need) :
    Option (List Form × Form) :=
  let (premises, conclusion) := sig.pose rest φ
  need.awaits premises conclusion

end Signature

/-! ## Soundness of the verdicts that need no Lean run -/

/-- `scriptOf` never answers `table`. -/
theorem scriptOf_ne_table {runs : Runs} {exhausted : Bool} {Γ : List Form} {φ : Form} :
    scriptOf runs exhausted Γ φ ≠ .ok .table := by
  unfold scriptOf
  split
  · split <;> simp
  · simp

/-- If `proofOf` answers `table`, the truth table validates the step. -/
theorem proofOf_table {runs : Runs} {exhausted : Bool} {Γ : List Form} {φ : Form}
    (shown : proofOf runs exhausted Γ φ = .ok .table) : propValid Γ φ = true := by
  unfold proofOf at shown
  split at shown
  · assumption
  · exact absurd shown scriptOf_ne_table

/-- If `consistencyOf` finds the premises consistent, every premise is true in its model. -/
theorem consistencyOf_consistent {runs : Runs} {limits : Search.Limits} {Γ : List Form}
    {model : FinModel} (known : consistencyOf runs limits Γ = .consistent model) :
    Γ.all (·.evalFin model []) = true := by
  unfold consistencyOf at known
  split at known
  · next found =>
    rw [Consistency.consistent.injEq] at known
    rw [← known]
    exact Search.satisfy_sound found
  · split at known <;> simp at known

/-- If `consistencyOf` finds the premises inconsistent by the truth table, they entail
falsehood. -/
theorem consistencyOf_inconsistent {runs : Runs} {limits : Search.Limits} {Γ : List Form}
    (known : consistencyOf runs limits Γ = .inconsistent .table) : Entails Γ .fls := by
  unfold consistencyOf at known
  split at known
  · simp at known
  · split at known
    · next shown =>
      rw [Consistency.inconsistent.injEq] at known
      rw [known] at shown
      exact propValid_sound (proofOf_table shown)
    · simp at known

/-- A step with the verdict `invalid` is not valid: its premises do not entail its
conclusion. -/
theorem resultOf_invalid {runs : Runs} {Γ : List Form} {φ : Form} {limits : Search.Limits}
    {model : FinModel} (known : (resultOf runs Γ φ limits).verdict = .invalid model) :
    ¬ Entails Γ φ := by
  unfold resultOf at known
  split at known
  · simp at known
  · split at known
    · simp at known
    · split at known
      · simp at known
      · split at known
        · next found =>
          rw [Verdict.invalid.injEq] at known
          rw [known] at found
          exact countermodel_refutes model (Search.countermodel_sound found)
        · simp only at known
          split at known
          · simp at known
          · split at known <;> simp at known

/-- A step that the truth table judges `valid` is valid: its premises entail its
conclusion. -/
theorem resultOf_table {runs : Runs} {Γ : List Form} {φ : Form} {limits : Search.Limits}
    (known : (resultOf runs Γ φ limits).verdict = .valid .table) : Entails Γ φ := by
  unfold resultOf at known
  split at known
  · simp at known
  · split at known
    · simp at known
    · split at known
      · next shown => exact propValid_sound shown
      · split at known
        · simp at known
        · simp only at known
          split at known
          · simp at known
          · split at known
            · next proved =>
              rw [Verdict.valid.injEq] at known
              rw [known] at proved
              exact absurd proved scriptOf_ne_table
            · simp at known

/-- Premises that the result finds consistent are consistent: they do not entail
falsehood. -/
theorem resultOf_consistent {runs : Runs} {Γ : List Form} {φ : Form} {limits : Search.Limits}
    {model : FinModel} (known : (resultOf runs Γ φ limits).consistency = .consistent model) :
    ¬ Entails Γ .fls := by
  refine model_satisfies model ?_
  unfold resultOf at known
  split at known
  · simp at known
  · cases same : consistencyOf runs limits Γ with
    | inconsistent how => simp [same] at known
    | consistent found =>
      have isFound : found = model := by
        rw [same] at known
        simp only at known
        split at known
        · simpa using known
        · split at known <;> simpa using known
      exact isFound ▸ consistencyOf_consistent same
    | unknown why =>
      rw [same] at known
      simp only at known
      split at known
      · simp at known
      · split at known
        · next found =>
          have isFound := Search.countermodel_sound found
          simp only [Consistency.consistent.injEq] at known
          rw [known, Bool.and_eq_true] at isFound
          exact isFound.1
        · simp at known

/-- Premises that the result finds inconsistent by the truth table are inconsistent, so the
step is trivially valid. -/
theorem resultOf_inconsistent {runs : Runs} {Γ : List Form} {φ : Form} {limits : Search.Limits}
    (known : (resultOf runs Γ φ limits).consistency = .inconsistent .table) : Entails Γ φ := by
  refine Entails.of_fls ?_
  unfold resultOf at known
  split at known
  · simp at known
  · cases same : consistencyOf runs limits Γ with
    | inconsistent how =>
      rw [same] at known
      simp only [Consistency.inconsistent.injEq] at known
      exact consistencyOf_inconsistent (known ▸ same)
    | consistent found =>
      rw [same] at known
      simp only at known
      split at known
      · simp at known
      · split at known <;> simp at known
    | unknown why =>
      rw [same] at known
      simp only at known
      split at known
      · simp at known
      · split at known <;> simp at known

/-- A premise that the truth table shows to be idle is idle: the other premises entail the
conclusion. -/
theorem needOf_idle {runs : Runs} {rest : List Form} {φ : Form} {limits : Search.Limits}
    (known : needOf runs rest φ limits = .idle .table) : Entails rest φ := by
  unfold needOf at known
  split at known
  · next shown => exact propValid_sound shown
  · split at known
    · simp at known
    · split at known
      · next proved =>
        rw [Need.idle.injEq] at known
        rw [known] at proved
        exact absurd proved scriptOf_ne_table
      · simp at known

/-- A premise that `needOf` finds needed is needed: the other premises do not entail the
conclusion. -/
theorem needOf_needed {runs : Runs} {rest : List Form} {φ : Form} {limits : Search.Limits}
    {model : FinModel} (known : needOf runs rest φ limits = .needed model) :
    ¬ Entails rest φ := by
  unfold needOf at known
  split at known
  · simp at known
  · split at known
    · next found =>
      rw [Need.needed.injEq] at known
      rw [known] at found
      exact countermodel_refutes model (Search.countermodel_sound found)
    · split at known <;> simp at known

end Baroco.Logic
