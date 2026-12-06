import Baroco.Logic.Modal
import Baroco.Logic.Proof
import Baroco.Logic.Prop
import Baroco.Logic.Search

/-!
# The verdict of a step

A step has premises `Γ` and a conclusion `φ`. `resultOf` gives what the
checks know of such a step (the specification, section 11.6, steps 2 and 3):
the consistency of the premises, and the verdict.

* Step 2, consistency. The search looks for a finite model of the premises.
  A model shows that they are consistent. With no model, the truth table and
  then a run of the tactic set show that the premises entail the form that
  is never true: then they are inconsistent, and the step is valid for a
  trivial reason (`Verdict.trivial`).
* Step 3a. The truth table shows that the step is valid (`propValid`).
* Step 3b. The search finds a countermodel: a finite model in which each
  premise is true and the conclusion is false. The step is not valid. A
  countermodel is a model of the premises, so the premises are consistent.
* Step 3c. Lean accepted the proof file of the step (`proofFile`), with
  permitted axioms only: the step is valid.
* Step 3d. If not, the step has no verdict (`Unknown`).

The procedure runs no process. Lean runs on a proof file in the server, and
the procedure reads the record of this run (`Runs`). If the server has no
run of a file that the procedure needs, the result is unknown and
`Result.awaits` names the file. The procedure asks for one file at a time
for a step: first for the proof that the premises are inconsistent, if the
search found no model of them, and then for the proof of the step. So the
server does not run the proof of a step that is valid for a trivial reason.

For a valid step, `needOf` says if the conclusion needs one of the premises
(step 4): the truth table, the search for a countermodel and a run of Lean
say if the other premises entail the conclusion.

A verdict that needs no run of Lean is proved sound here: a step with a
countermodel is not valid, a step that the truth table shows is valid, and
premises with a model are consistent (`resultOf_invalid`, `resultOf_table`,
`resultOf_consistent`, `resultOf_inconsistent`). The same holds for the need
for a premise (`needOf_idle`, `needOf_needed`). A verdict from a run rests on
this run: Lean checked the proof.

The procedure reads forms with no modal operator. A modal step with letters
only comes to it as a first-order step (`Signature.pose`): the functions
`Signature.resultOf`, `Signature.consistencyOf`, `Signature.needOf` and
`Signature.awaits` pose a step for the forms of a signature, and then ask
the procedure. So a proof file and its run are those of the posed step. A
modal form with a term, an equality or a quantifier has no check in this
build: a step with such a form has no verdict (`Unknown.modal`).
-/

namespace Baroco.Logic

/-- The runs of proof files that the server has: the run of the proof file of the step with
some premises and a conclusion (`proofFile`), if the server has one. -/
abbrev Runs := List Form → Form → Option Run

/-- How the checks know that some premises entail a form. -/
inductive Proof where
  /-- By propositional reasoning: the truth table has no row with true premises and a false
  conclusion (`propValid`). -/
  | table
  /-- By a run of Lean that accepted the proof of the tactic set, with permitted axioms
  only. -/
  | script
  deriving DecidableEq, Repr

/-- Why the checks have no answer to a question about a step. -/
inductive Unknown where
  /-- A form of the step has a modal operator, and the step is no modal step of this build
  (`isModalStep`): a form of it has a term, an equality or a quantifier. -/
  | modal
  /-- The server has no run of the proof file. `exhausted` says if the search read each
  domain to its end and found no model: if not, the search used its budget. -/
  | pending (exhausted : Bool)
  /-- The run of the proof file gave no proof. `stopped` says if the run used its time. -/
  | unproved (exhausted stopped : Bool)
  deriving DecidableEq, Repr

/-- What the checks know of the consistency of the premises of a step. -/
inductive Consistency where
  /-- Each premise is true in the model. -/
  | consistent (model : FinModel)
  /-- The premises entail the form that is never true. -/
  | inconsistent (how : Proof)
  /-- The checks do not know. -/
  | unknown (why : Unknown)
  deriving DecidableEq, Repr

/-- The verdict of a step. -/
inductive Verdict where
  /-- The premises entail the conclusion. -/
  | valid (how : Proof)
  /-- The premises are inconsistent, so they entail each form: the step is valid for a
  trivial reason. -/
  | trivial
  /-- The premises do not entail the conclusion: each premise is true in the model, and the
  conclusion is false in it. -/
  | invalid (model : FinModel)
  /-- The checks have no verdict. -/
  | unknown (why : Unknown)
  deriving DecidableEq, Repr

/-- Is the step valid: do its premises entail its conclusion? -/
def Verdict.isValid : Verdict → Bool
  | .valid _ | .trivial => true
  | .invalid _ | .unknown _ => false

/-- What the checks know of a step: the consistency of its premises, and its verdict. -/
structure Result where
  /-- The consistency of the premises. -/
  consistency : Consistency
  /-- The verdict. -/
  verdict : Verdict
  deriving DecidableEq, Repr

/-- Step 3c for some premises and a form: the run of the proof file. `exhausted` says if a
search read each domain and found no model: an answer of the kind `Unknown` has it. -/
def scriptOf (runs : Runs) (exhausted : Bool) (Γ : List Form) (φ : Form) : Except Unknown Proof :=
  match runs Γ φ with
  | some run => if run.proves then .ok .script else .error (.unproved exhausted run.stopped)
  | none => .error (.pending exhausted)

/-- Steps 3a and 3c for some premises and a form: the truth table, and then the run of the
proof file. -/
def proofOf (runs : Runs) (exhausted : Bool) (Γ : List Form) (φ : Form) : Except Unknown Proof :=
  if propValid Γ φ then .ok .table else scriptOf runs exhausted Γ φ

/-- Step 2: the consistency of some premises with no modal operator. -/
def consistencyOf (runs : Runs) (limits : Search.Limits) (Γ : List Form) : Consistency :=
  match Search.satisfy Γ limits with
  | .found model => .consistent model
  | found =>
    match proofOf runs (found == .absent) Γ .fls with
    | .ok how => .inconsistent how
    | .error why => .unknown why

/-- What the checks know of the step with the premises `Γ` and the conclusion `φ`, with the
runs of proof files that the server has. -/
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

/-- The proof file that the result of a step waits for, as the premises and the conclusion
of the file: the file that says that the premises are inconsistent, or the file of the
step. A result with each answer waits for none. -/
def Result.awaits (Γ : List Form) (φ : Form) (result : Result) : Option (List Form × Form) :=
  match result.consistency, result.verdict with
  | .unknown (.pending _), _ => some (Γ, .fls)
  | _, .unknown (.pending _) => some (Γ, φ)
  | _, _ => none

/-- What the checks know of the need for one premise of a valid step: do the other premises
of the step entail its conclusion? -/
inductive Need where
  /-- The conclusion needs the premise: each other premise is true in the model, and the
  conclusion is false in it. -/
  | needed (model : FinModel)
  /-- The conclusion does not need the premise: the other premises entail it. -/
  | idle (how : Proof)
  /-- The checks do not know. -/
  | unknown (why : Unknown)
  deriving DecidableEq, Repr

/-- Step 4 for one premise of a valid step: `rest` has the other premises, and `φ` is the
conclusion. The truth table comes first. Then the search looks for a countermodel: with one,
the conclusion needs the premise, and no run of Lean is necessary. With none, the run of the
proof file says if the other premises entail the conclusion. -/
def needOf (runs : Runs) (rest : List Form) (φ : Form) (limits : Search.Limits := {}) : Need :=
  if propValid rest φ then .idle .table
  else
    match Search.countermodel rest φ limits with
    | .found model => .needed model
    | found =>
      match scriptOf runs (found == .absent) rest φ with
      | .ok how => .idle how
      | .error why => .unknown why

/-- The proof file that the answer about a premise waits for, as the premises and the
conclusion of the file. -/
def Need.awaits (rest : List Form) (φ : Form) : Need → Option (List Form × Form)
  | .unknown (.pending _) => some (rest, φ)
  | _ => none

/-! ## The steps of a signature

A step with the forms of a signature goes to the procedure as the signature poses it. -/

namespace Signature

/-- What the checks know of the step with the premises `Γ` and the conclusion `φ`, which are
forms of the signature. -/
def resultOf (sig : Signature) (runs : Runs) (Γ : List Form) (φ : Form)
    (limits : Search.Limits := {}) : Result :=
  let (premises, conclusion) := sig.pose Γ φ
  Logic.resultOf runs premises conclusion limits

/-- What the checks know of the consistency of some forms of the signature. Forms with a
modal operator that are no modal forms of this build have no answer. -/
def consistencyOf (sig : Signature) (runs : Runs) (limits : Search.Limits) (Γ : List Form) :
    Consistency :=
  let premises := (sig.pose Γ .fls).1
  if premises.any (·.isModal) then .unknown .modal
  else Logic.consistencyOf runs limits premises

/-- What the checks know of the need for one premise of a valid step with forms of the
signature: do the other premises `rest` entail the conclusion `φ`? -/
def needOf (sig : Signature) (runs : Runs) (rest : List Form) (φ : Form)
    (limits : Search.Limits := {}) : Need :=
  let (premises, conclusion) := sig.pose rest φ
  Logic.needOf runs premises conclusion limits

/-- The proof file that the result of a step with forms of the signature waits for
(`Result.awaits`). -/
def awaits (sig : Signature) (Γ : List Form) (φ : Form) (result : Result) :
    Option (List Form × Form) :=
  let (premises, conclusion) := sig.pose Γ φ
  result.awaits premises conclusion

/-- The proof file that the answer about a premise of a step with forms of the signature
waits for (`Need.awaits`). -/
def needAwaits (sig : Signature) (rest : List Form) (φ : Form) (need : Need) :
    Option (List Form × Form) :=
  let (premises, conclusion) := sig.pose rest φ
  need.awaits premises conclusion

end Signature

/-! ## The verdicts that need no run of Lean are sound -/

/-- A run of a proof file is no truth table. -/
theorem scriptOf_ne_table {runs : Runs} {exhausted : Bool} {Γ : List Form} {φ : Form} :
    scriptOf runs exhausted Γ φ ≠ .ok .table := by
  unfold scriptOf
  split
  · split <;> simp
  · simp

/-- The answer `table` of steps 3a and 3c is the answer of the truth table. -/
theorem proofOf_table {runs : Runs} {exhausted : Bool} {Γ : List Form} {φ : Form}
    (shown : proofOf runs exhausted Γ φ = .ok .table) : propValid Γ φ = true := by
  unfold proofOf at shown
  split at shown
  · assumption
  · exact absurd shown scriptOf_ne_table

/-- Each premise is true in the model of premises that step 2 finds consistent. -/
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

/-- Premises that step 2 finds inconsistent by the truth table entail the form that is never
true. -/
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

/-- A step with the verdict `valid` by the truth table is valid: its premises entail its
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

/-- The premises of a step that the result finds consistent are consistent: they do not
entail the form that is never true. -/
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

/-- The premises of a step that the result finds inconsistent by the truth table are
inconsistent, so the step is valid for a trivial reason. -/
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

/-- The conclusion needs a premise that the procedure finds necessary: the other premises do
not entail the conclusion. -/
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
