import Baroco.Logic.Form

/-!
# Proof files

When the truth table and the search for a countermodel give no verdict for a
step, the server asks Lean for a proof (the specification, section 11.6, step
3c). `proofFile` is the text of the Lean file for a step: the statement
`Entails Γ φ` with literals for the forms, the tactic set `baroco_fo` as its
proof, and the command that prints the axioms of the proof.

The file has no text of a client. A form is data: numbers of predicates, of
constants and of variables. So the file has only the names of the
constructors of `Term` and `Form`, numbers and brackets.

The server runs Lean on the file with a limit of time, and reads three
things: whether Lean accepted the file, the axioms that Lean printed, and
whether the run used its time (`Run`). The run proves the step if Lean
accepted the file and each axiom is one of the three permitted axioms
(`Run.proves`).
-/

namespace Baroco.Logic

/-- A term as the text of a Lean term. -/
def Term.literal : Term → String
  | .var i => s!"Term.var {i}"
  | .const c => s!"Term.const {c}"

/-- A form as the text of a Lean term, in brackets. -/
def Form.literal : Form → String
  | .atom p args => s!"(Form.atom {p} [{", ".intercalate (args.map Term.literal)}])"
  | .eq a b => s!"(Form.eq ({a.literal}) ({b.literal}))"
  | .fls => "Form.fls"
  | .imp a b => s!"(Form.imp {a.literal} {b.literal})"
  | .and a b => s!"(Form.and {a.literal} {b.literal})"
  | .or a b => s!"(Form.or {a.literal} {b.literal})"
  | .not a => s!"(Form.not {a.literal})"
  | .iff a b => s!"(Form.iff {a.literal} {b.literal})"
  | .all body => s!"(Form.all {body.literal})"
  | .ex body => s!"(Form.ex {body.literal})"
  | .box m a => s!"(Form.box {m} {a.literal})"
  | .dia m a => s!"(Form.dia {m} {a.literal})"

/-- The name of the theorem of a proof file. -/
def theoremName : String := "step"

/-- The text of the Lean file that states that the premises `Γ` entail the conclusion `φ`,
proves the statement with the tactic set, and prints the axioms of the proof. -/
def proofFile (Γ : List Form) (φ : Form) : String :=
  let premises := ",\n     ".intercalate (Γ.map Form.literal)
  "import Baroco.Logic.Tactic\n\nopen Baroco.Logic\n\n" ++
  s!"theorem {theoremName} : Entails\n    [{premises}]\n    {φ.literal} := by\n  baroco_fo\n\n" ++
  s!"#print axioms {theoremName}\n"

/-- The axioms that a proof of a step can use. -/
def permittedAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

/-- What the server read of a run of Lean on a proof file. -/
structure Run where
  /-- Did Lean accept the file: did the run end with no error, and print the axioms of the
  theorem? -/
  elaborated : Bool
  /-- The axioms that Lean printed for the theorem. -/
  axioms : List String
  /-- Did the run use its time, so that the server stopped it? -/
  stopped : Bool := false
  deriving DecidableEq, Repr

/-- Does the run prove the step: did Lean accept the file, with permitted axioms only? -/
def Run.proves (run : Run) : Bool :=
  run.elaborated && run.axioms.all permittedAxioms.contains

end Baroco.Logic
