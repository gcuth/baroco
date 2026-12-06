import Baroco.Logic.Form

/-!
# Proof files

When neither the truth table nor the countermodel search settles a step, the
server asks Lean for a proof. `proofFile` writes the Lean file for a step: the
statement `Entails Γ φ` with the forms as literals, the tactic set
`baroco_fo` as its proof, and a command that prints the axioms the proof
uses.

The file contains no client text. A form is data made of predicate, constant
and variable indices, so the file holds only constructor names of `Term` and
`Form`, numbers and brackets.

The server runs Lean on the file under a time limit and records three things
in a `Run`: whether Lean accepted the file, which axioms it printed, and
whether the run hit the time limit. The run proves the step if Lean accepted
the file and every axiom is one of the three permitted ones (`Run.proves`).
-/

namespace Baroco.Logic

/-- A term as Lean source text. -/
def Term.literal : Term → String
  | .var i => s!"Term.var {i}"
  | .const c => s!"Term.const {c}"

/-- A form as Lean source text, in brackets. -/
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

/-- Name of the theorem in a proof file. -/
def theoremName : String := "step"

/-- The Lean file that states that the premises `Γ` entail the conclusion `φ`, proves it with
the tactic set, and prints the axioms of the proof. -/
def proofFile (Γ : List Form) (φ : Form) : String :=
  let premises := ",\n     ".intercalate (Γ.map Form.literal)
  "import Baroco.Logic.Tactic\n\nopen Baroco.Logic\n\n" ++
  s!"theorem {theoremName} : Entails\n    [{premises}]\n    {φ.literal} := by\n  baroco_fo\n\n" ++
  s!"#print axioms {theoremName}\n"

/-- The axioms that a proof of a step can use. -/
def permittedAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

/-- What the server observed when it ran Lean on a proof file. -/
structure Run where
  /-- Whether Lean accepted the file: the run ended without error and printed the theorem's
  axioms. -/
  elaborated : Bool
  /-- Axioms that Lean printed for the theorem. -/
  axioms : List String
  /-- Whether the run hit its time limit and the server stopped it. -/
  stopped : Bool := false
  deriving DecidableEq, Repr

/-- Whether the run proves the step: Lean accepted the file, and the proof uses only
permitted axioms. -/
def Run.proves (run : Run) : Bool :=
  run.elaborated && run.axioms.all permittedAxioms.contains

end Baroco.Logic
