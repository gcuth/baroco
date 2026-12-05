import Baroco.Cert.Gen

/-!
# The run of Lean on a certificate file

The MCP server runs Lean on a certificate file. The file has a line
`#print axioms` for each theorem, so Lean prints the axioms that the proof of
each theorem uses. This module decides what a run says of each theorem, and
if the run certifies the file (the specification, section 16).

A theorem is proved if Lean printed its axioms and each one is a permitted
axiom: `propext`, `Classical.choice` or `Quot.sound`. A proof that Lean did
not accept has the axiom `sorryAx`, which is not permitted. A run certifies a
file if Lean accepted the whole file, and each theorem is proved. The first
condition is not a part of the second one: a `#guard` line that fails is an
error of the file, and it is no theorem.
-/

namespace Baroco.Cert

/-- What the server read of a run of Lean on a certificate file. -/
structure Run where
  /-- Did Lean accept the file: did the run end with no error? -/
  elaborated : Bool
  /-- Did the run use its time, so that the server stopped it? -/
  stopped : Bool := false
  /-- The axioms that Lean printed: the name of a theorem as Lean prints it, and its
  axioms. -/
  axioms : List (String × List String) := []
  deriving DecidableEq, Repr

/-- The state of a theorem of a certificate file after a run of Lean. -/
inductive Status where
  /-- Lean accepted the proof, and it uses these axioms, which are permitted. -/
  | proved (axioms : List String)
  /-- The proof uses these axioms, which are not permitted. -/
  | forbidden (axioms : List String)
  /-- Lean printed no axioms for the theorem: the run stopped before the line of the
  theorem, or Lean does not have the theorem. -/
  | unchecked
  deriving DecidableEq, Repr

/-- The name of a status on the wire. -/
def Status.name : Status → String
  | .proved _ => "proved"
  | .forbidden _ => "forbidden"
  | .unchecked => "unchecked"

/-- The name of a theorem of a certificate file as Lean prints it: with the namespace of the
file. -/
def printedName (name : String) : String := s!"{space}.{ident name}"

namespace Run

/-- The state of the theorem with the name `name` after the run. -/
def statusOf (run : Run) (name : String) : Status :=
  match run.axioms.lookup (printedName name) with
  | none => .unchecked
  | some axioms =>
    match axioms.filter (!Logic.permittedAxioms.contains ·) with
    | [] => .proved axioms
    | outside => .forbidden outside

/-- Does the run certify a file with the theorems `names`: did Lean accept the file, and is
each theorem proved with permitted axioms only? -/
def certifies (run : Run) (names : List String) : Bool :=
  run.elaborated && names.all fun name => (run.statusOf name).name == "proved"

end Run

end Baroco.Cert
