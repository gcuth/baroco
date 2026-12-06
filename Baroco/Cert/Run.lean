import Baroco.Cert.Gen

/-!
# Lean runs on certificate files

The MCP server runs Lean on a certificate file. The file has a `#print axioms` line for every
theorem, so Lean prints the axioms that each proof uses. This module decides what a run says
about each theorem, and whether the run certifies the file.

A theorem is proved if Lean printed its axioms and every one is permitted: `propext`,
`Classical.choice` or `Quot.sound`. A proof that Lean rejected uses the axiom `sorryAx`, which
is not permitted. A run certifies a file if Lean accepted the whole file and every theorem is
proved. The first condition does not follow from the second: a failing `#guard` line is an
error in the file, but it is not a theorem.
-/

namespace Baroco.Cert

/-- What the server read from a Lean run on a certificate file. -/
structure Run where
  /-- Whether Lean accepted the file, that is, whether the run ended without an error. -/
  elaborated : Bool
  /-- Whether the run used up its time, so that the server stopped it. -/
  stopped : Bool := false
  /-- The axioms that Lean printed: each theorem's name as Lean prints it, with its
  axioms. -/
  axioms : List (String × List String) := []
  deriving DecidableEq, Repr

/-- The state of a theorem in a certificate file after a Lean run. -/
inductive Status where
  /-- Lean accepted the proof, and every axiom it uses is permitted. -/
  | proved (axioms : List String)
  /-- The proof uses these axioms, which are not permitted. -/
  | forbidden (axioms : List String)
  /-- Lean printed no axioms for the theorem: the run stopped before the theorem's line, or
  Lean does not know the theorem. -/
  | unchecked
  deriving DecidableEq, Repr

/-- The wire name of a status. -/
def Status.name : Status → String
  | .proved _ => "proved"
  | .forbidden _ => "forbidden"
  | .unchecked => "unchecked"

/-- The name of a certificate theorem as Lean prints it, qualified by the file's namespace. -/
def printedName (name : String) : String := s!"{space}.{ident name}"

namespace Run

/-- The state of the theorem `name` after the run. -/
def statusOf (run : Run) (name : String) : Status :=
  match run.axioms.lookup (printedName name) with
  | none => .unchecked
  | some axioms =>
    match axioms.filter (!Logic.permittedAxioms.contains ·) with
    | [] => .proved axioms
    | outside => .forbidden outside

/-- Whether the run certifies a file with the theorems `names`: Lean accepted the file, and
every theorem is proved with permitted axioms only. -/
def certifies (run : Run) (names : List String) : Bool :=
  run.elaborated && names.all fun name => (run.statusOf name).name == "proved"

end Run

end Baroco.Cert
