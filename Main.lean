import Baroco

/-!
# The `baroco` executable
-/

/-- The text of `lakefile.toml` when this module was compiled. -/
def lakefileText : String := include_str "lakefile.toml"

#guard (Baroco.versionOf lakefileText).isSome

/-- The version of this build. -/
def version : String := (Baroco.versionOf lakefileText).getD ""

/-- The entry point. The return value is the exit code. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | ["--version"] => do
    IO.println s!"baroco {version}"
    pure 0
  | _ => do
    IO.eprintln "usage: baroco --version"
    pure 64
