import Baroco

/-!
# The `baroco` executable

The executable moves text between the streams and the pure functions of
`Baroco.Wire.Cli`. It also holds the texts that are compiled in: the version
in `lakefile.toml` and the texts of `kit/`.
-/

open Baroco

/-- The text of `lakefile.toml` when this module was compiled. -/
def lakefileText : String := include_str "lakefile.toml"

#guard (versionOf lakefileText).isSome

/-- The version of this build. -/
def version : String := (versionOf lakefileText).getD ""

/-- The texts of `kit/`, read when this module was compiled. -/
def kit : Kit :=
  { usage := include_str "kit/usage.md"
    readBlind := include_str "kit/protocols/read-blind.md"
    annotateSyntax := include_str "kit/protocols/annotate-syntax.md"
    formalise := include_str "kit/protocols/formalise.md"
    reviewForms := include_str "kit/protocols/review-forms.md"
    triage := include_str "kit/protocols/triage.md"
    revise := include_str "kit/protocols/revise.md" }

/-- The entry point. The return value is the exit code. -/
def main (args : List String) : IO UInt32 := do
  let output ← match Wire.plan (commands kit version) version args with
    | .print output => pure output
    | .call handler => do
      let input ← (← IO.getStdin).readBinToEnd
      pure (Wire.respondBytes handler input)
  IO.print output.stdout
  IO.eprint output.stderr
  pure output.exitCode
