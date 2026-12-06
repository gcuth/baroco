import Baroco

/-!
# The `baroco` executable

The executable passes text between the standard streams and the pure
functions of `Baroco.Wire.Cli`. It also embeds texts at compile time: the
version from `lakefile.toml` and the texts of `kit/`.
-/

open Baroco

/-- Text of `lakefile.toml` at compile time. -/
def lakefileText : String := include_str "lakefile.toml"

#guard (versionOf lakefileText).isSome

/-- Version of the executable, from `lakefile.toml`. -/
def version : String := (versionOf lakefileText).getD ""

/-- Texts of `kit/`, read at compile time. -/
def kit : Kit :=
  { usage := include_str "kit/usage.md"
    readBlind := include_str "kit/protocols/read-blind.md"
    annotateSyntax := include_str "kit/protocols/annotate-syntax.md"
    formalise := include_str "kit/protocols/formalise.md"
    reviewForms := include_str "kit/protocols/review-forms.md"
    triage := include_str "kit/protocols/triage.md"
    revise := include_str "kit/protocols/revise.md" }

/-- Entry point. Returns the exit code. -/
def main (args : List String) : IO UInt32 := do
  let output ← match Wire.plan (commands kit version) version args with
    | .print output => pure output
    | .call handler => do
      let input ← (← IO.getStdin).readBinToEnd
      pure (Wire.respondBytes handler input)
  IO.print output.stdout
  IO.eprint output.stderr
  pure output.exitCode
