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

/-- The texts that `guide` serves, read from `kit/` when this module was compiled. -/
def topics : List Command.Topic :=
  [{ name := "usage", text := include_str "kit/usage.md" }]

/-- The entry point. The return value is the exit code. -/
def main (args : List String) : IO UInt32 := do
  let output ← match Wire.plan (commands topics version) version args with
    | .print output => pure output
    | .call handler => do
      let input ← (← IO.getStdin).readBinToEnd
      pure (Wire.respondBytes handler input)
  IO.print output.stdout
  IO.eprint output.stderr
  pure output.exitCode
