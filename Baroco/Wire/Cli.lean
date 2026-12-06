import Baroco.Wire.Envelope

/-!
# Command line of `baroco`

`plan` interprets the arguments and `respond` answers one request. Both are pure functions, so
the executable only moves text between them and the standard streams.
-/

namespace Baroco.Wire

open Lean (Json)

/-- The exit code for a result. -/
def exitResult : UInt32 := 0

/-- The exit code for a rejected request. -/
def exitRejected : UInt32 := 2

/-- The exit code for an unusable command line. -/
def exitUsage : UInt32 := 64

/-- What the executable writes, and the exit code it returns. -/
structure Output where
  /-- The exit code. -/
  exitCode : UInt32
  /-- Text for standard output. -/
  stdout : String := ""
  /-- Text for standard error. -/
  stderr : String := ""
  deriving DecidableEq, Repr

/-- What the executable does for a command line. -/
inductive Action where
  /-- Writes the output without reading a request. -/
  | print (output : Output)
  /-- Reads a request from standard input and passes it to the handler. -/
  | call (handler : Handler)

/-- The usage text, listing the subcommands in table order. -/
def usage (commands : List (String × Handler)) : String :=
  "usage: baroco <subcommand>\n" ++
  "       baroco --version | --help\n" ++
  "\n" ++
  "A subcommand reads one JSON request from standard input and writes one JSON\n" ++
  "response to standard output. Exit code 0: a result. Exit code 2: a rejected\n" ++
  "request; the response says how to correct it.\n" ++
  "\n" ++
  "subcommands:\n" ++
  String.join (commands.map fun (name, _) => s!"  {name}\n")

/-- The action for an unusable command line: reports the problem and the usage text on
standard error. -/
private def misuse (commands : List (String × Handler)) (problem : String) : Action :=
  .print { exitCode := exitUsage, stderr := s!"baroco: {problem}\n\n{usage commands}" }

/-- Chooses the action for the arguments `args`. `version` is the string that `--version`
reports. -/
def plan (commands : List (String × Handler)) (version : String) (args : List String) : Action :=
  match args with
  | [] => .print { exitCode := exitUsage, stderr := usage commands }
  | ["--version"] => .print { exitCode := exitResult, stdout := s!"baroco {version}\n" }
  | ["--help"] => .print { exitCode := exitResult, stdout := usage commands }
  | [name] =>
    match commands.lookup name with
    | some handler => .call handler
    | none => misuse commands s!"'{name}' is not a subcommand"
  | name :: _ =>
    if (commands.lookup name).isSome then misuse commands "a subcommand takes no argument"
    else misuse commands s!"'{name}' is not a subcommand"

/-- Output that writes one JSON value on a single line. -/
private def line (exitCode : UInt32) (response : Json) : Output :=
  { exitCode, stdout := response.compress ++ "\n" }

/-- The output for a rejected request. -/
def reject (rejection : Rejection) : Output :=
  line exitRejected (sealRejection rejection)

/-- Runs `handler` on the request text `input` and returns the output. -/
def respond (handler : Handler) (input : String) : Output :=
  match openRequest input >>= handler with
  | .ok result => line exitResult (sealResult result)
  | .error rejection => reject rejection

/-- Like `respond`, for raw request bytes. The bytes must be UTF-8. -/
def respondBytes (handler : Handler) (input : ByteArray) : Output :=
  match String.fromUTF8? input with
  | some text => respond handler text
  | none => reject ⟨"bad-utf8", "The request is not UTF-8 text. Send one JSON object as UTF-8."⟩

end Baroco.Wire
