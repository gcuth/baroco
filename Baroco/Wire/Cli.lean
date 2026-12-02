import Baroco.Wire.Envelope

/-!
# The command line of `baroco`

`plan` reads the arguments. `respond` answers one request. Both are pure
functions, so the executable only moves text between them and the streams.
-/

namespace Baroco.Wire

open Lean (Json)

/-- The exit code for a result. -/
def exitResult : UInt32 := 0

/-- The exit code for a rejected request. -/
def exitRejected : UInt32 := 2

/-- The exit code for a command line that `baroco` cannot use. -/
def exitUsage : UInt32 := 64

/-- The text that the executable writes, and its exit code. -/
structure Output where
  /-- The exit code. -/
  exitCode : UInt32
  /-- The text for standard output. -/
  stdout : String := ""
  /-- The text for standard error. -/
  stderr : String := ""
  deriving DecidableEq, Repr

/-- What the executable does for a command line. -/
inductive Action where
  /-- Write the output. No request is necessary. -/
  | print (output : Output)
  /-- Read a request from standard input and give it to the handler. -/
  | call (handler : Handler)

/-- The usage text. It lists the subcommands in table order. -/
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

/-- The action for a command line that `baroco` cannot use. -/
private def misuse (commands : List (String × Handler)) (problem : String) : Action :=
  .print { exitCode := exitUsage, stderr := s!"baroco: {problem}\n\n{usage commands}" }

/-- The action for the arguments `args`. `version` is the version of this build. -/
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

/-- The output for one JSON value: one line. -/
private def line (exitCode : UInt32) (response : Json) : Output :=
  { exitCode, stdout := response.compress ++ "\n" }

/-- The output for a rejected request. -/
def reject (rejection : Rejection) : Output :=
  line exitRejected (sealRejection rejection)

/-- The output of `handler` for the request text `input`. -/
def respond (handler : Handler) (input : String) : Output :=
  match openRequest input >>= handler with
  | .ok result => line exitResult (sealResult result)
  | .error rejection => reject rejection

/-- The output of `handler` for the request bytes `input`. The bytes must be UTF-8. -/
def respondBytes (handler : Handler) (input : ByteArray) : Output :=
  match String.fromUTF8? input with
  | some text => respond handler text
  | none => reject ⟨"bad-utf8", "The request is not UTF-8 text. Send one JSON object as UTF-8."⟩

end Baroco.Wire
