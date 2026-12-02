import Baroco.Wire.Cli

/-!
# Tests for `Baroco.Wire.Envelope` and `Baroco.Wire.Cli`
-/

namespace BarocoTest.Wire.Cli

open Lean (Json)
open Baroco.Wire

/-- A handler that returns its request in the field `echo`. -/
def echo : Handler := fun request => pure (Json.mkObj [("echo", request)])

/-- A handler that rejects each request. -/
def refuse : Handler := fun _ => throw { code := "bad-request", message := "Send no request." }

/-- The subcommands of the tests. -/
def commands : List (String × Handler) := [("echo", echo), ("refuse", refuse)]

/-- The usage text for `commands`. -/
def usage : String :=
  "usage: baroco <subcommand>\n" ++
  "       baroco --version | --help\n" ++
  "\n" ++
  "A subcommand reads one JSON request from standard input and writes one JSON\n" ++
  "response to standard output. Exit code 0: a result. Exit code 2: a rejected\n" ++
  "request; the response says how to correct it.\n" ++
  "\n" ++
  "subcommands:\n" ++
  "  echo\n" ++
  "  refuse\n"

/-- The output that `plan` prints, if it calls no handler. -/
def printed (args : List String) : Option Output :=
  match plan commands "1.2.3" args with
  | .print output => some output
  | .call _ => none

/-! ## Command lines that need no request -/

#guard printed ["--version"] = some { exitCode := 0, stdout := "baroco 1.2.3\n" }
#guard printed ["--help"] = some { exitCode := 0, stdout := usage }
#guard printed [] = some { exitCode := 64, stderr := usage }
#guard printed ["nope"] =
  some { exitCode := 64, stderr := "baroco: 'nope' is not a subcommand\n\n" ++ usage }
#guard printed ["echo", "extra"] =
  some { exitCode := 64, stderr := "baroco: a subcommand takes no argument\n\n" ++ usage }
#guard printed ["--version", "extra"] =
  some { exitCode := 64, stderr := "baroco: '--version' is not a subcommand\n\n" ++ usage }

-- A subcommand name gives a call.
#guard (printed ["echo"]).isNone
#guard (printed ["refuse"]).isNone

/-! ## Requests -/

-- A result has exit code 0 and carries the schema id. The handler does not see `schema`.
#guard respond echo "{\"schema\": \"baroco/0.1\", \"x\": 1}" =
  { exitCode := 0, stdout := "{\"echo\":{\"x\":1},\"schema\":\"baroco/0.1\"}\n" }
#guard respond echo "{\"schema\": \"baroco/0.1\"}" =
  { exitCode := 0, stdout := "{\"echo\":{},\"schema\":\"baroco/0.1\"}\n" }

-- A rejection from the handler has exit code 2 and says how to correct the request.
#guard respond refuse "{\"schema\": \"baroco/0.1\"}" =
  { exitCode := 2,
    stdout := "{\"error\":{\"code\":\"bad-request\",\"message\":\"Send no request.\"}," ++
              "\"schema\":\"baroco/0.1\"}\n" }

/-- The exit code and the error code of a response. -/
def rejection (input : String) : UInt32 × Option String :=
  let output := respond echo input
  (output.exitCode,
   (Json.parse output.stdout).toOption.bind fun response =>
     (response.getObjVal? "error" >>= (·.getObjVal? "code") >>= (·.getStr?)).toOption)

-- Text that is not JSON.
#guard rejection "" = (2, some "bad-json")
#guard rejection "{\"schema\": " = (2, some "bad-json")

-- JSON that is not an object.
#guard rejection "[1, 2]" = (2, some "bad-request")
#guard rejection "\"baroco/0.1\"" = (2, some "bad-request")

-- A missing or different schema id.
#guard rejection "{}" = (2, some "bad-schema")
#guard rejection "{\"schema\": \"baroco/9.9\"}" = (2, some "bad-schema")
#guard rejection "{\"schema\": 1}" = (2, some "bad-schema")

-- The message for a different schema id names both ids.
#guard (respond echo "{\"schema\": \"baroco/9.9\"}").stdout =
  "{\"error\":{\"code\":\"bad-schema\",\"message\":\"The request has the schema id " ++
  "\\\"baroco/9.9\\\". This build reads \\\"baroco/0.1\\\". Set the field \\\"schema\\\" to " ++
  "\\\"baroco/0.1\\\".\"},\"schema\":\"baroco/0.1\"}\n"

-- Bytes that are not UTF-8.
#guard (respondBytes echo (ByteArray.mk #[0xff, 0xfe])).exitCode = 2
#guard respondBytes echo "{\"schema\": \"baroco/0.1\"}".toUTF8 =
  respond echo "{\"schema\": \"baroco/0.1\"}"

end BarocoTest.Wire.Cli
