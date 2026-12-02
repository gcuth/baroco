import Baroco.Command.Guide
import Baroco.Wire.Cli

/-!
# Tests for the subcommand `guide`
-/

namespace BarocoTest.Command.Guide

open Baroco
open Baroco.Command (Topic)

/-- The topics of the tests. -/
def topics : List Topic :=
  [{ name := "usage", text := "# Usage of baroco\n\nCall `guide` first.\n" },
   { name := "read-blind", text := "## Protocol: read blind\nAnswer every question.\n" }]

/-- The standard output of `guide` for a request. -/
def out (request : String) : String := (Wire.respond (Command.guide topics) request).stdout

/-- The exit code of `guide` for a request. -/
def code (request : String) : UInt32 := (Wire.respond (Command.guide topics) request).exitCode

/-! ## Titles -/

#guard (topics.map Topic.title) = ["Usage of baroco", "Protocol: read blind"]
#guard ({ name := "empty", text := "" } : Topic).title = ""
#guard ({ name := "plain", text := "No heading mark\nmore" } : Topic).title = "No heading mark"

/-! ## No topic: the list of topics and the recommended first call -/

#guard out "{\"schema\": \"baroco/0.1\"}" =
  "{\"first_call\":{\"arguments\":{},\"tool\":\"doc_open\"}," ++
  "\"schema\":\"baroco/0.1\"," ++
  "\"text\":\"Topics:\\n- usage: Usage of baroco\\n- read-blind: Protocol: read blind\\n\\n" ++
  "First call: doc_open with the text of the draft, or with the path of its file. " ++
  "The topic \\\"usage\\\" describes each tool.\"," ++
  "\"topics\":[{\"name\":\"usage\",\"title\":\"Usage of baroco\"}," ++
  "{\"name\":\"read-blind\",\"title\":\"Protocol: read blind\"}]}\n"

-- `null` is the same as no topic.
#guard out "{\"schema\": \"baroco/0.1\", \"topic\": null}" = out "{\"schema\": \"baroco/0.1\"}"
#guard code "{\"schema\": \"baroco/0.1\"}" = 0

/-! ## A topic: its text -/

#guard out "{\"schema\": \"baroco/0.1\", \"topic\": \"usage\"}" =
  "{\"schema\":\"baroco/0.1\",\"text\":\"# Usage of baroco\\n\\nCall `guide` first.\\n\"," ++
  "\"topic\":\"usage\"}\n"
#guard code "{\"schema\": \"baroco/0.1\", \"topic\": \"read-blind\"}" = 0

/-! ## Rejected requests -/

#guard out "{\"schema\": \"baroco/0.1\", \"topic\": \"style\"}" =
  "{\"error\":{\"code\":\"unknown-topic\",\"message\":\"There is no topic \\\"style\\\". " ++
  "The topics are: usage, read-blind.\"},\"schema\":\"baroco/0.1\"}\n"
#guard code "{\"schema\": \"baroco/0.1\", \"topic\": \"style\"}" = 2

#guard out "{\"schema\": \"baroco/0.1\", \"topic\": 3}" =
  "{\"error\":{\"code\":\"bad-request\",\"message\":\"The field \\\"topic\\\" must be a string.\"}," ++
  "\"schema\":\"baroco/0.1\"}\n"

#guard out "{\"schema\": \"baroco/0.1\", \"topics\": \"usage\", \"x\": 1}" =
  "{\"error\":{\"code\":\"bad-request\",\"message\":\"The request has the unknown fields " ++
  "\\\"topics\\\", \\\"x\\\". The fields of this subcommand are: \\\"topic\\\".\"}," ++
  "\"schema\":\"baroco/0.1\"}\n"

end BarocoTest.Command.Guide
