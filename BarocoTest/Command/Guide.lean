import Baroco.Command.Guide
import Baroco.Wire.Cli

/-!
# Tests for the subcommand `guide`
-/

namespace BarocoTest.Command.Guide

open Baroco
open Baroco.Command (Topic)

/-- The text of a topic with two sections. The first section has a fenced block with a line
that starts like a heading. -/
def forms : String :=
  "# Forms\n\nThe forms of a reading.\n\n## Units\n\nA unit.\n\n```\n## no heading\n```\n\n" ++
  "## Answers and reasons\n\nAn answer.\n"

/-- The topics of the tests. -/
def topics : List Topic :=
  [{ name := "usage", text := "# Usage of baroco\n\nCall `guide` first.\n" },
   { name := "read-blind", text := "# Protocol: read blind\nAnswer every question.\n" },
   { name := "forms", text := forms }]

/-- The standard output of `guide` for a request. -/
def out (request : String) : String := (Wire.respond (Command.guide topics) request).stdout

/-- The exit code of `guide` for a request. -/
def code (request : String) : UInt32 := (Wire.respond (Command.guide topics) request).exitCode

/-! ## Titles -/

#guard (topics.map Topic.title) = ["Usage of baroco", "Protocol: read blind", "Forms"]
#guard ({ name := "empty", text := "" } : Topic).title = ""
#guard ({ name := "plain", text := "No heading mark\nmore" } : Topic).title = "No heading mark"
#guard ({ name := "deep", text := "## Two marks\nmore" } : Topic).title = "Two marks"

/-! ## Sections -/

/-- The name and the text of each section of a text. -/
def sections (text : String) : List (String × String) :=
  ({ name := "t", text } : Topic).sections.map fun found => (found.name, found.text)

-- A section starts at a heading of the second level, and it ends before the next one. The
-- lines before the first such heading are in no section. A line in a fenced block is no
-- heading.
#guard sections forms =
  [("Units", "## Units\n\nA unit.\n\n```\n## no heading\n```\n"),
   ("Answers and reasons", "## Answers and reasons\n\nAn answer.\n")]
-- A text with no such heading has no section, and a heading of another level starts none.
#guard sections "# Usage of baroco\n\nCall `guide` first.\n" = []
#guard sections "# One\n\n### Three\n\nText.\n" = []
#guard sections "" = []
-- A section has its heading and its lines: the empty lines at its end are not in its text.
#guard sections "## One\n## Two\n\n\n" = [("One", "## One\n"), ("Two", "## Two\n")]
-- The heading of a section is its name, without the spaces at its two ends.
#guard (sections "##  Wide  \nText.").map (·.1) = ["Wide"]
-- A fenced block that does not end takes each later line.
#guard sections "## One\n```\n## Two\n" = [("One", "## One\n```\n## Two\n")]

/-! ## No topic: the list of topics and the recommended first call -/

#guard out "{\"schema\": \"baroco/0.1\"}" =
  "{\"first_call\":{\"arguments\":{},\"tool\":\"doc_open\"}," ++
  "\"schema\":\"baroco/0.1\"," ++
  "\"text\":\"Topics:\\n- usage: Usage of baroco\\n- read-blind: Protocol: read blind\\n" ++
  "- forms: Forms\\n  Sections: Units; Answers and reasons\\n\\n" ++
  "First call: doc_open with the text of the draft, or with the path of its file. " ++
  "The topic \\\"usage\\\" describes each tool. For one section of a topic, give the topic " ++
  "and the name of the section.\"," ++
  "\"topics\":[{\"name\":\"usage\",\"sections\":[],\"title\":\"Usage of baroco\"}," ++
  "{\"name\":\"read-blind\",\"sections\":[],\"title\":\"Protocol: read blind\"}," ++
  "{\"name\":\"forms\",\"sections\":[\"Units\",\"Answers and reasons\"],\"title\":\"Forms\"}]}\n"

-- `null` is the same as no topic.
#guard out "{\"schema\": \"baroco/0.1\", \"topic\": null}" = out "{\"schema\": \"baroco/0.1\"}"
#guard out "{\"schema\": \"baroco/0.1\", \"topic\": null, \"section\": null}" =
  out "{\"schema\": \"baroco/0.1\"}"
#guard code "{\"schema\": \"baroco/0.1\"}" = 0

/-! ## A topic: its text -/

#guard out "{\"schema\": \"baroco/0.1\", \"topic\": \"usage\"}" =
  "{\"schema\":\"baroco/0.1\",\"text\":\"# Usage of baroco\\n\\nCall `guide` first.\\n\"," ++
  "\"topic\":\"usage\"}\n"
#guard code "{\"schema\": \"baroco/0.1\", \"topic\": \"read-blind\"}" = 0
-- `null` is the same as no section.
#guard out "{\"schema\": \"baroco/0.1\", \"topic\": \"usage\", \"section\": null}" =
  out "{\"schema\": \"baroco/0.1\", \"topic\": \"usage\"}"

/-! ## A section of a topic: its text -/

#guard out "{\"schema\": \"baroco/0.1\", \"topic\": \"forms\", \"section\": \"Answers and reasons\"}" =
  "{\"schema\":\"baroco/0.1\",\"section\":\"Answers and reasons\"," ++
  "\"text\":\"## Answers and reasons\\n\\nAn answer.\\n\",\"topic\":\"forms\"}\n"
#guard code "{\"schema\": \"baroco/0.1\", \"topic\": \"forms\", \"section\": \"Units\"}" = 0

/-! ## Rejected requests -/

#guard out "{\"schema\": \"baroco/0.1\", \"topic\": \"style\"}" =
  "{\"error\":{\"code\":\"unknown-topic\",\"message\":\"There is no topic \\\"style\\\". " ++
  "The topics are: usage, read-blind, forms.\"},\"schema\":\"baroco/0.1\"}\n"
#guard code "{\"schema\": \"baroco/0.1\", \"topic\": \"style\"}" = 2

-- A section that the topic does not have: the message names the sections of the topic.
#guard out "{\"schema\": \"baroco/0.1\", \"topic\": \"forms\", \"section\": \"units\"}" =
  "{\"error\":{\"code\":\"unknown-section\",\"message\":\"The topic \\\"forms\\\" has no section " ++
  "\\\"units\\\". Its sections are: Units; Answers and reasons.\"},\"schema\":\"baroco/0.1\"}\n"
#guard out "{\"schema\": \"baroco/0.1\", \"topic\": \"usage\", \"section\": \"Units\"}" =
  "{\"error\":{\"code\":\"unknown-section\",\"message\":\"The topic \\\"usage\\\" has no section " ++
  "\\\"Units\\\". It has no sections.\"},\"schema\":\"baroco/0.1\"}\n"
#guard code "{\"schema\": \"baroco/0.1\", \"topic\": \"forms\", \"section\": \"units\"}" = 2
-- The topic of a section comes first: a section of a topic that does not exist.
#guard out "{\"schema\": \"baroco/0.1\", \"topic\": \"style\", \"section\": \"Units\"}" =
  out "{\"schema\": \"baroco/0.1\", \"topic\": \"style\"}"
-- A section with no topic.
#guard out "{\"schema\": \"baroco/0.1\", \"section\": \"Units\"}" =
  "{\"error\":{\"code\":\"no-topic\",\"message\":\"The field \\\"section\\\" names a section of " ++
  "a topic. Give the name of the topic in the field \\\"topic\\\".\"},\"schema\":\"baroco/0.1\"}\n"
#guard out "{\"schema\": \"baroco/0.1\", \"topic\": null, \"section\": \"Units\"}" =
  out "{\"schema\": \"baroco/0.1\", \"section\": \"Units\"}"

#guard out "{\"schema\": \"baroco/0.1\", \"topic\": 3}" =
  "{\"error\":{\"code\":\"bad-request\",\"message\":\"The field \\\"topic\\\" must be a string.\"}," ++
  "\"schema\":\"baroco/0.1\"}\n"
#guard out "{\"schema\": \"baroco/0.1\", \"topic\": \"forms\", \"section\": 3}" =
  "{\"error\":{\"code\":\"bad-request\",\"message\":\"The field \\\"section\\\" must be a " ++
  "string.\"},\"schema\":\"baroco/0.1\"}\n"

#guard out "{\"schema\": \"baroco/0.1\", \"topics\": \"usage\", \"x\": 1}" =
  "{\"error\":{\"code\":\"bad-request\",\"message\":\"The request has the unknown fields " ++
  "\\\"topics\\\", \\\"x\\\". The fields of this subcommand are: \\\"topic\\\", " ++
  "\\\"section\\\".\"},\"schema\":\"baroco/0.1\"}\n"

end BarocoTest.Command.Guide
