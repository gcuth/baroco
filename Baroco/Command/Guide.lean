import Baroco.Wire.Request

/-!
# The subcommand `guide`

`guide` serves the usage text and the protocol texts of `kit/`. The executable
supplies the texts, so this module reads no file.
-/

namespace Baroco.Command

open Lean (Json)

/-- One text that `guide` serves. -/
structure Topic where
  /-- The name that a request uses. -/
  name : String
  /-- The text, in Markdown. -/
  text : String

/-- The title of a topic: its first line, without a Markdown heading mark. -/
def Topic.title (topic : Topic) : String :=
  match topic.text.splitOn "\n" with
  | first :: _ => (first.dropWhile (· == '#')).trimAscii.toString
  | [] => ""

/-- The call that a session makes first. -/
def firstCall : Json :=
  Json.mkObj [("tool", "doc_open"), ("arguments", Json.mkObj [])]

/-- The first call, in words. -/
def firstCallText : String :=
  "First call: doc_open with the text of the draft, or with the path of its file. " ++
  "The topic \"usage\" describes each tool."

/-- The response to a request with no topic: the topics and the first call. -/
private def index (topics : List Topic) : Json :=
  let lines := topics.map fun topic => s!"- {topic.name}: {topic.title}\n"
  Json.mkObj [
    ("topics", Json.arr (topics.map fun topic =>
      Json.mkObj [("name", topic.name), ("title", topic.title)]).toArray),
    ("first_call", firstCall),
    ("text", s!"Topics:\n{String.join lines}\n{firstCallText}")]

/-- The subcommand `guide` for the texts `topics`. -/
def guide (topics : List Topic) : Wire.Handler := fun request => do
  let topic ← Wire.fromRequest do
    let fields ← (Wire.Cursor.top request).object ["topic"]
    (fields.optional "topic").mapM (·.string)
  match topic with
  | none => pure (index topics)
  | some name =>
    match topics.find? (·.name == name) with
    | some topic => pure (Json.mkObj [("topic", topic.name), ("text", topic.text)])
    | none => throw ⟨"unknown-topic",
        s!"There is no topic \"{name}\". The topics are: " ++
        s!"{", ".intercalate (topics.map (·.name))}."⟩

end Baroco.Command
