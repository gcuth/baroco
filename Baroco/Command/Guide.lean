import Baroco.Wire.Decode

/-!
# The `guide` subcommand

`guide` serves the usage text and the protocol texts from `kit/`. The executable supplies the
texts, so this module reads no file.

A text is divided into sections: each starts at a second-level heading and ends before the next
one. A request may name one section of a topic, so that a role reads only the part of a text
that it needs.
-/

namespace Baroco.Command

open Lean (Json)

/-- One section of a text. -/
structure Section where
  /-- Name of the section: the text of its heading. -/
  name : String
  /-- Lines of the section, heading first. -/
  lines : List String

/-- Text of a section: its lines, without trailing empty lines. -/
def Section.text (found : Section) : String :=
  String.join ((found.lines.reverse.dropWhile (·.isEmpty)).reverse.map (· ++ "\n"))

/-- Marker that starts a section heading. -/
def sectionMark : String := "## "

/-- Marker that opens and closes a fenced block. A line inside such a block is never a
heading. -/
def fenceMark : String := "```"

/-- Splits lines into sections. `fenced` is whether the lines start inside a fenced block, and
`found` holds the sections already read, most recent first, each with its lines in reverse
order. -/
private def sectionsFrom (fenced : Bool) (found : List Section) : List String → List Section
  | [] => found.reverse.map fun item => { item with lines := item.lines.reverse }
  | line :: rest =>
    let inside := if line.startsWith fenceMark then !fenced else fenced
    if !fenced && line.startsWith sectionMark then
      let name := (line.drop sectionMark.length).trimAscii.toString
      sectionsFrom inside ({ name, lines := [line] } :: found) rest
    else
      match found with
      | current :: before =>
        sectionsFrom inside ({ current with lines := line :: current.lines } :: before) rest
      | [] => sectionsFrom inside [] rest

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

/-- Sections of a topic, in text order. Lines before the first second-level heading belong to
no section. -/
def Topic.sections (topic : Topic) : List Section :=
  sectionsFrom false [] (topic.text.splitOn "\n")

/-- The call that a session makes first. -/
def firstCall : Json :=
  Json.mkObj [("tool", "doc_open"), ("arguments", Json.mkObj [])]

/-- The first call in words, and how to ask for one section of a topic. -/
def firstCallText : String :=
  "First call: doc_open with the text of the draft, or with the path of its file. " ++
  "The topic \"usage\" describes each tool. For one section of a topic, give the topic and " ++
  "the name of the section."

/-- Section names as text, separated by semicolons. -/
private def sectionNames (sections : List Section) : String :=
  "; ".intercalate (sections.map (·.name))

/-- Response to a request without a topic: every topic with its sections, and the first
call. -/
private def index (topics : List Topic) : Json :=
  let lines := topics.map fun topic =>
    s!"- {topic.name}: {topic.title}\n" ++
    (match topic.sections with
     | [] => ""
     | sections => s!"  Sections: {sectionNames sections}\n")
  Json.mkObj [
    ("topics", Json.arr (topics.map fun topic =>
      Json.mkObj [("name", topic.name), ("title", topic.title),
        ("sections", Json.arr (topic.sections.map fun found => (found.name : Json)).toArray)]
      ).toArray),
    ("first_call", firstCall),
    ("text", s!"Topics:\n{String.join lines}\n{firstCallText}")]

/-- The `guide` subcommand, serving the texts in `topics`. -/
def guide (topics : List Topic) : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object ["topic", "section"]
  let named ← (fields.optional "topic").mapM (·.string)
  let part ← (fields.optional "section").mapM (·.string)
  match named, part with
  | none, none => pure (index topics)
  | none, some _ =>
    throw ⟨"no-topic",
      "The field \"section\" names a section of a topic. Give the name of the topic in the " ++
      "field \"topic\"."⟩
  | some name, _ =>
    let some topic := topics.find? (·.name == name)
      | throw ⟨"unknown-topic",
          s!"There is no topic \"{name}\". The topics are: " ++
          s!"{", ".intercalate (topics.map (·.name))}."⟩
    match part with
    | none => pure (Json.mkObj [("topic", topic.name), ("text", topic.text)])
    | some wanted =>
      let sections := topic.sections
      match sections.find? (·.name == wanted) with
      | some found =>
        pure (Json.mkObj [("topic", topic.name), ("section", found.name), ("text", found.text)])
      | none =>
        throw ⟨"unknown-section",
          s!"The topic \"{topic.name}\" has no section \"{wanted}\". " ++
          (if sections.isEmpty then "It has no sections."
           else s!"Its sections are: {sectionNames sections}.")⟩

end Baroco.Command
