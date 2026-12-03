import Baroco.Wire.Decode

/-!
# The subcommand `guide`

`guide` serves the usage text and the protocol texts of `kit/`. The executable
supplies the texts, so this module reads no file.

A text has sections: a section starts at a heading of the second level, and it
ends before the next such heading. A request can name one section of a topic.
A role then reads the part of a text that it needs, and not each part.
-/

namespace Baroco.Command

open Lean (Json)

/-- One section of a text. -/
structure Section where
  /-- The name: the text of the heading. -/
  name : String
  /-- The lines of the section, with the heading first. -/
  lines : List String

/-- The text of a section: its lines, without the empty lines at its end. -/
def Section.text (found : Section) : String :=
  String.join ((found.lines.reverse.dropWhile (·.isEmpty)).reverse.map (· ++ "\n"))

/-- The mark that starts the heading of a section. -/
def sectionMark : String := "## "

/-- The mark that starts and ends a fenced block. A line of such a block is no heading. -/
def fenceMark : String := "```"

/-- The sections of some lines. `fenced` says that the lines start in a fenced block, and
`found` has the sections before the lines, the last one first, each with its lines in
reverse order. -/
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

/-- The sections of a topic, in the order of its text. The lines before the first heading
of the second level are in no section. -/
def Topic.sections (topic : Topic) : List Section :=
  sectionsFrom false [] (topic.text.splitOn "\n")

/-- The call that a session makes first. -/
def firstCall : Json :=
  Json.mkObj [("tool", "doc_open"), ("arguments", Json.mkObj [])]

/-- The first call, in words, and the way to one section of a topic. -/
def firstCallText : String :=
  "First call: doc_open with the text of the draft, or with the path of its file. " ++
  "The topic \"usage\" describes each tool. For one section of a topic, give the topic and " ++
  "the name of the section."

/-- The names of some sections, as text. -/
private def sectionNames (sections : List Section) : String :=
  "; ".intercalate (sections.map (·.name))

/-- The response to a request with no topic: the topics, each with its sections, and the
first call. -/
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

/-- The subcommand `guide` for the texts `topics`. -/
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
