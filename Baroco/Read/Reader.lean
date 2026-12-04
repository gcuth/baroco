/-!
# The record of a reader

A reader is a named producer of layers: a model session, a parser or a
person. The caller declares the role of a reader, its independence, and what
it was shown (the specification, section 9.1). The server records these
declarations and prints them in each report. It cannot check them.

A reader with the independence `fresh` is a new context that saw only a blind
packet. A packet holds the text, the word tables and, at the level `syntax`,
the rows of the syntax annotations. So a record that says `fresh` and names
something else, such as the intent sheet, does not keep its own promise.
-/

namespace Baroco.Read

/-- The name of the intent sheet as a side of a comparison. No reader has this name. -/
def sheetName : String := "intent"

/-- The role of a reader. -/
inductive Role where
  /-- The reader gives syntax annotations. The name on the wire is `syntax`. -/
  | annotator
  /-- The reader sees only a blind packet and answers the obligations. -/
  | blind
  /-- The reader is the drafting session, on the side of the author. -/
  | author
  /-- The reader works on the forms of the propositions of a reading: the reader writes
  them, or reviews those of another reader. -/
  | formaliser
  /-- The reader is a statistical parser. -/
  | parser
  /-- The reader is a person. -/
  | human
  deriving DecidableEq, Repr

namespace Role

/-- Each role, in the order of the specification. -/
def all : List Role := [.annotator, .blind, .author, .formaliser, .parser, .human]

/-- The name of a role on the wire. -/
def name : Role → String
  | .annotator => "syntax"
  | .blind => "blind"
  | .author => "author"
  | .formaliser => "formaliser"
  | .parser => "parser"
  | .human => "human"

/-- The role with the name `name`. -/
def parse (name : String) : Option Role := all.find? (·.name == name)

end Role

/-- How independent a reader is of the drafting session. -/
inductive Independence where
  /-- A new context that saw only a blind packet. -/
  | fresh
  /-- The drafting session, or a context that shares what it knows. -/
  | shared
  /-- A tool, such as a parser. -/
  | tool
  deriving DecidableEq, Repr

namespace Independence

/-- Each kind of independence. -/
def all : List Independence := [.fresh, .shared, .tool]

/-- The name of a kind of independence on the wire. -/
def name : Independence → String
  | .fresh => "fresh"
  | .shared => "shared"
  | .tool => "tool"

/-- The kind of independence with the name `name`. -/
def parse (name : String) : Option Independence := all.find? (·.name == name)

end Independence

/-- Something that a reader was shown. -/
inductive Seen where
  /-- The text of the paragraphs. -/
  | text
  /-- The word tables. -/
  | words
  /-- The rows of the syntax annotations. The name on the wire is `syntax`. -/
  | rows
  /-- The intent sheet of the author. -/
  | intent
  /-- The reading of another reader. -/
  | readings
  /-- The findings of the checks. -/
  | findings
  /-- An earlier version of the document. -/
  | versions
  /-- A file of the author: a draft, notes, or the workspace. -/
  | files
  deriving DecidableEq, Repr

namespace Seen

/-- Each thing that a reader can have seen. The first three are what a blind packet holds. -/
def all : List Seen := [.text, .words, .rows, .intent, .readings, .findings, .versions, .files]

/-- The name on the wire. -/
def name : Seen → String
  | .text => "text"
  | .words => "words"
  | .rows => "syntax"
  | .intent => "intent"
  | .readings => "readings"
  | .findings => "findings"
  | .versions => "versions"
  | .files => "files"

/-- The thing with the name `name`. -/
def parse (name : String) : Option Seen := all.find? (·.name == name)

/-- Can a blind packet hold it? -/
def inPacket : Seen → Bool
  | .text | .words | .rows => true
  | .intent | .readings | .findings | .versions | .files => false

end Seen

/-- The record of a reader. -/
structure Reader where
  /-- The name of the reader, such as `b1`. -/
  id : String
  /-- The role. -/
  role : Role
  /-- The independence that the caller declares. -/
  independence : Independence
  /-- What the reader was shown. -/
  saw : List Seen
  deriving DecidableEq, Repr

/-- Does the record keep the promise of its independence? A reader with the independence
`fresh` saw only what a blind packet holds. -/
def Reader.keepsFresh (reader : Reader) : Bool :=
  reader.independence != .fresh || reader.saw.all (·.inPacket)

end Baroco.Read
