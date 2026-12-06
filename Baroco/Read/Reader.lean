/-!
# Reader records

A reader is a named producer of layers: a model session, a parser or a
person. The caller declares each reader's role, its independence, and what it
was shown. The server records these declarations and prints them in every
report, but it cannot verify them.

A `fresh` reader is a new context that saw only a blind packet. A packet holds
the text, the word tables and, at level `syntax`, the rows of the syntax
annotations. A record that declares `fresh` but lists anything else, such as
the intent sheet, therefore breaks its own promise.
-/

namespace Baroco.Read

/-- Name of the intent sheet when it is one side of a comparison. No reader has this
name. -/
def sheetName : String := "intent"

/-- The role of a reader. -/
inductive Role where
  /-- Writes syntax annotations. The wire name is `syntax`. -/
  | annotator
  /-- Sees only a blind packet and answers the obligations. -/
  | blind
  /-- The drafting session, working for the author. -/
  | author
  /-- Works on the forms of a reading's propositions: writes them, or reviews another
  reader's. -/
  | formaliser
  /-- A statistical parser. -/
  | parser
  /-- A person. -/
  | human
  deriving DecidableEq, Repr

namespace Role

/-- Every role. -/
def all : List Role := [.annotator, .blind, .author, .formaliser, .parser, .human]

/-- Wire name of a role. -/
def name : Role → String
  | .annotator => "syntax"
  | .blind => "blind"
  | .author => "author"
  | .formaliser => "formaliser"
  | .parser => "parser"
  | .human => "human"

/-- Parses a wire name into a role. -/
def parse (name : String) : Option Role := all.find? (·.name == name)

end Role

/-- How independent a reader is of the drafting session. -/
inductive Independence where
  /-- A new context that saw only a blind packet. -/
  | fresh
  /-- The drafting session, or a context that shares its knowledge. -/
  | shared
  /-- A tool, such as a parser. -/
  | tool
  deriving DecidableEq, Repr

namespace Independence

/-- Every kind of independence. -/
def all : List Independence := [.fresh, .shared, .tool]

/-- Wire name of a kind of independence. -/
def name : Independence → String
  | .fresh => "fresh"
  | .shared => "shared"
  | .tool => "tool"

/-- Parses a wire name into a kind of independence. -/
def parse (name : String) : Option Independence := all.find? (·.name == name)

end Independence

/-- Something that a reader was shown. -/
inductive Seen where
  /-- The text of the paragraphs. -/
  | text
  /-- The word tables. -/
  | words
  /-- The rows of the syntax annotations. The wire name is `syntax`. -/
  | rows
  /-- The author's intent sheet. -/
  | intent
  /-- Another reader's reading. -/
  | readings
  /-- The findings of the checks. -/
  | findings
  /-- An earlier version of the document. -/
  | versions
  /-- One of the author's files: a draft, notes, or the workspace. -/
  | files
  deriving DecidableEq, Repr

namespace Seen

/-- Everything a reader can have seen. The first three are what a blind packet holds. -/
def all : List Seen := [.text, .words, .rows, .intent, .readings, .findings, .versions, .files]

/-- Wire name. -/
def name : Seen → String
  | .text => "text"
  | .words => "words"
  | .rows => "syntax"
  | .intent => "intent"
  | .readings => "readings"
  | .findings => "findings"
  | .versions => "versions"
  | .files => "files"

/-- Parses a wire name. -/
def parse (name : String) : Option Seen := all.find? (·.name == name)

/-- Whether a blind packet can hold it. -/
def inPacket : Seen → Bool
  | .text | .words | .rows => true
  | .intent | .readings | .findings | .versions | .files => false

end Seen

/-- The record of a reader. -/
structure Reader where
  /-- Name of the reader, such as `b1`. -/
  id : String
  /-- The role. -/
  role : Role
  /-- The independence that the caller declares. -/
  independence : Independence
  /-- What the reader was shown. -/
  saw : List Seen
  deriving DecidableEq, Repr

/-- Whether the record keeps the promise of its independence: a `fresh` reader saw only what
a blind packet holds. -/
def Reader.keepsFresh (reader : Reader) : Bool :=
  reader.independence != .fresh || reader.saw.all (·.inPacket)

end Baroco.Read
