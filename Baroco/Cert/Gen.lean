import Baroco.Cert.Tie

/-!
# The certificate file of a document

A certificate is a Lean file that the executable writes for a version of a
document and for the reading of one reader (the specification, section 16).
Lean checks the file. This module writes the first parts of the file: the
literals, and the `#guard` lines that tie each literal to its file.

A literal is a definition whose value is data: the source, its blocks, the
words, the lexicon, the syntax annotations in force, the obligations and the
reading. The reading has its argument map and its forms. The file states
each later item about these literals.

The value of a literal is the printed form of the data (the instance `Repr`
of its type), on one line. A text of a client is in the file only as a string
literal or as a character literal of this printed form, so the file has no
Lean code of a client.

A value has no line break, because Lean reads the columns of a structure
that has more than one line: each field must start at the column of the first
field or after it. The printed form of a structure in an argument of a
constructor, such as `some { ... }`, does not keep this rule when it has more
than one line.

A `#guard` line reads a file of the workspace by its path from the directory
of the certificate file, `cert/` in the directory of the version (the
specification, section 6.5). The documents of the lexicon are not files of
the version: the MCP server writes the documents that it sent to the
directory `cert/lexicon/`.
-/

namespace Baroco.Cert

open Baroco.Source
open Std (Format)

/-- A literal of a certificate file: a definition whose value is data. -/
structure Literal where
  /-- The name of the definition. -/
  name : String
  /-- The type of the definition, as Lean text. -/
  type : String
  /-- What the literal holds: the text of its documentation comment. -/
  says : String
  /-- The value, as Lean text. -/
  value : Format

/-- The text of a value on one line. The width is larger than each value, so the printer
puts a space at each place where it can break a line. -/
def flat (value : Format) : String := (Format.group value).pretty (width := 2 ^ 62)

/-- The text of a literal: its documentation comment, and its definition with the value on
one line. -/
def Literal.text (literal : Literal) : String :=
  s!"/-- {literal.says} -/\ndef {literal.name} : {literal.type} :=\n  {flat literal.value}\n"

/-- The literals of a certificate, in the order of the file. -/
def literals (subject : Subject) : List Literal :=
  [{ name := "source"
     type := "List Char"
     says := "The characters of the source."
     value := repr subject.source },
   { name := "parts"
     type := "List Baroco.Source.Part"
     says := "The blocks of the source, with their paragraph ids."
     value := repr subject.parts },
   { name := "words"
     type := "List (Baroco.Source.ParaId × List Baroco.Source.Word)"
     says := "The words of each block of text."
     value := repr (wordsOf subject.blocks) },
   { name := "lexicon"
     type := "Baroco.Lexicon"
     says := "The lexicon."
     value := repr subject.lexicon },
   { name := "annotations"
     type := "List Baroco.Cert.Annotated"
     says := "The syntax annotation in force for each paragraph that has one: the " ++
             "paragraph, the reader and the sentences of the file."
     value := repr subject.annotations },
   { name := "parses"
     type := "List (Baroco.Source.ParaId × Baroco.Parse)"
     says := "The typed rows of each annotation."
     value := repr subject.parses },
   { name := "obligations"
     type := "Baroco.Oblig.Asked"
     says := "The obligations of the document."
     value := repr (Oblig.asked subject.doc) },
   { name := "reading"
     type := "Baroco.Read.Reading"
     says := "The reading, with its argument map and its forms."
     value := repr subject.reading }]

/-- The Lean text of the file with the path `path` from the directory of the certificate
file. -/
def included (path : String) : String := s!"include_str {repr path}"

/-- The Lean text of a list of files. -/
def includedAll (paths : List String) : String :=
  s!"[{", ".intercalate (paths.map included)}]"

/-- The `#guard` lines of a certificate, in the order of the literals that they tie. The
literals `parses` and `obligations` have no file: they come from the other literals. -/
def guards (subject : Subject) : List String :=
  let words := subject.blocks.map fun block => s!"../{block.id}.words.json"
  let lexicon := subject.documents.map fun name => s!"lexicon/{name}.json"
  let rows := subject.annotations.map fun (para, reader, _) =>
    s!"../syntax/{reader}/{para}.conllu"
  [s!"#guard {``isSource} ({included "../source.md"}) source",
   s!"#guard {``areBlocks} ({included "../blocks.json"}) source parts",
   s!"#guard {``areWords} {includedAll words} parts words",
   s!"#guard {``isLexicon} {includedAll lexicon} lexicon",
   s!"#guard {``areAnnotations} {includedAll rows} annotations",
   s!"#guard {``isReading} ({included s!"../readings/{subject.reading.reader.id}/reading.json"}) " ++
     "parts reading"]

/-- The name of the namespace of a certificate file. -/
def space : String := "Certificate"

/-- The first lines of a certificate file. -/
def header : String :=
  "import Baroco\n\n" ++
  "/-!\n# Certificate\n\n" ++
  "The executable `baroco` wrote this file for a version of a document and for the reading\n" ++
  "of one reader. Each definition is data of the workspace, and a `#guard` line ties it to\n" ++
  "its file. Do not change the file: write it again with `certify`.\n-/\n\n" ++
  s!"namespace {space}\n"

/-- The text of the certificate file of a subject. -/
def file (subject : Subject) : String :=
  "\n".intercalate (header :: (literals subject).map (·.text)) ++ "\n" ++
  "\n".intercalate (guards subject) ++ s!"\n\nend {space}\n"

end Baroco.Cert
