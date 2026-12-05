import Baroco.Oblig.Gen
import Baroco.Syntax.Wf

/-!
# The certificate file of a document

A certificate is a Lean file that the executable writes for a version of a
document and for the reading of one reader (the specification, section 16).
Lean checks the file. This module writes the first part of the file: the
literals.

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
-/

namespace Baroco.Cert

open Baroco.Source
open Std (Format)

/-- The syntax annotation in force for a paragraph: the paragraph, the name of its reader
and the sentences of the annotation, as its file has them. -/
abbrev Annotated : Type := ParaId × String × List Syntax.RawSentence

/-- What a certificate is about: a version of a document as the checks read it, and the
reading of one reader. -/
structure Subject where
  /-- The characters of the source. -/
  source : List Char
  /-- The blocks of the source, with their paragraph ids. -/
  parts : List Part
  /-- The lexicon. -/
  lexicon : Lexicon
  /-- The syntax annotation in force for each paragraph that has one, in text order. -/
  annotations : List Annotated
  /-- The reading. -/
  reading : Read.Reading

/-- The typed rows of each annotation that is a correct annotation of the words of its
block. -/
def parsesOf (blocks : List Block) (annotations : List Annotated) : List (ParaId × Parse) :=
  annotations.filterMap fun (para, reader, sentences) => do
    let block ← blocks.find? (·.id == para)
    let rows ← (Syntax.validate block reader sentences).rows
    pure (para, { reader, rows })

/-- The words of each block of text. -/
def wordsOf (blocks : List Block) : List (ParaId × List Word) :=
  blocks.map fun block => (block.id, block.words)

namespace Subject

/-- The blocks of text of the subject. -/
def blocks (subject : Subject) : List Block := textBlocks subject.parts

/-- The typed rows of the annotations of the subject. -/
def parses (subject : Subject) : List (ParaId × Parse) :=
  parsesOf subject.blocks subject.annotations

/-- The document of the subject, as each check reads it. -/
def doc (subject : Subject) : Doc := Doc.of subject.blocks subject.lexicon subject.parses

end Subject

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

/-- The name of the namespace of a certificate file. -/
def space : String := "Certificate"

/-- The first lines of a certificate file. -/
def header : String :=
  "import Baroco\n\n" ++
  "/-!\n# Certificate\n\n" ++
  "The executable `baroco` wrote this file for a version of a document and for the reading\n" ++
  "of one reader. Each definition is data of the workspace. Do not change the file: write it\n" ++
  "again with `certify`.\n-/\n\n" ++
  s!"namespace {space}\n"

/-- The text of the certificate file of a subject. -/
def file (subject : Subject) : String :=
  "\n".intercalate (header :: (literals subject).map (·.text)) ++ s!"\nend {space}\n"

end Baroco.Cert
