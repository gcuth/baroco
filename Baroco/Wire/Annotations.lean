import Baroco.Doc
import Baroco.Syntax.Attach
import Baroco.Syntax.Wf
import Baroco.Wire.Conllu
import Baroco.Wire.Document
import Baroco.Wire.Reader

/-!
# The syntax annotations of a version

The workspace keeps the annotation of a paragraph by a reader as a file of
CoNLL-U text. A subcommand that reads the annotations of a version gets them
in the field `syntax` of the request: for each reader, the text of the
annotation of each paragraph. The MCP server reads the files from the
workspace.

A file has no stamp. An annotation repeats each word of its paragraph, so the
validation says whether a stored annotation is a correct annotation of the
words that the paragraph has now. If it is, the annotation is current, and
its rows can take part in a check. If it is not, the annotation is stale: it
is the annotation of other words, or a person changed the file.

A paragraph with no word, such as a paragraph that is one code span, has no
annotation. A file for such a paragraph is not read.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Source
open Baroco.Syntax

/-- The annotation of a paragraph by a reader, as the workspace keeps it. -/
structure Annotation where
  /-- The name of the reader. -/
  reader : String
  /-- The paragraph. -/
  para : ParaId
  /-- The CoNLL-U text. -/
  text : String

/-- A current annotation: a stored annotation that is a correct annotation of the words of
its block. -/
structure Current where
  /-- The name of the reader. -/
  reader : String
  /-- The block of the paragraph. -/
  block : Block
  /-- The sentences of the annotation, as its text has them. -/
  sentences : List RawSentence
  /-- The typed rows. -/
  rows : List Row
  /-- The warnings and the notes of the validation. -/
  remarks : List Report.Finding

/-- The annotation as a current annotation of the block `block`, if it is a correct
annotation of the words of the block. An annotation with a warning or a note is one. -/
def Annotation.current (annotation : Annotation) (block : Block) : Option Current :=
  match readConllu annotation.text with
  | .ok sentences =>
    let result := validate block annotation.reader sentences
    result.rows.map fun rows =>
      { reader := annotation.reader, block, sentences, rows, remarks := result.findings }
  | .error _ => none

/-- The record of an annotation for the workspace: the MCP server writes the text to the file
of the reader and the paragraph. -/
def Annotation.toJson (annotation : Annotation) : Json :=
  Json.mkObj [("reader", annotation.reader), ("para", annotation.para.toString),
    ("conllu", annotation.text)]

/-- The annotations of the blocks `blocks`, each with its block: for each reader in the
order of the names, the annotation of each block in the order of the blocks. An annotation
of a paragraph that is not one of the blocks is not in the result. A block with no word has
no annotation, so an annotation of such a block is not in the result. -/
def annotationsFor (blocks : List Block) (annotations : List Annotation) :
    List (Annotation × Block) :=
  let readers := ((annotations.map (·.reader)).eraseDups).mergeSort fun first second =>
    first ≤ second
  readers.flatMap fun reader => (blocks.filter (!·.words.isEmpty)).filterMap fun block =>
    (annotations.find? fun annotation =>
      annotation.reader == reader && annotation.para == block.id).map (·, block)

/-- The current annotations among the annotations of the blocks `blocks`, in the order of
`annotationsFor`: by the name of the reader, and then by the block. -/
def currentAnnotations (blocks : List Block) (annotations : List Annotation) : List Current :=
  (annotationsFor blocks annotations).filterMap fun (annotation, block) =>
    annotation.current block

/-- The parse of each current annotation, by its paragraph. The annotations are in the order
of the names of their readers, so the first parse of a paragraph is the annotation in force
for it. -/
def parsesOf (layer : List Current) : List (ParaId × Parse) :=
  layer.map fun current => (current.block.id, { reader := current.reader, rows := current.rows })

/-- The findings of `DIFF-ATTACH` of the current annotations `layer`: for each block with
two current annotations or more, the words to which the annotation in force and one of the
other annotations give two heads. The findings are in the order of the other readers, and
then of the blocks. -/
def attachments (layer : List Current) : List Report.Finding :=
  layer.flatMap fun other =>
    match layer.find? (·.block.id == other.block.id) with
    | some first =>
      if first.reader == other.reader then []
      else Syntax.attachFindings first.block first.reader first.rows other.reader other.rows
    | none => []

/-- The annotation in force for each block that has a current annotation: the block and the
name of the reader, in text order. The current annotations `layer` are in the order of the
names of their readers, so the annotation in force for a block is the first one for it. -/
def inForce (blocks : List Block) (layer : List Current) : List (ParaId × String) :=
  blocks.filterMap fun block =>
    (layer.find? (·.block.id == block.id)).map fun current => (block.id, current.reader)

/-- Some annotations as text: for each reader, in the order of the names, the paragraphs, as
in `s1 for p01, p02; s2 for p03`. An annotation is a paragraph and the name of a reader. -/
def byReader (pairs : List (ParaId × String)) : String :=
  let readers := ((pairs.map (·.2)).eraseDups).mergeSort fun first second => first ≤ second
  "; ".intercalate <| readers.map fun reader =>
    let ids := (pairs.filter (·.2 == reader)).map (·.1.toString)
    s!"{reader} for {", ".intercalate ids}"

/-- The line of text about the annotations in force: for each reader, in the order of the
names, the paragraphs. There is no line if no paragraph has an annotation in force. -/
def inForceLines (pairs : List (ParaId × String)) : List String :=
  if pairs.isEmpty then [] else [s!"Syntax in force: {byReader pairs}."]

/-- The annotation in force for each paragraph that has one, as a response has it. -/
def inForceJson (pairs : List (ParaId × String)) : Json :=
  Json.arr (pairs.map fun (para, reader) =>
    Json.mkObj [("para", para.toString), ("reader", reader)]).toArray

/-- The annotations of one reader: the object at a cursor has the text of the annotation of
each paragraph, by the id of the paragraph. -/
private def readerAnnotations (document : Document) (reader : String) (cursor : Cursor) :
    Decoded (List Annotation) := do
  let texts ← cursor.anyObject
  texts.fields.toList.mapM fun (name, _) => do
    let text ← texts.required name
    let some para := ParaId.parse name
      | throw <| badRequest <|
          s!"The field \"{cursor.path}\" has the name \"{name}\", which is not a paragraph " ++
          "id such as \"p01\"."
    unless document.blocks.any (·.id == para) do
      throw ⟨"unknown-paragraph",
        s!"The annotation \"{text.path}\" is for the paragraph \"{para}\", and the version " ++
        s!"has no such paragraph. The paragraphs are: " ++
        s!"{", ".intercalate (document.blocks.map (·.id.toString))}."⟩
    pure { reader, para, text := ← text.string }

/-- The annotations in the field `syntax` of a request, in the order of `annotationsFor` for
the blocks of the document. A request with no such field has no annotation. Each annotation
must be for a paragraph of the document. -/
def Fields.annotations (fields : Fields) (document : Document) : Decoded (List Annotation) :=
  match fields.optional "syntax" with
  | none => pure []
  | some cursor => do
    let found ← (← cursor.readerValues).mapM fun (reader, texts) =>
      readerAnnotations document reader texts
    pure ((annotationsFor document.blocks found.flatten).map (·.1))

end Baroco.Wire
