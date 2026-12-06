import Baroco.Doc
import Baroco.Syntax.Attach
import Baroco.Syntax.Wf
import Baroco.Wire.Conllu
import Baroco.Wire.Document
import Baroco.Wire.Reader

/-!
# Syntax annotations of a version

The workspace stores each reader's annotation of a paragraph as a CoNLL-U file. A subcommand
that needs the annotations of a version receives them in the request field `syntax`: for each
reader, the CoNLL-U text of each annotated paragraph. The MCP server reads these files from
the workspace.

The files carry no stamp. Instead, an annotation repeats every word of its paragraph, so
validation tells whether a stored annotation still fits the words the paragraph has now. If it
does, the annotation is current and its rows can take part in checks. If it does not, the
annotation is stale: it was made for other words, or someone edited the file.

A paragraph with no words (one that is a single code span, for example) has no annotation,
and a file for such a paragraph is ignored.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Source
open Baroco.Syntax

/-- One reader's annotation of one paragraph, as the workspace stores it. -/
structure Annotation where
  /-- Name of the reader. -/
  reader : String
  /-- Paragraph the annotation is for. -/
  para : ParaId
  /-- The CoNLL-U text. -/
  text : String

/-- A current annotation: a stored annotation that validates against the words of its
block. -/
structure Current where
  /-- Name of the reader. -/
  reader : String
  /-- Block of the annotated paragraph. -/
  block : Block
  /-- Sentences as parsed from the CoNLL-U text. -/
  sentences : List RawSentence
  /-- The typed rows. -/
  rows : List Row
  /-- Warnings and notes that validation reported. -/
  remarks : List Report.Finding

/-- Validates the annotation against the words of `block` and returns it as a current
annotation if it passes. Warnings and notes do not make it fail. -/
def Annotation.current (annotation : Annotation) (block : Block) : Option Current :=
  match readConllu annotation.text with
  | .ok sentences =>
    let result := validate block annotation.reader sentences
    result.rows.map fun rows =>
      { reader := annotation.reader, block, sentences, rows, remarks := result.findings }
  | .error _ => none

/-- Workspace record of an annotation. The MCP server writes the text to the file for the
reader and the paragraph. -/
def Annotation.toJson (annotation : Annotation) : Json :=
  Json.mkObj [("reader", annotation.reader), ("para", annotation.para.toString),
    ("conllu", annotation.text)]

/-- Pairs each annotation of `blocks` with its block, ordered by reader name and then by block
order. Annotations of paragraphs that are not among `blocks`, or of blocks with no words, are
dropped. -/
def annotationsFor (blocks : List Block) (annotations : List Annotation) :
    List (Annotation × Block) :=
  let readers := ((annotations.map (·.reader)).eraseDups).mergeSort fun first second =>
    first ≤ second
  readers.flatMap fun reader => (blocks.filter (!·.words.isEmpty)).filterMap fun block =>
    (annotations.find? fun annotation =>
      annotation.reader == reader && annotation.para == block.id).map (·, block)

/-- The annotations of `blocks` that are current, ordered as in `annotationsFor`: by reader
name, then by block. -/
def currentAnnotations (blocks : List Block) (annotations : List Annotation) : List Current :=
  (annotationsFor blocks annotations).filterMap fun (annotation, block) =>
    annotation.current block

/-- The parse of each current annotation, keyed by paragraph. The annotations are ordered by
reader name, so the first parse of a paragraph comes from the annotation in force for it. -/
def parsesOf (layer : List Current) : List (ParaId × Parse) :=
  layer.map fun current => (current.block.id, { reader := current.reader, rows := current.rows })

/-- The `DIFF-ATTACH` findings of the current annotations: for every block with at least two,
the words that the annotation in force and another annotation attach to different heads.
Findings are ordered by the other reader, then by block. -/
def attachments (layer : List Current) : List Report.Finding :=
  layer.flatMap fun other =>
    match layer.find? (·.block.id == other.block.id) with
    | some first =>
      if first.reader == other.reader then []
      else Syntax.attachFindings first.block first.reader first.rows other.reader other.rows
    | none => []

/-- The annotation in force for each block that has a current annotation, as the block id and
the reader name, in text order. `layer` is ordered by reader name, so the annotation in force
for a block is the first one for it. -/
def inForce (blocks : List Block) (layer : List Current) : List (ParaId × String) :=
  blocks.filterMap fun block =>
    (layer.find? (·.block.id == block.id)).map fun current => (block.id, current.reader)

/-- Renders annotations as text, listing each reader's paragraphs in reader-name order, as in
`s1 for p01, p02; s2 for p03`. Each pair is a paragraph and a reader name. -/
def byReader (pairs : List (ParaId × String)) : String :=
  let readers := ((pairs.map (·.2)).eraseDups).mergeSort fun first second => first ≤ second
  "; ".intercalate <| readers.map fun reader =>
    let ids := (pairs.filter (·.2 == reader)).map (·.1.toString)
    s!"{reader} for {", ".intercalate ids}"

/-- The text line that lists the annotations in force, grouped by reader in name order. There
is no line if no paragraph has an annotation in force. -/
def inForceLines (pairs : List (ParaId × String)) : List String :=
  if pairs.isEmpty then [] else [s!"Syntax in force: {byReader pairs}."]

/-- The annotation in force for each paragraph that has one, as response JSON. -/
def inForceJson (pairs : List (ParaId × String)) : Json :=
  Json.arr (pairs.map fun (para, reader) =>
    Json.mkObj [("para", para.toString), ("reader", reader)]).toArray

/-- Decodes one reader's annotations from an object that maps paragraph ids to CoNLL-U texts.
Every id must name a paragraph of the document. -/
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

/-- The annotations in the request field `syntax`, ordered as `annotationsFor` orders them for
the blocks of the document. A request without the field has no annotations. Every annotation
must be for a paragraph of the document. -/
def Fields.annotations (fields : Fields) (document : Document) : Decoded (List Annotation) :=
  match fields.optional "syntax" with
  | none => pure []
  | some cursor => do
    let found ← (← cursor.readerValues).mapM fun (reader, texts) =>
      readerAnnotations document reader texts
    pure ((annotationsFor document.blocks found.flatten).map (·.1))

end Baroco.Wire
