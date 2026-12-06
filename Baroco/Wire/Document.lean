import Baroco.Wire.Blocks

/-!
# Document version in a request

A subcommand that works on a version of a document receives the source text in the field
`source` and the L0 record in the field `blocks`. The MCP server reads both from the
workspace.
-/

namespace Baroco.Wire

open Baroco.Source

/-- A version of a document: its source and its blocks. -/
structure Document where
  /-- The characters of the source. -/
  source : List Char
  /-- The blocks, with the paragraph ids from the L0 record. -/
  parts : List Part
  /-- The highest paragraph id used by this version or any earlier one. -/
  lastId : ParaId

/-- The text blocks of the document. -/
def Document.blocks (document : Document) : List Block := textBlocks document.parts

/-- The request fields that hold a document version. -/
def documentFields : List String := ["source", "blocks"]

/-- Decodes the document version in the request fields `source` and `blocks`. -/
def Fields.document (fields : Fields) : Decoded Document := do
  let source := (← (← fields.required "source").string).toList
  let (parts, lastId) ← decodeBlocks source (← fields.required "blocks")
  pure { source, parts, lastId }

/-- The block of paragraph `id`, which must be a paragraph of the document. -/
def Document.block (document : Document) (id : ParaId) : Decoded Block :=
  match document.blocks.find? (·.id == id) with
  | some block => pure block
  | none => throw ⟨"unknown-paragraph",
      s!"There is no paragraph \"{id}\". The paragraphs are: " ++
      s!"{", ".intercalate (document.blocks.map (·.id.toString))}."⟩

/-- The block of the paragraph named by the id at a cursor. -/
def Cursor.paragraph (cursor : Cursor) (document : Document) : Decoded Block := do
  document.block (← cursor.paraId)

/--
The blocks of the paragraphs named by the list at a cursor, in list order. The list must name
at least one paragraph and none twice, and every one must be a paragraph of the document.
-/
def Cursor.paragraphs (cursor : Cursor) (document : Document) : Decoded (List Block) := do
  let cursors ← cursor.array
  if cursors.isEmpty then
    throw <| badRequest s!"The field \"{cursor.path}\" must name one paragraph at least."
  let ids ← cursors.mapM (·.paraId)
  for (path, index) in (cursors.map (·.path)).zipIdx do
    if let some id := ids[index]? then
      if (ids.take index).contains id then
        throw <| badRequest s!"The field \"{path}\" repeats the paragraph \"{id}\"."
  ids.mapM document.block

end Baroco.Wire
