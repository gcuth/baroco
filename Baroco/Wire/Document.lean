import Baroco.Wire.Blocks

/-!
# A version of a document in a request

A subcommand that works on a version of a document gets the source text in
the field `source` and the record of layer L0 in the field `blocks`. The MCP
server reads both from the workspace.
-/

namespace Baroco.Wire

open Baroco.Source

/-- A version of a document: its source and its blocks. -/
structure Document where
  /-- The characters of the source. -/
  source : List Char
  /-- The blocks, with the paragraph ids of the record of layer L0. -/
  parts : List Part
  /-- The highest paragraph id that this version, or a version before it, uses. -/
  lastId : ParaId

/-- The blocks of text of a document. -/
def Document.blocks (document : Document) : List Block := textBlocks document.parts

/-- The fields of a request that hold a version of a document. -/
def documentFields : List String := ["source", "blocks"]

/-- The version of a document in the fields `source` and `blocks` of a request. -/
def Fields.document (fields : Fields) : Decoded Document := do
  let source := (← (← fields.required "source").string).toList
  let (parts, lastId) ← decodeBlocks source (← fields.required "blocks")
  pure { source, parts, lastId }

/--
The blocks of the paragraphs that the list at a cursor names, in the order of
the list: one paragraph at least, each only once, and each a paragraph of the
document.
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
  ids.mapM fun id =>
    match document.blocks.find? (·.id == id) with
    | some block => pure block
    | none => throw ⟨"unknown-paragraph",
        s!"There is no paragraph \"{id}\". The paragraphs are: " ++
        s!"{", ".intercalate (document.blocks.map (·.id.toString))}."⟩

end Baroco.Wire
