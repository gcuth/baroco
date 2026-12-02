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
  blocks : List Block

/-- The fields of a request that hold a version of a document. -/
def documentFields : List String := ["source", "blocks"]

/-- The version of a document in the fields `source` and `blocks` of a request. -/
def Fields.document (fields : Fields) : Decoded Document := do
  let source := (← (← fields.required "source").string).toList
  let blocks ← decodeBlocks source (← fields.required "blocks")
  pure { source, blocks }

end Baroco.Wire
