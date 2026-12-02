import Baroco.Source.Block
import Baroco.Wire.Decode
import Baroco.Wire.Envelope
import Baroco.Wire.Sha256

/-!
# The record of layer L0

The record lists the blocks of one version of a source. `schema/blocks.json`
describes the format.

The decoder does not trust the record for the structure of the source: it
cuts the source again and takes only the paragraph ids from the record. A
record that has the right form and does not describe the source is rejected
with the code `bad-blocks`.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Source

/-- One block of the record. -/
private def blockJson (block : Block) : Json :=
  Json.mkObj [
    ("kind", "para"),
    ("id", block.id.toString),
    ("start", block.start),
    ("end", block.stop),
    ("spans", Json.arr #[])]

/-- The record of layer L0 for a source and its blocks. The stamp is the SHA-256 of the
source. -/
def encodeBlocks (source : List Char) (blocks : List Block) : Json :=
  Json.mkObj [
    ("schema", schemaId),
    ("sha", sha256Chars source),
    ("blocks", Json.arr (blocks.map blockJson).toArray)]

/-- The paragraph id at a cursor. -/
def Cursor.paraId (cursor : Cursor) : Decoded ParaId := do
  let some id := ParaId.parse (← cursor.string)
    | cursor.mustBe "a paragraph id such as \"p01\""
  pure id

/-- The rejection for a record of layer L0 that has the right form and does not describe the
source. -/
private def badBlocks (message : String) : Rejection := ⟨"bad-blocks", message⟩

/-- A block of a record before it is compared with the source. -/
private structure Stored where
  /-- The place of the block in the record. -/
  path : String
  /-- The id of the block. -/
  id : ParaId
  /-- The first byte of the block. -/
  start : Nat
  /-- The byte after the last byte of the block. -/
  stop : Nat

/-- Read one block of a record. -/
private def stored (cursor : Cursor) : Decoded Stored := do
  let fields ← cursor.object ["kind", "id", "start", "end", "spans"]
  let kind ← fields.required "kind"
  unless (← kind.string) == "para" do
    kind.mustBe "\"para\""
  let id ← (← fields.required "id").paraId
  let spans ← fields.required "spans"
  unless (← spans.array).isEmpty do
    spans.mustBe "an empty list"
  pure {
    path := cursor.path
    id
    start := ← (← fields.required "start").nat
    stop := ← (← fields.required "end").nat }

/-- Give the blocks of the source the ids of the record, and check that the record
describes these blocks. `seen` holds the ids of the earlier blocks. -/
private def reconcile (seen : List ParaId) : Nat → List Stored → List Block → Decoded (List Block)
  | _, [], _ | _, _, [] => pure []
  | index, record :: records, block :: blocks => do
    unless record.start == block.start && record.stop == block.stop do
      throw <| badBlocks <|
        s!"The field \"{record.path}\" is at the bytes {record.start} to {record.stop}, and " ++
        s!"block {index} of the source is at the bytes {block.start} to {block.stop}."
    if seen.contains record.id then
      throw <| badBlocks s!"The field \"{record.path}.id\" repeats the id \"{record.id}\"."
    let rest ← reconcile (record.id :: seen) (index + 1) records blocks
    pure ({ block with id := record.id } :: rest)

/-- The blocks of `source`, with the paragraph ids of the record at `cursor`. -/
def decodeBlocks (source : List Char) (cursor : Cursor) : Decoded (List Block) := do
  let fields ← cursor.object ["schema", "sha", "blocks"]
  let schema ← fields.required "schema"
  unless (← schema.string) == schemaId do
    schema.mustBe s!"\"{schemaId}\""
  let sha ← fields.required "sha"
  unless (← sha.string) == sha256Chars source do
    throw <| badBlocks <|
      s!"The field \"{sha.path}\" is not the SHA-256 of the source: the record is for " ++
      "another source."
  let list ← fields.required "blocks"
  let records ← (← list.array).mapM stored
  let blocks := segment source
  unless records.length == blocks.length do
    throw <| badBlocks <|
      s!"The field \"{list.path}\" has {records.length} " ++
      s!"block{if records.length == 1 then "" else "s"}, and the source has {blocks.length}."
  reconcile [] 0 records blocks

end Baroco.Wire
