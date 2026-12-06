import Baroco.Source.Block
import Baroco.Wire.Decode
import Baroco.Wire.Envelope
import Baroco.Wire.Sha256

/-!
# Layer L0 record

The L0 record lists the blocks of one version of a source. `schema/blocks.json` describes the
format.

The decoder does not trust the record for the structure of the source. It segments the source
again and takes only the paragraph ids from the record. Every block in the record must equal
what the encoder writes for the source block at the same position, given the record's id. A
well-formed record that does not describe the source is rejected with the code `bad-blocks`.

A paragraph keeps its id across the versions of a document, and no id is ever used for two
paragraphs. The record therefore also stores the highest id that any version up to this one
has used.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Source

/-- Encodes one markup span of a block. A link also records where its text ends. -/
private def markJson (mark : Mark) : Json :=
  Json.mkObj <|
    [("type", (mark.kind.name : Json)), ("start", mark.start), ("end", mark.stop)] ++
    (match mark.kind with
     | .link textEnd => [("text_end", (textEnd : Json))]
     | _ => [])

/-- Encodes one block of the record. -/
private def partJson : Part → Json
  | .text block => Json.mkObj <|
      [("kind", (block.kind.name : Json)), ("id", block.id.toString), ("start", block.start),
       ("end", block.stop), ("spans", Json.arr (block.marks.map markJson).toArray)] ++
      (match block.kind with
       | .heading level => [("level", (level : Json))]
       | _ => [])
  | .other block => Json.mkObj <|
      [("kind", (block.kind.name : Json)), ("start", block.start), ("end", block.stop)] ++
      (match block.kind with
       | .unsupported what => [("what", (what : Json))]
       | _ => [])

/-- The highest paragraph id among the blocks. For a first version, this is the id of the last
text block. -/
def lastId (parts : List Part) : ParaId :=
  ⟨((textBlocks parts).map (·.id.number)).foldl max 0⟩

/-- The L0 record for a source and its blocks. The stamp is the SHA-256 of the source. `last`
is the highest paragraph id used by this version or any earlier one: a later version never
gives this id, or a lower one, to a new paragraph. -/
def encodeBlocks (source : List Char) (parts : List Part) (last : ParaId) : Json :=
  Json.mkObj [
    ("schema", schemaId),
    ("sha", sha256Chars source),
    ("last_id", last.toString),
    ("blocks", Json.arr (parts.map partJson).toArray)]

/-- The paragraph id at a cursor. -/
def Cursor.paraId (cursor : Cursor) : Decoded ParaId := do
  let some id := ParaId.parse (← cursor.string)
    | cursor.mustBe "a paragraph id such as \"p01\""
  pure id

/-- Rejection for a well-formed L0 record that does not describe the source. -/
private def badBlocks (message : String) : Rejection := ⟨"bad-blocks", message⟩

/-- Wire names of the block kinds that hold text. -/
private def textKinds : List String := ["para", "heading", "item", "quote", "footnote"]

/-- Wire names of the block kinds that hold no text to annotate. -/
private def otherKinds : List String := ["code", "comment", "unsupported"]

/-- Wire names of the markup kinds. -/
private def markKinds : List String :=
  ["marker", "emph", "strong", "link", "code", "cite", "note", "math", "comment"]

/-- A record block, before it is compared with the source. -/
private structure Stored where
  /-- Position of the block in the record. -/
  place : Cursor
  /-- Paragraph id, if the block holds text. -/
  id : Option ParaId
  /-- Offset of the first byte of the block. -/
  start : Nat
  /-- Offset just past the last byte of the block. -/
  stop : Nat

/-- Checks the shape of one markup span in a record. Only a link has the field
`text_end`. -/
private def storedMark (cursor : Cursor) : Decoded Unit := do
  let kindCursor ← (← cursor.anyObject).required "type"
  let kind ← kindCursor.string
  unless markKinds.contains kind do
    kindCursor.mustBe (alternatives markKinds)
  let fields ← cursor.object (["type", "start", "end"] ++ (if kind == "link" then ["text_end"] else []))
  let _ ← (← fields.required "start").nat
  let _ ← (← fields.required "end").nat
  if kind == "link" then
    let _ ← (← fields.required "text_end").nat

/-- Reads one record block and checks that it has the fields its kind requires. -/
private def stored (cursor : Cursor) : Decoded Stored := do
  let kindCursor ← (← cursor.anyObject).required "kind"
  let kind ← kindCursor.string
  unless (textKinds ++ otherKinds).contains kind do
    kindCursor.mustBe (alternatives (textKinds ++ otherKinds))
  let isText := textKinds.contains kind
  let fields ← cursor.object <|
    ["kind", "start", "end"] ++ (if isText then ["id", "spans"] else []) ++
    (if kind == "heading" then ["level"] else []) ++
    (if kind == "unsupported" then ["what"] else [])
  let id ← if isText then some <$> (← fields.required "id").paraId else pure none
  if isText then
    let _ ← (← (← fields.required "spans").array).mapM storedMark
  if kind == "heading" then
    let _ ← (← fields.required "level").nat
  if kind == "unsupported" then
    let _ ← (← fields.required "what").string
  pure {
    place := cursor
    id
    start := ← (← fields.required "start").nat
    stop := ← (← fields.required "end").nat }

/-- Assigns the record's ids to the blocks of the source and checks that the record describes
those blocks. `seen` holds the ids of the earlier blocks, so that a repeated id is rejected. -/
private def reconcile (seen : List ParaId) : Nat → List Stored → List Part → Decoded (List Part)
  | _, [], _ | _, _, [] => pure []
  | index, record :: records, part :: parts => do
    let path := record.place.path
    unless record.start == part.start && record.stop == part.stop do
      throw <| badBlocks <|
        s!"The field \"{path}\" is at the bytes {record.start} to {record.stop}, and " ++
        s!"block {index} of the source is at the bytes {part.start} to {part.stop}."
    if let some id := record.id then
      if seen.contains id then
        throw <| badBlocks s!"The field \"{path}.id\" repeats the id \"{id}\"."
    let named : Part := match part, record.id with
      | .text block, some id => .text { block with id }
      | other, _ => other
    unless record.place.value == partJson named do
      throw <| badBlocks <|
        s!"The field \"{path}\" does not describe block {index} of the source. " ++
        s!"The block is: {(partJson named).compress}"
    let rest ← reconcile (record.id.toList ++ seen) (index + 1) records parts
    pure (named :: rest)

/-- Decodes the record at `cursor` against `source`. Returns the blocks of the source with the
record's paragraph ids, and the record's last id. -/
def decodeBlocks (source : List Char) (cursor : Cursor) : Decoded (List Part × ParaId) := do
  let fields ← cursor.object ["schema", "sha", "last_id", "blocks"]
  let schema ← fields.required "schema"
  unless (← schema.string) == schemaId do
    schema.mustBe s!"\"{schemaId}\""
  let sha ← fields.required "sha"
  unless (← sha.string) == sha256Chars source do
    throw <| badBlocks <|
      s!"The field \"{sha.path}\" is not the SHA-256 of the source: the record is for " ++
      "another source."
  let lastCursor ← fields.required "last_id"
  let last ← lastCursor.paraId
  let list ← fields.required "blocks"
  let records ← (← list.array).mapM stored
  let parts := layout source
  unless records.length == parts.length do
    throw <| badBlocks <|
      s!"The field \"{list.path}\" has {records.length} " ++
      s!"block{if records.length == 1 then "" else "s"}, and the source has {parts.length}."
  if let some id := (records.filterMap (·.id)).find? (·.number > last.number) then
    throw <| badBlocks <|
      s!"The field \"{lastCursor.path}\" is \"{last}\", and the record has the paragraph " ++
      s!"\"{id}\". The last id is the highest id that a version of the document used."
  pure (← reconcile [] 0 records parts, last)

end Baroco.Wire
