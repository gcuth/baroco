import Baroco.Source.Block
import Baroco.Wire.Decode
import Baroco.Wire.Envelope
import Baroco.Wire.Sha256

/-!
# The record of layer L0

The record lists the blocks of one version of a source. `schema/blocks.json`
describes the format.

The decoder does not trust the record for the structure of the source: it
cuts the source again and takes only the paragraph ids from the record. Each
block of the record must be the block that the encoder writes for the block
of the source with this id. A record that has the right form and does not
describe the source is rejected with the code `bad-blocks`.

A paragraph id does not change between the versions of a document, and no id
is used for two paragraphs. So the record also holds the highest id that a
version of the document used up to this version.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Source

/-- One stretch of markup of a block. A link also has the offset of the end of its text. -/
private def markJson (mark : Mark) : Json :=
  Json.mkObj <|
    [("type", (mark.kind.name : Json)), ("start", mark.start), ("end", mark.stop)] ++
    (match mark.kind with
     | .link textEnd => [("text_end", (textEnd : Json))]
     | _ => [])

/-- One block of the record. -/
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

/-- The highest paragraph id of some blocks. For the blocks of a first version, it is the id
of the last block of text. -/
def lastId (parts : List Part) : ParaId :=
  ⟨((textBlocks parts).map (·.id.number)).foldl max 0⟩

/-- The record of layer L0 for a source and its blocks. The stamp is the SHA-256 of the
source. `last` is the highest paragraph id that this version, or a version before it, uses:
a later version does not give this id, or a lower id, to a new paragraph. -/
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

/-- The rejection for a record of layer L0 that has the right form and does not describe the
source. -/
private def badBlocks (message : String) : Rejection := ⟨"bad-blocks", message⟩

/-- The kinds of a block that holds text, by their names on the wire. -/
private def textKinds : List String := ["para", "heading", "item", "quote", "footnote"]

/-- The kinds of a block that holds no text for annotation. -/
private def otherKinds : List String := ["code", "comment", "unsupported"]

/-- The kinds of markup. -/
private def markKinds : List String :=
  ["marker", "emph", "strong", "link", "code", "cite", "note", "math", "comment"]

/-- A list of names for a message: `"a", "b" or "c"`. -/
private def alternatives (names : List String) : String :=
  let quoted := names.map fun name => s!"\"{name}\""
  match quoted.reverse with
  | [] => ""
  | [only] => only
  | last :: before => s!"{", ".intercalate before.reverse} or {last}"

/-- A block of a record before it is compared with the source. -/
private structure Stored where
  /-- The place of the block in the record. -/
  place : Cursor
  /-- The id of the block, if the block holds text. -/
  id : Option ParaId
  /-- The first byte of the block. -/
  start : Nat
  /-- The byte after the last byte of the block. -/
  stop : Nat

/-- Check the form of one stretch of markup of a record. Only a link has the field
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

/-- Read one block of a record, and check its form: the fields that its kind has. -/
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

/-- Give the blocks of the source the ids of the record, and check that the record
describes these blocks. `seen` holds the ids of the earlier blocks. -/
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

/-- The blocks of `source`, with the paragraph ids of the record at `cursor`, and the last
id of the record. -/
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
