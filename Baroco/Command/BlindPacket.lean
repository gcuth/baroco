import Baroco.Oblig.Gen
import Baroco.Read.Packet
import Baroco.Read.Stored
import Baroco.Wire.Annotations
import Baroco.Wire.Lexicon
import Baroco.Wire.Oblig
import Baroco.Wire.Reading
import Baroco.Wire.Words

/-!
# The `blind_packet` subcommand

`blind_packet` returns what a blind reader may see of one version of a document, and nothing
else: the protocol text, the paragraphs the reader is to read and the text before them, the
word tables and obligations of those paragraphs and, at level `syntax`, the rows of the syntax
annotations in force.

The packet never contains the intent sheet, another reading, a finding, an earlier version or a
file path. The request has no field for any of them, and a request with an unknown field is
rejected. The `readers` field carries the records of the version's readers without their
readings, because a new reader needs a name that is not already taken. Paragraph text in the
packet contains no HTML comments, since an author writes those for the author. Annotation rows
are rewritten from what the checks read, so comments left by the annotating reader do not reach
the packet either.

A request without a `reader` field comes from a new reader. The response gives the reader a
name and a record, and its packet starts at the beginning of the document. The response also
contains an empty reading in the `reading` field for the workspace to store, so that from then
on the name belongs to a reader of the version. A request that names a reader in `reader` gets
the next packet for that reader: it starts at the first paragraph the request names, and the
workspace does not change.

The packet itself is the response's `text`, written for the reader. The other fields name the
reader, the level and the paragraphs.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source
open Baroco.Oblig
open Baroco.Read

/-- Paragraph ids as text: `p01, p02`. -/
private def idsText (ids : List ParaId) : String := ", ".intercalate (ids.map (·.toString))

/-- Paragraph ids as a JSON array of strings, as the response carries them. -/
private def idsJson (ids : List ParaId) : Json :=
  Json.arr (ids.map fun id => (id.toString : Json)).toArray

/-- Opening lines of a packet: the reader and level, the paragraphs, and the reader record to
pass to `reading_put`. -/
private def headLines (reader : Reader) (level : Level) (packet : Packet) : List String :=
  let context := packet.context.map (·.id)
  [s!"Blind packet for the reader {reader.id}, at the level {level.name}.",
   s!"Paragraphs to read: {idsText (packet.asked.map (·.id))}."] ++
  (if context.isEmpty then [] else
    [s!"Paragraphs of the context, with their text only: {idsText context}."]) ++
  (if packet.later.isEmpty then [] else
    [s!"Later paragraphs: {idsText packet.later}.",
     s!"The next packet: call blind_packet with the reader \"{reader.id}\" and the " ++
     s!"paragraphs {idsText packet.next}."]) ++
  ["The record of the reader, for the argument reader of reading_put: " ++
   (Wire.readerJson reader).compress]

/-- Parts of the packet for one block, each a list of lines. A context block shows only its
text. A block the reader reads also shows its word table and obligations and, at level
`syntax`, the rows of the annotation in force for it. -/
private def blockParts (level : Level) (layer : List Wire.Current)
    (obligations : List Obligation) : Block × Bool → List (List String)
  | (block, false) =>
    [[s!"## {block.id} ({block.kind.name}), context"], [String.ofList block.shown]]
  | (block, true) =>
    let own := obligations.filter (·.para == block.id)
    let rows := match level, layer.find? (·.block.id == block.id) with
      | .words, _ => []
      | .rows, some current => ["Syntax:" :: Wire.conlluLines current.sentences]
      | .rows, none => [["Syntax: no annotation."]]
    [[s!"## {block.id} ({block.kind.name})"], [String.ofList block.shown],
     "Words:" :: Wire.wordLines block.words,
     Wire.obligationsLine own :: own.map Wire.obligationLine] ++ rows

/-- The `blind_packet` subcommand. `protocol` is the protocol text for a blind reader. -/
def blindPacket (protocol : String) : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    (["lexicon", "syntax", "readers", "paras", "level", "reader"] ++ Wire.documentFields)
  let document ← fields.document
  let lexicon ← fields.lexicon
  let annotations ← fields.annotations document
  let level ← Wire.closed Level.parse (Level.all.map (·.name)) (← fields.required "level")
  let records ← fields.readers
  let asked ← match fields.optional "paras" with
    | some cursor => do pure ((← cursor.paragraphs document).map (·.id))
    | none => pure (firstParas document.blocks)
  let known ← (fields.optional "reader").mapM fun cursor => do
    let name ← cursor.reader
    match records.find? (·.id == name) with
    | some record => pure record
    | none =>
      let names := records.map (·.id)
      throw ⟨"unknown-reader",
        s!"There is no reader \"{name}\" with a reading of this version. " ++
        (if names.isEmpty then "No reader has a reading. "
         else s!"The readers with a reading are: {", ".intercalate names}. ") ++
        "A request with no field \"reader\" gets the packet of a new reader."⟩
  let reader := match known with
    | some record => record.shown level
    | none => Reader.blind (newBlindId (records.map (·.id) ++ annotations.map (·.reader))) level
  let packet := Packet.of document.blocks asked known.isNone
  let layer := Wire.currentAnnotations packet.asked annotations
  let whole := Wire.currentAnnotations document.blocks annotations
  let obligations :=
    (Oblig.gen (Doc.of document.blocks lexicon (Wire.parsesOf whole))).obligations
  let parts :=
    [headLines reader level packet, [protocol.trimAscii.toString], ["# Paragraphs"]] ++
    packet.blocks.flatMap (blockParts level layer obligations)
  pure <| Json.mkObj <|
    [("reader", Wire.readerJson reader), ("level", (level.name : Json)),
     ("paras", idsJson (packet.asked.map (·.id))),
     ("before", idsJson (packet.context.map (·.id))),
     ("later", idsJson packet.later),
     ("next", idsJson packet.next),
     ("text", ("\n\n".intercalate (parts.map "\n".intercalate) : Json))] ++
    (if known.isSome then [] else
      [("reading", Wire.storedJson (stamp (Wire.stampOf document.blocks) { reader }))])

end Baroco.Command
