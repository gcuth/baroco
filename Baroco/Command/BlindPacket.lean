import Baroco.Oblig.Gen
import Baroco.Read.Packet
import Baroco.Read.Stored
import Baroco.Wire.Annotations
import Baroco.Wire.Lexicon
import Baroco.Wire.Oblig
import Baroco.Wire.Reading
import Baroco.Wire.Words

/-!
# The subcommand `blind_packet`

`blind_packet` gives a blind reader what it may see of a version of a
document, and nothing else (the specification, section 9.2): the protocol
text, the text of the paragraphs that the reader reads and the text before
them, the word tables and the obligations of these paragraphs and, at the
level `syntax`, the rows of the syntax annotations in force.

The packet never holds the intent sheet, another reading, a finding, an
earlier version or the path of a file. The request has no field for one of
them, and a request with a field that the subcommand does not know is
rejected. The field `readers` has the records of the readers of the version
without their readings, because the name of a new reader must be new. The
text of a paragraph in the packet has no HTML comment: an author writes a
comment for the author. The rows of an annotation are written again from
what the checks read, so a comment of the reader of the annotation is not in
the packet.

A request with no field `reader` is the request of a new reader. The
response gives the reader a name and a record, and its packet has the text
from the start of the document. It also has the record of an empty reading
for the workspace, in the field `reading`, so that the name is the name of a
reader of the version from then on. A request with the name of a reader in
the field `reader` gets one more packet for this reader. This packet starts
at the first paragraph that the request names, and the workspace does not
change.

The packet is the text of the response: a reader reads it. The other fields
name the reader, the level and the paragraphs.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source
open Baroco.Oblig
open Baroco.Read

/-- Some paragraph ids as text: `p01, p02`. -/
private def idsText (ids : List ParaId) : String := ", ".intercalate (ids.map (·.toString))

/-- Some paragraph ids as a response has them. -/
private def idsJson (ids : List ParaId) : Json :=
  Json.arr (ids.map fun id => (id.toString : Json)).toArray

/-- The first lines of a packet: the reader and the level, the paragraphs, and the record that
the reader gives to `reading_put`. -/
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

/-- The parts of a packet for one block, each a list of lines. A block of the context has its
text only. A block that the reader reads also has its word table and its obligations, and at
the level `syntax` the rows of the annotation in force for it. -/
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

/-- The subcommand `blind_packet`. `protocol` is the protocol text of a blind reader. -/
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
