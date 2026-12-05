import Baroco.Command.Version
import Baroco.Read.Wf
import Baroco.Wire.Annotations
import Baroco.Wire.Intent
import Baroco.Wire.Lexicon

/-!
# The subcommand `doc_revise`

`doc_revise` makes the next version of a document from a new text. A block of
text of the new version that is a block of the old version keeps its id, with
or without a change of its text. A new block gets the next id that no version
used, and a block with no partner in the new text is removed.
`Baroco/Source/Align.lean` describes the alignment.

The new version takes the findings log of the old version: the request holds
the log, and the field `append` of the response holds the new records. So a
finding that is in the two versions keeps its id and its decision. The
decision `fixed` is the exception: if the finding is still in the new text,
the fault was not corrected, and the finding is open again.

The new version also takes the syntax annotations of the old version: the
request holds them in the field `syntax`, and the field `annotations` of the
response holds each annotation of a paragraph that the new version keeps. Such
an annotation is stale if it is not a correct annotation of the words that the
paragraph has now. The response names the stale annotations: a reader must
send a new annotation for each of them. The style rules of the new version
read the annotations that are current.

The new version takes the readings of the old version too: the request holds
the record of each reader in the field `readings`, and the field `readings`
of the response holds the record of each reader for the new version. A
paragraph with another text, and a paragraph that the new version does not
have, is stale for a reading: the new record does not have its items, or an
item that names one of them. The response names each reader and paragraph, so
the reader sends these items again. A style rule that a reading refines reads
the new record of each reader, if it is well-formed.

The new version takes the intent sheet of the old version: the request holds
its record in the field `intent`, and the field `intent` of the response
holds the record for the new version. A thesis or a claim keeps its gloss and
loses its place in a stale paragraph, and a referent with a word in a stale
paragraph goes. The response names the stale paragraphs of the sheet.

The request can hold the registered source texts in the field `sources`, for
the rule `STY-Q02` (see `style_check`).
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source

/-- The line of text about the stale annotations: for each reader, the paragraphs. There is
no line if no annotation is stale. -/
private def staleLines (stale : List (Wire.Annotation × Block)) : List String :=
  match (stale.map (·.1.reader)).eraseDups with
  | [] => []
  | readers =>
    let named := readers.map fun reader =>
      let ids := (stale.filter (·.1.reader == reader)).map (·.2.id.toString)
      s!"{reader} for {", ".intercalate ids}"
    [s!"Stale annotations: {"; ".intercalate named}. Send a new annotation of each of these " ++
     "paragraphs with syntax_put."]

/-- The line of text about the stale paragraphs of the readings: for each reader, the
paragraphs. There is no line if no paragraph is stale. -/
private def staleReadingLines (stale : List (String × List ParaId)) : List String :=
  match stale.filter (!·.2.isEmpty) with
  | [] => []
  | found =>
    let named := found.map fun (reader, paras) =>
      s!"{reader} for {", ".intercalate (paras.map (·.toString))}"
    [s!"Stale readings: {"; ".intercalate named}. The items for these paragraphs are removed: " ++
     "send them again with reading_put."]

/-- The line of text about the paragraphs that are stale for the intent sheet. There is no
line if no paragraph is stale. -/
private def staleIntentLines (stale : List ParaId) : List String :=
  if stale.isEmpty then []
  else
    [s!"Stale paragraphs of the intent sheet: {", ".intercalate (stale.map (·.toString))}. " ++
     "The sheet has no place in " ++
     (if stale.length == 1 then "this paragraph" else "these paragraphs") ++
     " now: send the sheet again with intent_put."]

/-- The subcommand `doc_revise`. -/
def docRevise : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    (["doc", "text", "packs", "lexicon", "log", "syntax", "readings", "intent", "sources"] ++
      Wire.documentFields)
  let docCursor ← fields.required "doc"
  let some old := Wire.Handle.parse (← docCursor.string)
    | docCursor.mustBe "a handle such as \"essay-3f9a@v001\""
  let document ← fields.document
  let stored ← fields.annotations document
  let readings ← fields.readings
  let sheet ← fields.storedIntent
  let text ← (← fields.required "text").string
  let lexicon ← fields.lexicon
  let source := text.toList
  let alignment := align document.blocks document.lastId (layout source)
  let blocks := textBlocks alignment.parts
  if blocks.isEmpty then
    throw emptyDocument
  let version : NewVersion := {
    handle := { old with version := old.version + 1 }
    source
    parts := alignment.parts
    lastId := alignment.lastId
    changes := alignment.changes }
  let carried := (Wire.annotationsFor blocks stored).map fun (annotation, block) =>
    (annotation, block, annotation.current block)
  let layer := carried.filterMap (·.2.2)
  let stale := carried.filterMap fun (annotation, block, current) =>
    if current.isNone then some (annotation, block) else none
  let reread := readings.map fun record =>
    let (current, gone) := record.current (Wire.stampOf blocks)
    (Read.stamp (Wire.stampOf blocks) current, gone)
  let checked := Wire.StyleRun.withSource {
    packs := ← fields.packs
    settings := ← fields.settings (Style.rules.map (·.id))
    doc := { Doc.of blocks lexicon (Wire.parsesOf layer) with sources := ← fields.sources }
    layer
    readings := Read.wellFormed blocks (reread.map (·.1.reading))
    log := ← fields.log } source alignment.parts
  let staleReadings := reread.map fun (record, gone) => (record.reading.reader.id, gone)
  let carriedSheet := sheet.map fun record =>
    let (current, gone) := record.current (Wire.stampOf blocks)
    (current.stamped (Wire.stampOf blocks), gone)
  let staleIntent := (carriedSheet.map (·.2)).getD []
  let found := checked.current
  let (lines, result) := (checked.reopening found).response found
  let count (change : Change) : Nat := (alignment.changes.filter (·.2 == change)).length
  let summary :=
    [s!"Revised {old} to {version.handle}: {version.size}.",
     s!"Paragraphs: {count .unchanged} unchanged, {count .changed} changed, {count .new} new, " ++
     s!"{alignment.removed.length} removed."] ++
    version.blockLines ++
    (if alignment.removed.isEmpty then []
     else [s!"Removed: {", ".intercalate (alignment.removed.map (·.toString))}."]) ++
    version.otherLines ++ staleLines stale ++ staleReadingLines staleReadings ++
    staleIntentLines staleIntent ++ lines
  pure <| Json.mkObj <|
    version.fields summary ++
    [("removed", Json.arr (alignment.removed.map fun id => (id.toString : Json)).toArray),
     ("annotations", Json.arr (carried.map (·.1.toJson)).toArray),
     ("stale", Json.arr (stale.map fun (annotation, _) => Json.mkObj
        [("reader", annotation.reader), ("para", annotation.para.toString)]).toArray),
     ("readings", Json.arr (reread.map fun (record, _) => Wire.storedJson record).toArray),
     ("stale_readings", Json.arr (staleReadings.flatMap fun (reader, gone) =>
        gone.map fun para => Json.mkObj [("reader", reader), ("para", para.toString)]).toArray),
     ("stale_intent", Json.arr (staleIntent.map fun para => (para.toString : Json)).toArray)] ++
    (carriedSheet.map fun (record, _) => ("intent", Wire.storedIntentJson record)).toList ++
    result

end Baroco.Command
