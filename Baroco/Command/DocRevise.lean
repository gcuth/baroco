import Baroco.Command.Version
import Baroco.Wire.Annotations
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

/-- The subcommand `doc_revise`. -/
def docRevise : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    (["doc", "text", "packs", "lexicon", "log", "syntax"] ++ Wire.documentFields)
  let docCursor ← fields.required "doc"
  let some old := Wire.Handle.parse (← docCursor.string)
    | docCursor.mustBe "a handle such as \"essay-3f9a@v001\""
  let document ← fields.document
  let stored ← fields.annotations document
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
  let checked := Wire.StyleRun.withSource {
    packs := ← fields.packs
    settings := ← fields.settings (Style.rules.map (·.id))
    doc := Style.Doc.of blocks lexicon (Wire.parsesOf layer)
    layer
    log := ← fields.log } source alignment.parts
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
    version.otherLines ++ staleLines stale ++ lines
  pure <| Json.mkObj <|
    version.fields summary ++
    [("removed", Json.arr (alignment.removed.map fun id => (id.toString : Json)).toArray),
     ("annotations", Json.arr (carried.map (·.1.toJson)).toArray),
     ("stale", Json.arr (stale.map fun (annotation, _) => Json.mkObj
        [("reader", annotation.reader), ("para", annotation.para.toString)]).toArray)] ++
    result

end Baroco.Command
