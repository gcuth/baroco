import Baroco.Command.Version
import Baroco.Wire.Document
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
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source

/-- The subcommand `doc_revise`. -/
def docRevise : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    (["doc", "text", "packs", "lexicon", "log"] ++ Wire.documentFields)
  let docCursor ← fields.required "doc"
  let some old := Wire.Handle.parse (← docCursor.string)
    | docCursor.mustBe "a handle such as \"essay-3f9a@v001\""
  let document ← fields.document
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
  let checked := Wire.StyleRun.withSource {
    packs := ← fields.packs
    settings := ← fields.settings (Style.rules.map (·.id))
    doc := Style.Doc.of blocks lexicon
    log := ← fields.log } source alignment.parts
  let run := checked.reopening
  let count (change : Change) : Nat := (alignment.changes.filter (·.2 == change)).length
  let summary :=
    [s!"Revised {old} to {version.handle}: {version.size}.",
     s!"Paragraphs: {count .unchanged} unchanged, {count .changed} changed, {count .new} new, " ++
     s!"{alignment.removed.length} removed."] ++
    version.blockLines ++
    (if alignment.removed.isEmpty then []
     else [s!"Removed: {", ".intercalate (alignment.removed.map (·.toString))}."]) ++
    version.otherLines ++ run.lines
  pure <| Json.mkObj <|
    version.fields summary ++
    [("removed", Json.arr (alignment.removed.map fun id => (id.toString : Json)).toArray)] ++
    run.fields

end Baroco.Command
