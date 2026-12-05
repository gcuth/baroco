import Baroco.Command.Version
import Baroco.Wire.Lexicon

/-!
# The subcommand `doc_open`

`doc_open` makes the first version of a document from its text: the handle,
the blocks (layer L0) and the words of each block of text (layer L1). It
reports each construct of the source that the segmenter does not read. It also
runs the style rules that need only these layers; the request can name the
packs that run. The findings log of a new document is empty, so each finding
is new and its record is in the field `append`.

The request can hold the registered source texts in the field `sources`, for
the rule `STY-Q02` (see `style_check`).
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source

/-- The subcommand `doc_open`. -/
def docOpen : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object ["text", "title", "packs", "lexicon", "sources"]
  let text ← (← fields.required "text").string
  let title ← (fields.optional "title").mapM (·.string)
  let lexicon ← fields.lexicon
  let source := text.toList
  let parts := layout source
  let blocks := textBlocks parts
  if blocks.isEmpty then
    throw emptyDocument
  let version : NewVersion := {
    handle := { doc := Wire.docId title (Wire.sha256 text), version := 1 }
    source, parts
    lastId := Wire.lastId parts }
  let run := Wire.StyleRun.withSource {
    packs := ← fields.packs
    settings := ← fields.settings (Style.rules.map (·.id))
    doc := { Doc.of blocks lexicon with sources := ← fields.sources }
    log := Wire.Log.empty } source parts
  let (lines, result) := run.response run.current
  let summary :=
    s!"Opened {version.handle}: {version.size}." ::
    version.blockLines ++ version.otherLines ++ lines
  pure <| Json.mkObj <|
    version.fields summary ++ result ++
    (title.map fun title => ("title", (title : Json))).toList

end Baroco.Command
