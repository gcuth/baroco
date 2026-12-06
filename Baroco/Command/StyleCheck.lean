import Baroco.Read.Wf
import Baroco.Wire.Lexicon
import Baroco.Wire.Reading
import Baroco.Wire.Style

/-!
# The `style_check` subcommand

`style_check` runs the style rules on a version of a document. The request may name the packs to
run; without a `packs` field, every pack runs. The request may also name paragraphs: the
response then lists only the findings in those paragraphs, although the rules still read the
whole document. The response contains the findings and the list of rules, each marked as run or
with the layer it needs. A finding takes its id and state from the request's findings log, and
the response's `append` field contains the records of the new findings for the log.

The request may carry the version's syntax annotations in `syntax`. The rules then read the
annotation in force for each paragraph, and the response includes the warnings and notes of
every current annotation.

The request may carry the version's readings in `readings`, one record per reader. A rule that a
reading refines then reads the document as each reader with a well-formed reading reads it. The
response does not include the findings of the readings themselves; `report` does.

The request may carry the registered source texts in `sources`, mapping each source's citation
key to its text. The rule `STY-Q02` then compares the document's quoted words with the text of
their source.
-/

namespace Baroco.Command

open Lean (Json)

/-- The `style_check` subcommand. -/
def styleCheck : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    ("lexicon" :: "log" :: "packs" :: "paras" :: "syntax" :: "readings" :: "sources" ::
      Wire.documentFields)
  let document ← fields.document
  let layer := Wire.currentAnnotations document.blocks (← fields.annotations document)
  let only ← (fields.optional "paras").mapM fun cursor => do
    pure ((← cursor.paragraphs document).map (·.id))
  let readings := (Wire.currentReadings document.blocks (← fields.readings)).map (·.1)
  let run := Wire.StyleRun.withWaivers (parts := document.parts) {
    packs := ← fields.packs
    only
    settings := ← fields.settings (Style.rules.map (·.id))
    doc := { Doc.of document.blocks (← fields.lexicon) (Wire.parsesOf layer) with
             sources := ← fields.sources }
    layer
    readings := Read.wellFormed document.blocks readings
    log := ← fields.log }
  let (lines, result) := run.response run.current
  pure <| Json.mkObj (("text", ("\n".intercalate lines : Json)) :: result)

end Baroco.Command
