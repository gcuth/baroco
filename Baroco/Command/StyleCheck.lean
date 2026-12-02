import Baroco.Wire.Lexicon
import Baroco.Wire.Style

/-!
# The subcommand `style_check`

`style_check` runs the style rules on a version of a document. The request
can name the packs that run; with no field `packs`, each pack runs. The
request can also name paragraphs: then the response lists the findings in
these paragraphs only, and the rules still read the whole document. The response
has the findings and the list of rules, each with the fact that it ran or the
layer that it needs. A finding has its id and its state from the findings log
of the request; the field `append` of the response holds the records of the
new findings for the log.

The request can hold the syntax annotations of the version, in the field
`syntax`. The rules then read the annotation in force for each paragraph, and
the response has the warnings and the notes of each current annotation.
-/

namespace Baroco.Command

open Lean (Json)

/-- The subcommand `style_check`. -/
def styleCheck : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    ("lexicon" :: "log" :: "packs" :: "paras" :: "syntax" :: Wire.documentFields)
  let document ← fields.document
  let layer := Wire.currentAnnotations document.blocks (← fields.annotations document)
  let only ← (fields.optional "paras").mapM fun cursor => do
    pure ((← cursor.paragraphs document).map (·.id))
  let run := Wire.StyleRun.withWaivers (parts := document.parts) {
    packs := ← fields.packs
    only
    settings := ← fields.settings (Style.rules.map (·.id))
    doc := Style.Doc.of document.blocks (← fields.lexicon) (Wire.parsesOf layer)
    layer
    log := ← fields.log }
  let (lines, result) := run.response run.current
  pure <| Json.mkObj (("text", ("\n".intercalate lines : Json)) :: result)

end Baroco.Command
