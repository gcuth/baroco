import Baroco.Wire.Document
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
-/

namespace Baroco.Command

open Lean (Json)

/-- The subcommand `style_check`. -/
def styleCheck : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    ("lexicon" :: "log" :: "packs" :: "paras" :: Wire.documentFields)
  let document ← fields.document
  let only ← (fields.optional "paras").mapM fun cursor => do
    pure ((← cursor.paragraphs document).map (·.id))
  let run := Wire.StyleRun.withWaivers (parts := document.parts) {
    packs := ← fields.packs
    only
    settings := ← fields.settings (Style.rules.map (·.id))
    doc := Style.Doc.of document.blocks (← fields.lexicon)
    log := ← fields.log }
  let text : Json := "\n".intercalate run.lines
  pure <| Json.mkObj (("text", text) :: run.fields)

end Baroco.Command
