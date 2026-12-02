import Baroco.Wire.Document
import Baroco.Wire.Lexicon
import Baroco.Wire.Style

/-!
# The subcommand `style_check`

`style_check` runs the style rules on a version of a document. The response
has the findings and the list of rules, each with the fact that it ran or the
layer that it needs.
-/

namespace Baroco.Command

open Lean (Json)

/-- The subcommand `style_check`. -/
def styleCheck : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object ("lexicon" :: Wire.documentFields)
  let document ← fields.document
  let doc := Style.Doc.of document.blocks (← fields.lexicon)
  let text : Json := "\n".intercalate (Wire.styleLines Style.rules doc)
  pure <| Json.mkObj (("text", text) :: Wire.styleFields Style.rules doc)

end Baroco.Command
