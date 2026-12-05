import Baroco.Counted
import Baroco.Doc
import Baroco.Wire.Decode
import Baroco.Wire.Envelope
import Baroco.Wire.Sha256

/-!
# The subcommand `source_put`

`source_put` registers the text of a source that a document cites. The
request has the citation key of the source and its text. The response says
how many words the text has. The MCP server then keeps the text in the
workspace, and gives it to the subcommands that run the style rules: the rule
`STY-Q02` compares the quoted words of a document with the text of the source
that a citation of the quotation names.

A text with no word is rejected: no quotation can be in it.
-/

namespace Baroco.Command

open Lean (Json)

/-- The rejection for a source text with no word. -/
def emptySource : Wire.Rejection :=
  ⟨"empty-source",
   "The text of the source has no word. Give the text of the source in the field \"text\"."⟩

/-- The subcommand `source_put`. -/
def sourcePut : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object ["key", "text"]
  let keyCursor ← fields.required "key"
  let key ← keyCursor.string
  unless Wire.isCitationKey key do
    keyCursor.mustBe "the citation key of a source, such as \"smith2020\""
  let text ← (← fields.required "text").string
  let words := (SourceText.of key text.toList).words.length
  if words == 0 then
    throw emptySource
  pure <| Json.mkObj [
    ("key", key),
    ("words", words),
    ("sha", Wire.sha256 text),
    ("text", s!"Registered the text of the source {key}: {counted words "word"}.")]

end Baroco.Command
