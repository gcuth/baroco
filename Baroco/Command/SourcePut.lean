import Baroco.Counted
import Baroco.Doc
import Baroco.Wire.Decode
import Baroco.Wire.Envelope
import Baroco.Wire.Sha256

/-!
# The `source_put` subcommand

`source_put` registers the text of a source that a document cites. The request carries the
source's citation key and its text, and the response reports how many words the text has. The
MCP server then stores the text in the workspace and passes it to the subcommands that run the
style rules: the rule `STY-Q02` compares a document's quoted words with the text of the source
that the quotation's citation names.

A text without words is rejected, since it cannot contain any quotation.
-/

namespace Baroco.Command

open Lean (Json)

/-- Rejection for a source text without words. -/
def emptySource : Wire.Rejection :=
  ⟨"empty-source",
   "The text of the source has no word. Give the text of the source in the field \"text\"."⟩

/-- The `source_put` subcommand. -/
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
