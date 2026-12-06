import Baroco.Wire.Document
import Baroco.Wire.Words

/-!
# The `words` subcommand

`words` returns the word tables of the paragraphs that a request names. An annotation refers to
a word by its number within its paragraph, and a reader gets those numbers from this subcommand.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source

/-- The `words` subcommand. -/
def words : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object ("paras" :: Wire.documentFields)
  let document ← fields.document
  let blocks ← (← fields.required "paras").paragraphs document
  let tables := blocks.map fun block => s!"{block.id}\n{Wire.wordsTable block.words}"
  pure <| Json.mkObj [
    ("paras", Json.arr (blocks.map fun block => Json.mkObj [
      ("id", block.id.toString),
      ("words", Json.arr (block.words.map fun word => (word.form : Json)).toArray)]).toArray),
    ("text", "\n".intercalate tables)]

end Baroco.Command
