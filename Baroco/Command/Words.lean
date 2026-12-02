import Baroco.Wire.Document
import Baroco.Wire.Words

/-!
# The subcommand `words`

`words` gives the word tables of the paragraphs that a request names. An
annotation refers to a word by its number in its paragraph, so a reader gets
the numbers from this subcommand.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source

/-- The paragraph ids in the field `paras` of a request: one at least, and each only once. -/
private def requestedParas (cursor : Wire.Cursor) : Wire.Decoded (List ParaId) := do
  let cursors ← cursor.array
  if cursors.isEmpty then
    throw <| Wire.badRequest s!"The field \"{cursor.path}\" must name one paragraph at least."
  let ids ← cursors.mapM (·.paraId)
  for (path, index) in (cursors.map (·.path)).zipIdx do
    if let some id := ids[index]? then
      if (ids.take index).contains id then
        throw <| Wire.badRequest s!"The field \"{path}\" repeats the paragraph \"{id}\"."
  pure ids

/-- The subcommand `words`. -/
def words : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object ("paras" :: Wire.documentFields)
  let document ← fields.document
  let ids ← requestedParas (← fields.required "paras")
  let blocks ← ids.mapM fun id =>
    match document.blocks.find? (·.id == id) with
    | some block => pure block
    | none => throw ⟨"unknown-paragraph",
        s!"There is no paragraph \"{id}\". The paragraphs are: " ++
        s!"{", ".intercalate (document.blocks.map (·.id.toString))}."⟩
  let tables := blocks.map fun block => s!"{block.id}\n{Wire.wordsTable block.words}"
  pure <| Json.mkObj [
    ("paras", Json.arr (blocks.map fun block => Json.mkObj [
      ("id", block.id.toString),
      ("words", Json.arr (block.words.map fun word => (word.form : Json)).toArray)]).toArray),
    ("text", "\n".intercalate tables)]

end Baroco.Command
