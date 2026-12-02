import Baroco.Wire.Blocks
import Baroco.Wire.Handle
import Baroco.Wire.Lexicon
import Baroco.Wire.Style
import Baroco.Wire.Words

/-!
# The subcommand `doc_open`

`doc_open` makes the first version of a document from its text: the handle,
the blocks (layer L0) and the words of each paragraph (layer L1). It also runs
the style rules that need only these layers; the request can name the packs
that run. The findings log of a new
document is empty, so each finding is new and its record is in the field
`append`.

The field `records` of the response holds the layer records for the workspace.
The name of a record is the name of its file without `.json`.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source

/-- A number and a noun, such as `1 word` or `3 words`. -/
def counted (count : Nat) (noun : String) : String :=
  s!"{count} {noun}{if count == 1 then "" else "s"}"

/-- The subcommand `doc_open`. -/
def docOpen : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object ["text", "title", "packs", "lexicon"]
  let text ← (← fields.required "text").string
  let title ← (fields.optional "title").mapM (·.string)
  let lexicon ← fields.lexicon
  let source := text.toList
  let blocks := segment source
  if blocks.isEmpty then
    throw ⟨"empty-document",
      "The text has no paragraph. Give the text of the draft in the field \"text\"."⟩
  let handle : Wire.Handle := { doc := Wire.docId title (Wire.sha256 text), version := 1 }
  let counts := blocks.map fun block => (block.id, wordCount block.words)
  let total := (counts.map (·.2)).sum
  let run : Wire.StyleRun := {
    packs := ← fields.packs
    settings := ← fields.settings (Style.rules.map (·.id))
    doc := Style.Doc.of blocks lexicon
    log := Wire.Log.empty }
  let summary :=
    s!"Opened {handle}: {counted blocks.length "paragraph"}, {counted total "word"}." ::
    (counts.map fun (id, count) => s!"{id}: {counted count "word"}") ++ run.lines
  let records : List (String × Json) :=
    ("blocks", Wire.encodeBlocks source blocks) ::
    blocks.map fun block => (s!"{block.id}.words", Wire.encodeWords block)
  let fields : List (String × Json) :=
    [("doc", handle.toString),
     ("paras", Json.arr (counts.map fun (id, count) =>
        Json.mkObj [("id", id.toString), ("words", count)]).toArray),
     ("text", "\n".intercalate summary),
     ("records", Json.mkObj records)]
  pure <| Json.mkObj <|
    fields ++ run.fields ++
    (title.map fun title => ("title", (title : Json))).toList

end Baroco.Command
