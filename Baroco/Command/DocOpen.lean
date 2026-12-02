import Baroco.Wire.Blocks
import Baroco.Wire.Handle
import Baroco.Wire.Lexicon
import Baroco.Wire.Style
import Baroco.Wire.Words

/-!
# The subcommand `doc_open`

`doc_open` makes the first version of a document from its text: the handle,
the blocks (layer L0) and the words of each block of text (layer L1). It
reports each construct of the source that the segmenter does not read. It also runs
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

/-- The line of text about the blocks that hold no text for annotation, or no line. -/
private def otherLine (others : List Other) : List String :=
  let count (holds : OtherKind → Bool) : Nat := (others.filter fun block => holds block.kind).length
  let named : List String :=
    [(count (· == .code), "code block"), (count (· == .comment), "HTML comment"),
     (count (fun kind => kind != .code && kind != .comment), "unsupported construct")].filterMap
      fun (number, noun) => if number == 0 then none else some (counted number noun)
  if named.isEmpty then [] else [s!"Not read as text: {", ".intercalate named}."]

/-- The numbers of the blocks that hold no text for annotation, by kind. -/
private def otherCounts (others : List Other) : Json :=
  let count (name : String) : Nat := (others.filter (·.kind.name == name)).length
  Json.mkObj (["code", "comment", "unsupported"].map fun name => (name, (count name : Json)))

/-- The subcommand `doc_open`. -/
def docOpen : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object ["text", "title", "packs", "lexicon"]
  let text ← (← fields.required "text").string
  let title ← (fields.optional "title").mapM (·.string)
  let lexicon ← fields.lexicon
  let source := text.toList
  let parts := layout source
  let blocks := textBlocks parts
  let others := otherBlocks parts
  if blocks.isEmpty then
    throw ⟨"empty-document",
      "The text has no paragraph. Give the text of the draft in the field \"text\"."⟩
  let handle : Wire.Handle := { doc := Wire.docId title (Wire.sha256 text), version := 1 }
  let counts := blocks.map fun block => (block, wordCount block.words)
  let total := (counts.map (·.2)).sum
  let run : Wire.StyleRun := {
    packs := ← fields.packs
    settings := ← fields.settings (Style.rules.map (·.id))
    doc := Style.Doc.of blocks lexicon
    log := Wire.Log.empty
    source := Report.sourceFindings source parts }
  let summary :=
    s!"Opened {handle}: {counted blocks.length "paragraph"}, {counted total "word"}." ::
    (counts.map fun (block, count) =>
      let kind := if block.kind == .para then "" else s!" ({block.kind.name})"
      s!"{block.id}{kind}: {counted count "word"}") ++
    otherLine others ++ run.lines
  let records : List (String × Json) :=
    ("blocks", Wire.encodeBlocks source parts) ::
    blocks.map fun block => (s!"{block.id}.words", Wire.encodeWords block)
  let fields : List (String × Json) :=
    [("doc", handle.toString),
     ("paras", Json.arr (counts.map fun (block, count) =>
        Json.mkObj [("id", block.id.toString), ("kind", block.kind.name), ("words", count)]).toArray),
     ("other_blocks", otherCounts others),
     ("text", "\n".intercalate summary),
     ("records", Json.mkObj records)]
  pure <| Json.mkObj <|
    fields ++ run.fields ++
    (title.map fun title => ("title", (title : Json))).toList

end Baroco.Command
