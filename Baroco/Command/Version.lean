import Baroco.Counted
import Baroco.Source.Align
import Baroco.Wire.Blocks
import Baroco.Wire.Handle
import Baroco.Wire.Style
import Baroco.Wire.Words

/-!
# New document versions

`doc_open` creates the first version of a document, and `doc_revise` creates every later one.
Both responses carry the version's handle, its text blocks with their word counts, its layer
records for the workspace, and the findings of the style rules that need only these layers.

The response's `records` field holds the layer records, each named after its file without the
`.json` extension.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source

/-- The line that counts the blocks holding no text for annotation, or no line if there are
none. -/
private def otherLine (others : List Other) : List String :=
  let count (holds : OtherKind → Bool) : Nat := (others.filter fun block => holds block.kind).length
  let named : List String :=
    [(count (· == .code), "code block"), (count (· == .comment), "HTML comment"),
     (count (fun kind => kind != .code && kind != .comment), "unsupported construct")].filterMap
      fun (number, noun) => if number == 0 then none else some (counted number noun)
  if named.isEmpty then [] else [s!"Not read as text: {", ".intercalate named}."]

/-- Counts of the blocks holding no text for annotation, by kind. -/
private def otherCounts (others : List Other) : Json :=
  let count (name : String) : Nat := (others.filter (·.kind.name == name)).length
  Json.mkObj (["code", "comment", "unsupported"].map fun name => (name, (count name : Json)))

/-- A version of a document that a subcommand creates. -/
structure NewVersion where
  /-- The handle of the version. -/
  handle : Wire.Handle
  /-- The characters of the source. -/
  source : List Char
  /-- The blocks. Every text block carries its id. -/
  parts : List Part
  /-- The highest paragraph id used by this version or any earlier one. -/
  lastId : ParaId
  /-- How each text block relates to the previous version. A first version has no entries. -/
  changes : List (ParaId × Change) := []

namespace NewVersion

/-- The version's text blocks, each with its word count. -/
def counts (version : NewVersion) : List (Block × Nat) :=
  (textBlocks version.parts).map fun block => (block, wordCount block.words)

/-- Number of words in the version, not counting punctuation marks. -/
def words (version : NewVersion) : Nat := (version.counts.map (·.2)).sum

/-- Number of text blocks and number of words, as text. -/
def size (version : NewVersion) : String :=
  s!"{counted version.counts.length "paragraph"}, {counted version.words "word"}"

/-- How a text block relates to the previous version, if there is one and the block is not
`unchanged`. -/
private def changeOf (version : NewVersion) (id : ParaId) : Option Change :=
  (version.changes.lookup id).filter (· != .unchanged)

/-- One line per text block: its id, its word count and, in brackets, its kind if it is not a
paragraph and its change if it has one. -/
def blockLines (version : NewVersion) : List String :=
  version.counts.map fun (block, count) =>
    let notes := (if block.kind == .para then [] else [block.kind.name]) ++
      ((version.changeOf block.id).map (·.name)).toList
    let noted := if notes.isEmpty then "" else s!" ({", ".intercalate notes})"
    s!"{block.id}{noted}: {counted count "word"}"

/-- The line that counts the blocks holding no text for annotation, or no line if there are
none. -/
def otherLines (version : NewVersion) : List String := otherLine (otherBlocks version.parts)

/-- Response fields that describe the version. `text` holds the lines of the response text,
written for a reader. -/
def fields (version : NewVersion) (text : List String) : List (String × Json) :=
  let records : List (String × Json) :=
    ("blocks", Wire.encodeBlocks version.source version.parts version.lastId) ::
    (textBlocks version.parts).map fun block => (s!"{block.id}.words", Wire.encodeWords block)
  [("doc", version.handle.toString),
   ("paras", Json.arr (version.counts.map fun (block, count) =>
      Json.mkObj <|
        [("id", (block.id.toString : Json)), ("kind", block.kind.name), ("words", count)] ++
        ((version.changes.lookup block.id).map fun change =>
          ("status", (change.name : Json))).toList).toArray),
   ("other_blocks", otherCounts (otherBlocks version.parts)),
   ("text", "\n".intercalate text),
   ("records", Json.mkObj records)]

end NewVersion

/-- Rejection for a text without any text block. -/
def emptyDocument : Wire.Rejection :=
  ⟨"empty-document",
   "The text has no paragraph. Give the text of the draft in the field \"text\"."⟩

end Baroco.Command
