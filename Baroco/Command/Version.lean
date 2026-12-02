import Baroco.Source.Align
import Baroco.Wire.Blocks
import Baroco.Wire.Handle
import Baroco.Wire.Style
import Baroco.Wire.Words

/-!
# A new version of a document

`doc_open` makes the first version of a document, and `doc_revise` makes each
later version. The response of each has the handle of the version, its blocks
of text with their numbers of words, its layer records for the workspace, and
the findings of the style rules that need only these layers.

The field `records` of a response holds the layer records. The name of a
record is the name of its file without `.json`.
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

/-- A version of a document that a subcommand makes. -/
structure NewVersion where
  /-- The handle of the version. -/
  handle : Wire.Handle
  /-- The characters of the source. -/
  source : List Char
  /-- The blocks. Each block of text has its id. -/
  parts : List Part
  /-- The highest paragraph id that the version, or a version before it, uses. -/
  lastId : ParaId
  /-- What each block of text is to the version before it. A first version has no entry. -/
  changes : List (ParaId × Change) := []

namespace NewVersion

/-- The blocks of text of the version, each with its number of words. -/
def counts (version : NewVersion) : List (Block × Nat) :=
  (textBlocks version.parts).map fun block => (block, wordCount block.words)

/-- The number of words of the version. A punctuation mark is not a word here. -/
def words (version : NewVersion) : Nat := (version.counts.map (·.2)).sum

/-- The number of blocks of text and the number of words, as a text. -/
def size (version : NewVersion) : String :=
  s!"{counted version.counts.length "paragraph"}, {counted version.words "word"}"

/-- What a block of text is to the version before it, if the version has one and the block
is not unchanged. -/
private def changeOf (version : NewVersion) (id : ParaId) : Option Change :=
  (version.changes.lookup id).filter (· != .unchanged)

/-- One line of text for each block of text: its id, its number of words and, in brackets,
its kind if it is no paragraph and its change if it has one. -/
def blockLines (version : NewVersion) : List String :=
  version.counts.map fun (block, count) =>
    let notes := (if block.kind == .para then [] else [block.kind.name]) ++
      ((version.changeOf block.id).map (·.name)).toList
    let noted := if notes.isEmpty then "" else s!" ({", ".intercalate notes})"
    s!"{block.id}{noted}: {counted count "word"}"

/-- The line of text about the blocks that hold no text for annotation, or no line. -/
def otherLines (version : NewVersion) : List String := otherLine (otherBlocks version.parts)

/-- The fields of a response that describe the version. `text` holds the lines of the text
for a reader. -/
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

/-- The rejection for a text with no block of text. -/
def emptyDocument : Wire.Rejection :=
  ⟨"empty-document",
   "The text has no paragraph. Give the text of the draft in the field \"text\"."⟩

end Baroco.Command
