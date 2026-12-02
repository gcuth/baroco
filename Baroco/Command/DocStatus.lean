import Baroco.Command.Version
import Baroco.Wire.Document
import Baroco.Wire.Lexicon

/-!
# The subcommand `doc_status`

`doc_status` says where the work on a version of a document is: the layers
that each paragraph has, the layers that are stale, the number of findings
of each tier with the number of open findings, and the call to make next.

A layer record has a stamp: the SHA-256 of the text that it depends on. The
record of the words of a paragraph has the stamp of the text of the
paragraph. A record with another stamp is stale: it is the record of another
text, and it takes no part in a check.

This build has the layers of blocks and of words, and the checks of tier T0.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source

/-- The state of a layer record of a paragraph. -/
inductive LayerState where
  /-- The record has the stamp of the text of the paragraph. -/
  | current
  /-- The record has another stamp: it is the record of another text. -/
  | stale
  /-- The version has no such record. -/
  | absent
  deriving DecidableEq, Repr

/-- The name of a state on the wire and in a text. -/
def LayerState.name : LayerState → String
  | .current => "current"
  | .stale => "stale"
  | .absent => "absent"

/-- The ending of the name of the record of the words of a paragraph. -/
private def wordsEnding : String := ".words"

/-- The stamps of the records of the words in the field `records` of a request: the
paragraph and the stamp of each record. A request with no such field has no record. A
record must be the record of the words of a paragraph of the document. -/
private def wordStamps (fields : Wire.Fields) (document : Wire.Document) :
    Wire.Decoded (List (ParaId × String)) :=
  match fields.optional "records" with
  | none => pure []
  | some cursor => do
    let records ← cursor.anyObject
    records.fields.toList.mapM fun (name, _) => do
      let record ← records.required name
      let some id := (name.dropSuffix? wordsEnding).bind fun stem => ParaId.parse stem.toString
        | throw <| Wire.badRequest <|
            s!"The field \"{record.path}\" is not the record of the words of a paragraph. " ++
            "The name of such a record is the id of the paragraph and \".words\"."
      unless document.blocks.any (·.id == id) do
        throw ⟨"unknown-paragraph",
          s!"The record \"{name}\" is for the paragraph \"{id}\", and the version has no " ++
          s!"such paragraph. The paragraphs are: " ++
          s!"{", ".intercalate (document.blocks.map (·.id.toString))}."⟩
      pure (id, ← (← (← record.anyObject).required "sha").string)

/-- The state of the record of the words of a block, where `stamps` holds the stamp of each
record of the version. -/
private def wordsState (stamps : List (ParaId × String)) (block : Block) : LayerState :=
  match stamps.lookup block.id with
  | none => .absent
  | some stamp => if stamp == Wire.sha256Chars block.text then .current else .stale

/-- The line of text about the layer of the words: the paragraphs of each state that is not
`current`, or the statement that each paragraph has a current record. -/
private def layerLine (states : List (ParaId × LayerState)) : String :=
  let named (state : LayerState) : List String :=
    match (states.filter (·.2 == state)).map (·.1.toString) with
    | [] => []
    | ids => [s!"{state.name} for {", ".intercalate ids}"]
  match named .stale ++ named .absent with
  | [] => "Layer words: current for each paragraph."
  | faults => s!"Layer words: {"; ".intercalate faults}."

/-- The subcommand `doc_status`. -/
def docStatus : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    ("doc" :: "lexicon" :: "log" :: "records" :: Wire.documentFields)
  let docCursor ← fields.required "doc"
  let some handle := Wire.Handle.parse (← docCursor.string)
    | docCursor.mustBe "a handle such as \"essay-3f9a@v001\""
  let document ← fields.document
  let stamps ← wordStamps fields document
  let version : NewVersion := {
    handle, source := document.source, parts := document.parts, lastId := document.lastId }
  let run := Wire.StyleRun.withSource {
    packs := Style.packs
    settings := ← fields.settings (Style.rules.map (·.id))
    doc := Style.Doc.of document.blocks (← fields.lexicon)
    log := ← fields.log } document.source document.parts
  let states := document.blocks.map fun block => (block.id, wordsState stamps block)
  let total := run.entries.length
  let stillOpen := (run.entries.filter (·.status == .open)).length
  let next : Option String × String :=
    if states.any (·.2 != .current) then
      (some "doc_revise", "call doc_revise with the text of the draft. The next version has " ++
        "a current record for each paragraph.")
    else if stillOpen > 0 then
      (some "report", "call report to read each finding. Then record each decision with " ++
        "finding_set, or revise the draft and call doc_revise.")
    else (none, "no call. No finding is open, and this build has no check of a later tier.")
  let text :=
    [s!"Status of {handle}: {version.size}.", layerLine states,
     s!"Tier T0: {counted total "finding"}" ++
       (if total == 0 then "." else s!", {stillOpen} open."),
     s!"Next: {next.2}"]
  pure <| Json.mkObj <|
    [("doc", (handle.toString : Json)),
     ("paras", Json.arr (version.counts.map fun (block, count) =>
        Json.mkObj [("id", block.id.toString), ("kind", block.kind.name), ("words", count),
          ("layers", Json.mkObj [("words", (wordsState stamps block).name)])]).toArray),
     ("tiers", Json.arr #[Json.mkObj
        [("tier", "T0"), ("findings", total), ("open", stillOpen)]]),
     ("text", "\n".intercalate text)] ++
    (next.1.map fun tool => ("next", (tool : Json))).toList

end Baroco.Command
