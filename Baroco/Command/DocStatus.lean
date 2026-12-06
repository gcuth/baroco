import Baroco.Command.Version
import Baroco.Read.Check
import Baroco.Wire.Annotations
import Baroco.Wire.Intent
import Baroco.State.Check
import Baroco.Validity.Check
import Baroco.Wire.Lexicon
import Baroco.Wire.Profile
import Baroco.Wire.Proofs
import Baroco.Wire.Reading

/-!
# The `doc_status` subcommand

`doc_status` reports how far work on a version of a document has got: the layers that each
paragraph has, the layers that are stale, the number of findings in each tier with the number
still open, and the call to make next.

A layer record carries a stamp: the SHA-256 of the text it depends on. The record of a
paragraph's words carries the stamp of the paragraph's text. A record with a different stamp is
stale: it describes another text, and it takes no part in a check.

A syntax annotation is a reader's work and carries no stamp. It is current if it is a correct
annotation of the paragraph's words, and stale otherwise. A reader who annotated any paragraph
is `absent` for every other paragraph that has words.

A reading covers the paragraphs in which it has a unit or an answer. It is current for such a
paragraph if it answers every obligation of the paragraph, and open if an obligation has no
answer. A paragraph whose text differs from the text that the stored reading read is stale for
that reading. A reading is `absent` for every other paragraph that has words; this is not a
gap, since a reader may read only part of a document.

Gaps in the layers come before findings. The next call is `doc_revise` if a words record is not
current, then `syntax_put` if a reader's annotation is not current, then `reading_put` if a
paragraph is stale or open for a reading, then `check` (tier T4) if a reading has a proof file
with no run, then `report` if a finding is open.

Findings are counted by tier. Tier T0 holds the findings that need no annotation. Tier T1 holds
the findings from validating the annotations and those of the rules that need the syntax layer;
the response includes this tier if the version has a current annotation. Tier T2 holds the
findings of the readings and those of the style rules that need a reading; the response includes
this tier if the version has a reading. A finding of a style rule that a reading refines belongs
to its rule's tier. Tier T3 holds the coherence findings for a profile; the response includes
this tier if the request carries a profile and the version has a reading. Tier T4 holds the
validity findings, computed with the proof-file runs in `proofs`; the response includes this
tier if a well-formed reading has forms.

The request may carry the registered source texts in `sources`, for the rule `STY-Q02` (see
`style_check`).
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source

/-- State of a paragraph's layer record. -/
inductive LayerState where
  /-- The record carries the stamp of the paragraph's text. -/
  | current
  /-- The record carries a different stamp: it describes another text. -/
  | stale
  /-- The reader's reading leaves an obligation in the paragraph without an answer. The name on
  the wire is `open`. -/
  | incomplete
  /-- The version has no such record. -/
  | absent
  deriving DecidableEq, Repr

/-- Name of a state on the wire and in response text. -/
def LayerState.name : LayerState → String
  | .current => "current"
  | .stale => "stale"
  | .incomplete => "open"
  | .absent => "absent"

/-- Suffix of the name of a paragraph's words record. -/
private def wordsEnding : String := ".words"

/-- Parses the words records in the `records` field of a request and returns each record's
paragraph and stamp. A request without the field has no records. Every record must be the words
record of a paragraph of the document. -/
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

/-- State of a block's words record, where `stamps` holds the stamp of every words record of
the version. -/
private def wordsState (stamps : List (ParaId × String)) (block : Block) : LayerState :=
  match stamps.lookup block.id with
  | none => .absent
  | some stamp => if stamp == Wire.sha256Chars block.text then .current else .stale

/-- The line about the layer named `label`: the paragraphs in each state other than `current`,
or a statement that every paragraph has a current record. -/
private def layerLine (label : String) (states : List (ParaId × LayerState)) : String :=
  let named (state : LayerState) : List String :=
    match (states.filter (·.2 == state)).map (·.1.toString) with
    | [] => []
    | ids => [s!"{state.name} for {", ".intercalate ids}"]
  match named .stale ++ named .incomplete ++ named .absent with
  | [] => s!"{label}: current for each paragraph."
  | faults => s!"{label}: {"; ".intercalate faults}."

/-- State of the syntax layer: for every reader with an annotation, in name order, the state of
that reader's annotation of each block that has words. `stored` holds the version's annotations,
and `layer` holds the current ones among them. -/
private def syntaxStates (stored : List Wire.Annotation) (layer : List Wire.Current)
    (blocks : List Block) : List (String × List (ParaId × LayerState)) :=
  let has {α : Type} (found : List α) (key : α → String × ParaId) (reader : String)
      (block : Block) : Bool :=
    found.any fun item => key item == (reader, block.id)
  ((stored.map (·.reader)).eraseDups).map fun reader =>
    (reader, (blocks.filter (!·.words.isEmpty)).map fun block =>
      (block.id,
       if has layer (fun current => (current.reader, current.block.id)) reader block then .current
       else if has stored (fun annotation => (annotation.reader, annotation.para)) reader block
       then .stale
       else .absent))

/-- Tier of a finding. T4 holds the validity findings for steps, and T3 the coherence findings.
T2 holds the other findings of the readings, those of their comparisons, and those of the style
rules that need a reading. T1 holds the findings from validating an annotation, the words to
which two annotations give different heads (`DIFF-ATTACH`), and the findings of the other rules
that need the syntax layer. Every other finding is in T0. -/
private def tierOf (finding : Report.Finding) : String :=
  let needs (layer : Style.Needs) : Bool :=
    (Style.rules.find? (·.id == finding.check)).any (·.needs.contains layer)
  if Validity.checks.contains finding.check then "T4"
  else if State.checks.contains finding.check then "T3"
  else if finding.check == "DIFF-ATTACH" then "T1"
  else if ["READ-", "OBL-", "DIFF-"].any (finding.check.startsWith ·) || needs .reading then "T2"
  else if finding.check.startsWith "SYN-" || needs .syntax then "T1"
  else "T0"

/-- State of the reading layer: for every reading, in order of reader name, its state for each
block that has words. `found` holds the document's obligations. -/
private def readingStates (readings : List (Read.Reading × List ParaId)) (found : Oblig.Asked)
    (blocks : List Block) : List (String × List (ParaId × LayerState)) :=
  readings.map fun (reading, stale) =>
    let scope := reading.scope
    let unanswered := ((Oblig.inScope reading found.obligations).filter fun obligation =>
      Oblig.stateOf reading obligation == .unanswered).map (·.para)
    (reading.reader.id, (blocks.filter (!·.words.isEmpty)).map fun block =>
      (block.id,
       if stale.contains block.id then .stale
       else if !scope.contains block.id then .absent
       else if unanswered.contains block.id then .incomplete
       else .current))

/-- Lines about the reading layer: one per reader, or a single line saying that the version has
no reading. -/
private def readingLines (readers : List (String × List (ParaId × LayerState))) : List String :=
  if readers.isEmpty then ["Layer reading: no reading."]
  else readers.map fun (reader, states) => layerLine s!"Layer reading of the reader {reader}" states

/-- The first paragraph that is stale or open for a reading, taking readers in order and then
paragraphs. Returns the reader, the paragraph and the state. -/
private def readingGap (readers : List (String × List (ParaId × LayerState))) :
    Option (String × ParaId × LayerState) :=
  readers.findSome? fun (reader, states) =>
    (states.find? fun (_, state) => state == .stale || state == .incomplete).map
      fun (para, state) => (reader, para, state)

/-- Lines about the syntax layer: one per reader, or a single line saying that the version has
no annotation. -/
private def syntaxLines (readers : List (String × List (ParaId × LayerState))) : List String :=
  if readers.isEmpty then ["Layer syntax: no annotation."]
  else readers.map fun (reader, states) => layerLine s!"Layer syntax of the reader {reader}" states

/-- The first annotation that is not current, taking readers in order and then paragraphs.
Returns the reader, the paragraph and the state. -/
private def syntaxGap (readers : List (String × List (ParaId × LayerState))) :
    Option (String × ParaId × LayerState) :=
  readers.findSome? fun (reader, states) =>
    (states.find? (·.2 != .current)).map fun (para, state) => (reader, para, state)

/-- The `doc_status` subcommand. -/
def docStatus : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    ("doc" :: "lexicon" :: "log" :: "records" :: "syntax" :: "readings" :: "intent" ::
      "profile" :: "proofs" :: "sources" :: Wire.documentFields)
  let docCursor ← fields.required "doc"
  let some handle := Wire.Handle.parse (← docCursor.string)
    | docCursor.mustBe "a handle such as \"essay-3f9a@v001\""
  let document ← fields.document
  let proofs ← fields.proofs
  let stamps ← wordStamps fields document
  let stored ← fields.annotations document
  let layer := Wire.currentAnnotations document.blocks stored
  let readers := syntaxStates stored layer document.blocks
  let version : NewVersion := {
    handle, source := document.source, parts := document.parts, lastId := document.lastId }
  let doc : Doc :=
    { Doc.of document.blocks (← fields.lexicon) (Wire.parsesOf layer) with
      sources := ← fields.sources }
  let readings := Wire.currentReadings document.blocks (← fields.readings)
  let found : Oblig.Asked := if readings.isEmpty then { raised := {}, bySyntax := [] }
    else Oblig.asked doc
  let read := readingStates readings found document.blocks
  let sheet := Wire.currentIntent document.blocks (← fields.storedIntent)
  let profile ← fields.profile?
  -- Tier T4 results for every reading, using the proof-file runs in the request. The T3
  -- labelling reads the verdicts.
  let known := Validity.validity doc found (Wire.runsOf proofs) (readings.map (·.1))
  let formal := known.filter (·.formal)
  let coherent := (profile.map fun own =>
    State.findingsOf (State.coherence doc found own (readings.map (·.1))
      (Validity.provedOf known))).getD []
  let run := Wire.StyleRun.withSource {
    packs := Style.packs
    settings := ← fields.settings (Style.rules.map (·.id))
    doc
    layer
    uptake := (Read.uptake doc found (sheet.map (·.1)) (readings.map (·.1))).findings ++
      coherent ++ known.flatMap (·.findings)
    readings := Read.wellFormed document.blocks (readings.map (·.1))
    log := ← fields.log } document.source document.parts
  let states := document.blocks.map fun block => (block.id, wordsState stamps block)
  let entries := run.entries
  let present := ["T0"] ++ (if layer.isEmpty then [] else ["T1"]) ++
    (if readings.isEmpty then [] else ["T2"]) ++
    (if readings.isEmpty || profile.isNone then [] else ["T3"]) ++
    (if formal.isEmpty then [] else ["T4"])
  let tiers := present.map fun tier =>
    let found := entries.filter (tierOf ·.finding == tier)
    (tier, found.length, (found.filter (·.status == .open)).length)
  let stillOpen := (entries.filter (·.status == .open)).length
  let next : Option String × String :=
    if states.any (·.2 != .current) then
      (some "doc_revise", "call doc_revise with the text of the draft. The next version has " ++
        "a current record for each paragraph.")
    else if let some (reader, para, state) := syntaxGap readers then
      (some "syntax_put",
       if state == .stale then
         s!"call syntax_put with a new annotation of {para} by the reader {reader}. The " ++
         "annotation of the workspace is stale: it is not a correct annotation of the words " ++
         "of the paragraph."
       else
         s!"call syntax_put with the annotation of {para} by the reader {reader}. The reader " ++
         "gave an annotation of other paragraphs, and not of this one.")
    else if let some (reader, para, state) := readingGap read then
      (some "reading_put",
       if state == .stale then
         s!"call reading_put with the items of {para} by the reader {reader} again. The " ++
         "stored items of the paragraph were for another text."
       else
         s!"call reading_put with the rest of the reading of {para} by the reader {reader}: " ++
         "an obligation of the paragraph has no answer.")
    else if let some waiting := formal.find? (!·.awaited.isEmpty) then
      (some "check",
       s!"call check with the tier T4 for the reader {waiting.reader}. " ++
       s!"{counted waiting.awaited.eraseDups.length "proof file"} of the reading " ++
       s!"{if waiting.awaited.eraseDups.length == 1 then "has" else "have"} no run, and the " ++
       "server then runs Lean.")
    else if stillOpen > 0 then
      (some "report", "call report to read each finding. Then record each decision with " ++
        "finding_set, or revise the draft and call doc_revise.")
    else (none, "no call. No finding is open, and this build has no check of a later tier.")
  let text :=
    [s!"Status of {handle}: {version.size}.", layerLine "Layer words" states] ++
    syntaxLines readers ++ readingLines read ++ [Read.sheetLine sheet] ++
    (tiers.map fun (tier, total, unresolved) =>
      let named := match profile with
        | some own => if tier == "T3" then s!", for the profile {own.name}" else ""
        | none => ""
      s!"Tier {tier}{named}: {counted total "finding"}" ++
        (if total == 0 then "." else s!", {unresolved} open.")) ++
    [s!"Next: {next.2}"]
  pure <| Json.mkObj <|
    [("doc", (handle.toString : Json)),
     ("paras", Json.arr (version.counts.map fun (block, count) =>
        Json.mkObj [("id", block.id.toString), ("kind", block.kind.name), ("words", count),
          ("layers", Json.mkObj
            [("words", ((wordsState stamps block).name : Json)),
             ("syntax", Json.mkObj (readers.filterMap fun (reader, found) =>
                (found.lookup block.id).map fun state => (reader, (state.name : Json)))),
             ("reading", Json.mkObj (read.filterMap fun (reader, found) =>
                (found.lookup block.id).map fun state => (reader, (state.name : Json))))])]).toArray),
     ("open_obligations", Json.arr (readings.map fun (reading, _) => Json.mkObj
        [("reader", reading.reader.id),
         ("open", ((Oblig.inScope reading found.obligations).filter fun obligation =>
            Oblig.stateOf reading obligation == .unanswered).length)]).toArray),
     ("intent_sheet", Wire.sheetJson sheet),
     ("tiers", Json.arr (tiers.map fun (tier, total, unresolved) => Json.mkObj
        [("tier", tier), ("findings", total), ("open", unresolved)]).toArray),
     ("text", "\n".intercalate text)] ++
    (profile.map fun own => ("profile", (own.name : Json))).toList ++
    (next.1.map fun tool => ("next", (tool : Json))).toList

end Baroco.Command
