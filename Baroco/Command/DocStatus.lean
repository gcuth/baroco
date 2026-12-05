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
# The subcommand `doc_status`

`doc_status` says where the work on a version of a document is: the layers
that each paragraph has, the layers that are stale, the number of findings
of each tier with the number of open findings, and the call to make next.

A layer record has a stamp: the SHA-256 of the text that it depends on. The
record of the words of a paragraph has the stamp of the text of the
paragraph. A record with another stamp is stale: it is the record of another
text, and it takes no part in a check.

A syntax annotation of a paragraph is the work of a reader, and it has no
stamp. It is current if it is a correct annotation of the words of the
paragraph, and stale if it is not. A reader who gave an annotation of some
paragraph has the state `absent` for each other paragraph with a word.

A reading of a reader reads the paragraphs in which it has a unit or an
answer. It is current for such a paragraph if it answers each obligation of
the paragraph, and open if an obligation has no answer. A paragraph whose
text is another text than the stored reading read is stale for the reading.
A reading has the state `absent` for each other paragraph with a word, which
is no gap: a reader can read a part of a document.

A gap in a layer comes before the findings: the next call is `doc_revise` for
a record of the words that is not current, then `syntax_put` for an annotation
of a reader that is not current, then `reading_put` for a paragraph that is
stale or open for a reading, then `report` for an open finding.

The findings are counted by tier. Tier T0 has the findings that need no
annotation. Tier T1 has the findings of the validation of the annotations,
and those of the rules that need the syntax layer; the response has this tier
if the version has a current annotation. Tier T2 has the findings of the
readings, and those of the style rules that need a reading; the response has
this tier if the version has a reading. A finding of a style rule that a
reading refines is in the tier of its rule. Tier T3
has the findings of the checks of the coherence of the text for a profile;
the response has this tier if the request has a profile and the version has
a reading.

The request can hold the registered source texts in the field `sources`, for
the rule `STY-Q02` (see `style_check`).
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
  /-- The reading of a reader has an obligation with no answer in the paragraph. The name on
  the wire is `open`. -/
  | incomplete
  /-- The version has no such record. -/
  | absent
  deriving DecidableEq, Repr

/-- The name of a state on the wire and in a text. -/
def LayerState.name : LayerState → String
  | .current => "current"
  | .stale => "stale"
  | .incomplete => "open"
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

/-- The line of text about a layer with the name `label`: the paragraphs of each state that
is not `current`, or the statement that each paragraph has a current record. -/
private def layerLine (label : String) (states : List (ParaId × LayerState)) : String :=
  let named (state : LayerState) : List String :=
    match (states.filter (·.2 == state)).map (·.1.toString) with
    | [] => []
    | ids => [s!"{state.name} for {", ".intercalate ids}"]
  match named .stale ++ named .incomplete ++ named .absent with
  | [] => s!"{label}: current for each paragraph."
  | faults => s!"{label}: {"; ".intercalate faults}."

/-- The state of the layer of syntax: for each reader with an annotation, in the order of
the names, the state of the annotation of each block that has a word. `stored` holds the
annotations of the version, and `layer` holds those of them that are current. -/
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

/-- The tier of a finding. Tier T4 has the findings of the checks of the validity of the
steps. Tier T3 has the findings of the checks of the coherence of a text. Tier T2 has the other findings of the readings, those of their comparisons, and those
of the style rules that need a reading. Tier T1 has the findings of the validation of an
annotation, the words to which two annotations give two heads (`DIFF-ATTACH`), and the
findings of the other rules that need the syntax layer. Each other finding of this build is
of tier T0. -/
private def tierOf (finding : Report.Finding) : String :=
  let needs (layer : Style.Needs) : Bool :=
    (Style.rules.find? (·.id == finding.check)).any (·.needs.contains layer)
  if Validity.checks.contains finding.check then "T4"
  else if State.checks.contains finding.check then "T3"
  else if finding.check == "DIFF-ATTACH" then "T1"
  else if ["READ-", "OBL-", "DIFF-"].any (finding.check.startsWith ·) || needs .reading then "T2"
  else if finding.check.startsWith "SYN-" || needs .syntax then "T1"
  else "T0"

/-- The state of the layer of the readings: for each reading, in the order of the names of
the readers, the state of each block that has a word. `found` has the obligations of the
document. -/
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

/-- The lines of text about the layer of the readings: one line for each reader, or one line
that says that the version has no reading. -/
private def readingLines (readers : List (String × List (ParaId × LayerState))) : List String :=
  if readers.isEmpty then ["Layer reading: no reading."]
  else readers.map fun (reader, states) => layerLine s!"Layer reading of the reader {reader}" states

/-- The first paragraph that is stale or open for a reading, in the order of the readers and
then of the paragraphs: the reader, the paragraph and the state. -/
private def readingGap (readers : List (String × List (ParaId × LayerState))) :
    Option (String × ParaId × LayerState) :=
  readers.findSome? fun (reader, states) =>
    (states.find? fun (_, state) => state == .stale || state == .incomplete).map
      fun (para, state) => (reader, para, state)

/-- The lines of text about the layer of syntax: one line for each reader, or one line that
says that the version has no annotation. -/
private def syntaxLines (readers : List (String × List (ParaId × LayerState))) : List String :=
  if readers.isEmpty then ["Layer syntax: no annotation."]
  else readers.map fun (reader, states) => layerLine s!"Layer syntax of the reader {reader}" states

/-- The first annotation that is not current, in the order of the readers and then of the
paragraphs: the reader, the paragraph and the state. -/
private def syntaxGap (readers : List (String × List (ParaId × LayerState))) :
    Option (String × ParaId × LayerState) :=
  readers.findSome? fun (reader, states) =>
    (states.find? (·.2 != .current)).map fun (para, state) => (reader, para, state)

/-- The subcommand `doc_status`. -/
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
  -- What tier T4 knows of each reading, with the runs of proof files of the request. The
  -- labelling of tier T3 reads the verdicts.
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
