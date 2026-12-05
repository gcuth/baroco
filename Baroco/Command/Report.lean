import Baroco.Read.Check
import Baroco.Report.Argdown
import Baroco.Validity.Check
import Baroco.Wire.Annotations
import Baroco.Wire.Document
import Baroco.Wire.Handle
import Baroco.Wire.Lexicon
import Baroco.Wire.Profile
import Baroco.Wire.Proofs
import Baroco.Wire.Report

/-!
# The subcommand `report`

`report` gives every current finding of a version of a document, as Markdown
or as JSON. With the format `argdown`, it gives the argument map of each
well-formed reading of the version as an Argdown document, and no finding. Each pack runs. The other subcommands list 30 findings at most; `report` lists all
of them. The report also names the syntax annotations of the version with their states, and
the words that the lexicon audit asks about.

The request can hold the readings of the version, in the field `readings`:
the record of each reader. The findings of each reading are then findings of
the report (tier T2), and the report has the numbers of each reading and the
record of each reader. The items of a stale paragraph of a reading take no
part in a check. A style rule that a reading refines reads the document as
each reader with a well-formed reading reads it.

The request can hold the document of a profile, in the field `profile`. The
findings of the checks of the coherence of the text for this profile are then
findings of the report (tier T3), for each well-formed reading. Without a
profile, the report says that the tier did not run.

The request can hold the registered source texts in the field `sources`, for
the rule `STY-Q02` (see `style_check`).
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Report

/-- The subcommand `report`. `version` is the version of the executable. -/
def report (version : String) : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    ("doc" :: "lexicon" :: "log" :: "format" :: "min_severity" :: "syntax" :: "readings" ::
      "intent" :: "profile" :: "proofs" :: "sources" :: Wire.documentFields)
  let docCursor ← fields.required "doc"
  let some handle := Wire.Handle.parse (← docCursor.string)
    | docCursor.mustBe "a handle such as \"essay-3f9a@v001\""
  let document ← fields.document
  let proofs ← fields.proofs
  let stored := (Wire.annotationsFor document.blocks (← fields.annotations document)).map
    fun (annotation, block) => (annotation, block, annotation.current block)
  let layer := stored.filterMap (·.2.2)
  let doc : Doc :=
    { Doc.of document.blocks (← fields.lexicon) (Wire.parsesOf layer) with
      sources := ← fields.sources }
  let asked := Oblig.asked doc
  let readings := Wire.currentReadings document.blocks (← fields.readings)
  let sheet := Wire.currentIntent document.blocks (← fields.storedIntent)
  let uptake := Read.uptake doc asked (sheet.map (·.1)) (readings.map (·.1))
  -- What tier T4 knows of each reading, with the runs of proof files of the request. The
  -- labelling of tier T3 reads the verdicts.
  let known := Validity.validity doc asked (Wire.runsOf proofs) (readings.map (·.1))
  let coherence := (← fields.profile?).map fun profile =>
    (profile.name,
     State.coherence doc asked profile (readings.map (·.1)) (Validity.provedOf known))
  let run := Wire.StyleRun.withSource {
    packs := Style.packs
    settings := ← fields.settings (Style.rules.map (·.id))
    doc
    layer
    uptake := uptake.findings ++
      ((coherence.map fun (_, found) => State.findingsOf found).getD []) ++
      known.flatMap (·.findings)
    readings := Read.wellFormed document.blocks (readings.map (·.1))
    log := ← fields.log } document.source document.parts
  let formatCursor ← fields.required "format"
  let format ← formatCursor.string
  unless ["markdown", "json", "argdown"].contains format do
    formatCursor.mustBe "\"markdown\", \"json\" or \"argdown\""
  let floor ← match fields.optional "min_severity" with
    | none => pure Severity.note
    | some cursor => do
      let some severity := Severity.parse (← cursor.string)
        | cursor.mustBe "\"error\", \"warn\" or \"note\""
      pure severity
  let report : Content := {
    doc := handle.toString
    version
    sha := Wire.sha256Chars document.source
    blocks := document.blocks
    entries := run.entries
    floor
    run
    asked
    readings
    sheet
    comparisons := uptake.comparisons
    coherence
    validity := known
    annotations := stored.map fun (annotation, block, current) =>
      (annotation.reader, block.id, current.isSome) }
  let summary :=
    s!"Report for {report.doc}: {report.shown.length} " ++
    s!"finding{if report.shown.length == 1 then "" else "s"}, {report.stillOpen} open."
  pure <| Json.mkObj <|
    [("format", (format : Json)),
     ("append", Json.arr ((report.entries.filter (·.isNew)).map
        (Wire.encodeEntry report.blocks)).toArray)] ++
    (if format == "markdown" then [("text", (renderMarkdown report : Json))]
     else if format == "argdown" then
       [("text", (renderArgdown report.doc
          (Read.wellFormed document.blocks (readings.map (·.1))) : Json))]
     else [("text", (summary : Json)), ("report", Wire.encodeReport report)])

end Baroco.Command
