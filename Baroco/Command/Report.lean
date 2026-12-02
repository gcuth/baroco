import Baroco.Wire.Document
import Baroco.Wire.Handle
import Baroco.Wire.Lexicon
import Baroco.Wire.Report

/-!
# The subcommand `report`

`report` gives every current finding of a version of a document, as Markdown
or as JSON. Each pack runs. The other subcommands list 30 findings at most; `report` lists all
of them.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Report

/-- The subcommand `report`. `version` is the version of the executable. -/
def report (version : String) : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    ("doc" :: "lexicon" :: "log" :: "format" :: "min_severity" :: "syntax" ::
      Wire.documentFields)
  let docCursor ← fields.required "doc"
  let some handle := Wire.Handle.parse (← docCursor.string)
    | docCursor.mustBe "a handle such as \"essay-3f9a@v001\""
  let document ← fields.document
  let layer := Wire.currentAnnotations document.blocks (← fields.annotations document)
  let run := Wire.StyleRun.withSource {
    packs := Style.packs
    settings := ← fields.settings (Style.rules.map (·.id))
    doc := Style.Doc.of document.blocks (← fields.lexicon) (Wire.parsesOf layer)
    layer
    log := ← fields.log } document.source document.parts
  let formatCursor ← fields.required "format"
  let format ← formatCursor.string
  unless ["markdown", "json"].contains format do
    formatCursor.mustBe "\"markdown\" or \"json\""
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
    run }
  let summary :=
    s!"Report for {report.doc}: {report.shown.length} " ++
    s!"finding{if report.shown.length == 1 then "" else "s"}, {report.stillOpen} open."
  pure <| Json.mkObj <|
    [("format", (format : Json)),
     ("append", Json.arr ((report.entries.filter (·.isNew)).map
        (Wire.encodeEntry report.blocks)).toArray)] ++
    (if format == "markdown" then [("text", (renderMarkdown report : Json))]
     else [("text", (summary : Json)), ("report", Wire.encodeReport report)])

end Baroco.Command
