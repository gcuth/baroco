import Baroco.Read.Wf
import Baroco.Wire.Lexicon
import Baroco.Wire.Reading
import Baroco.Wire.Style

/-!
# The subcommand `style_check`

`style_check` runs the style rules on a version of a document. The request
can name the packs that run; with no field `packs`, each pack runs. The
request can also name paragraphs: then the response lists the findings in
these paragraphs only, and the rules still read the whole document. The response
has the findings and the list of rules, each with the fact that it ran or the
layer that it needs. A finding has its id and its state from the findings log
of the request; the field `append` of the response holds the records of the
new findings for the log.

The request can hold the syntax annotations of the version, in the field
`syntax`. The rules then read the annotation in force for each paragraph, and
the response has the warnings and the notes of each current annotation.

The request can hold the readings of the version, in the field `readings`:
the record of each reader. A rule that a reading refines then reads the
document as each reader with a well-formed reading reads it. The response
does not have the findings of the readings themselves: `report` has them.

The request can hold the registered source texts, in the field `sources`: for
the citation key of a source, its text. The rule `STY-Q02` then compares the
quoted words of the document with the text of their source.
-/

namespace Baroco.Command

open Lean (Json)

/-- The subcommand `style_check`. -/
def styleCheck : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    ("lexicon" :: "log" :: "packs" :: "paras" :: "syntax" :: "readings" :: "sources" ::
      Wire.documentFields)
  let document ← fields.document
  let layer := Wire.currentAnnotations document.blocks (← fields.annotations document)
  let only ← (fields.optional "paras").mapM fun cursor => do
    pure ((← cursor.paragraphs document).map (·.id))
  let readings := (Wire.currentReadings document.blocks (← fields.readings)).map (·.1)
  let run := Wire.StyleRun.withWaivers (parts := document.parts) {
    packs := ← fields.packs
    only
    settings := ← fields.settings (Style.rules.map (·.id))
    doc := { Doc.of document.blocks (← fields.lexicon) (Wire.parsesOf layer) with
             sources := ← fields.sources }
    layer
    readings := Read.wellFormed document.blocks readings
    log := ← fields.log }
  let (lines, result) := run.response run.current
  pure <| Json.mkObj (("text", ("\n".intercalate lines : Json)) :: result)

end Baroco.Command
