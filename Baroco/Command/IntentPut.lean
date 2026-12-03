import Baroco.Counted
import Baroco.Oblig.Gen
import Baroco.Wire.Annotations
import Baroco.Wire.Intent
import Baroco.Wire.Lexicon
import Baroco.Wire.Log

/-!
# The subcommand `intent_put`

`intent_put` takes the intent sheet of the author for a version of a
document: the thesis, the claims, the referents, the opponents and the terms.
Each part is optional. The sheet of a request is the whole sheet: it takes
the place of the sheet that the workspace has.

A sheet with an error of its form is a result with `accepted: false`: an id
that names two things, a name that names nothing, or words that the
document does not have. The findings say what to correct. They have no id,
and the workspace does not store the sheet.

A sheet with no such error is accepted. The response then has the record for
the file of the workspace, in the field `intent`, with the stamp of each
paragraph whose words the sheet names. The request can hold the stored
record in the same field: the response then says if the sheet changed.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Oblig
open Baroco.Read

/-- The subcommand `intent_put`. -/
def intentPut : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    (["lexicon", "syntax", "intent"] ++ Wire.intentFields ++ Wire.documentFields)
  let document ← fields.document
  let lexicon ← fields.lexicon
  let layer := Wire.currentAnnotations document.blocks (← fields.annotations document)
  let sent ← fields.intent
  let before ← (fields.optional "intent").mapM (·.storedIntent)
  let doc := Doc.of document.blocks lexicon (Wire.parsesOf layer)
  let refs := ((Oblig.gen doc).obligations.filter (·.kind == .ref)).map (·.key)
  let errors := sent.validate document.blocks refs
  if !errors.isEmpty then
    let (found, lines) := Wire.rejectedFindings document.blocks errors
    pure <| Json.mkObj <|
      [("accepted", (false : Json)),
       ("text", ("\n".intercalate <|
          (s!"Rejected the intent sheet: {counted errors.length "error"}. Correct the sheet " ++
           "and send it again.") :: lines : Json))] ++ found
  else
    let record := sent.stamped (Wire.stampOf document.blocks)
    let changed := before != some record
    pure <| Json.mkObj
      [("accepted", (true : Json)), ("changed", (changed : Json)),
       ("counts", Wire.intentCounts sent),
       ("intent", Wire.storedIntentJson record),
       ("text", (s!"Accepted the intent sheet{if changed then "" else ", with no change"}: " ++
          s!"{sent.sizeText}." : Json))]

end Baroco.Command
