import Baroco.Counted
import Baroco.Oblig.Gen
import Baroco.Wire.Annotations
import Baroco.Wire.Intent
import Baroco.Wire.Lexicon
import Baroco.Wire.Log

/-!
# The `intent_put` subcommand

`intent_put` accepts the author's intent sheet for a version of a document: the thesis, the
claims, the referents, the opponents and the terms. Every part is optional. The sheet in a
request is the whole sheet, and it replaces the sheet in the workspace.

A malformed sheet returns `accepted: false`: an id that names two things, a name that names
nothing, or words that the document does not contain. The findings say what to correct. They
have no id, and the workspace does not store the sheet.

Otherwise the sheet is accepted. The response then carries the record for the workspace file in
the `intent` field, with the stamp of every paragraph whose words the sheet names. The request
may carry the stored record in the same field, and the response then says whether the sheet
changed.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Oblig
open Baroco.Read

/-- The `intent_put` subcommand. -/
def intentPut : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    (["lexicon", "syntax", "intent"] ++ Wire.intentFields ++ Wire.documentFields)
  let document ← fields.document
  let lexicon ← fields.lexicon
  let layer := Wire.currentAnnotations document.blocks (← fields.annotations document)
  let sent ← fields.intent
  let before ← fields.storedIntent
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
