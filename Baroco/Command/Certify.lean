import Baroco.Cert.Gen
import Baroco.Wire.Annotations
import Baroco.Wire.Lexicon
import Baroco.Wire.Proofs
import Baroco.Wire.Reading

/-!
# The subcommand `certify`

`certify` writes the certificate file of a version of a document for the
reading of one reader (the specification, section 16). The file is Lean text.
The executable does not run Lean: the MCP server keeps the file in the
workspace and runs Lean on it.

The response has the text of the file in the field `cert`, the names of the
literals of the file, and each theorem of the file with the result that it
states. A reading with a fault of its form has no certificate.

The request can hold the runs of proof files that the server has, in the
field `proofs`, as a request of `check` does. A step that needs a proof has
its verdict from such a run, and the certificate file proves the step again.
A step with no verdict has no theorem: the field `omitted` says why.
-/

namespace Baroco.Command

open Lean (Json)

/-- The subcommand `certify`. -/
def certify : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    (["lexicon", "syntax", "readings", "reader", "proofs"] ++ Wire.documentFields)
  let document ← fields.document
  let layer := Wire.currentAnnotations document.blocks (← fields.annotations document)
  let lexicon ← fields.lexicon
  let current := Wire.currentReadings document.blocks (← fields.readings)
  let (reading, _) ← (← fields.required "reader").readingOf document.blocks current
  let subject : Cert.Subject := {
    source := document.source
    parts := document.parts
    lexicon
    documents := ← fields.lexiconNames
    settings := ← fields.settings (Style.rules.map (·.id))
    annotations := document.blocks.filterMap fun block =>
      (layer.find? (·.block.id == block.id)).map fun found =>
        (block.id, found.reader, found.sentences)
    reading
    runs := Wire.runsOf (← fields.proofs) }
  let names := (Cert.literals subject).map (·.name)
  let theorems := Cert.theorems subject
  let omitted := Cert.omitted subject
  let lines :=
    (s!"The certificate file of the reading of {reading.reader.id} has {names.length} " ++
     s!"literals and {theorems.length} theorems. Lean did not check the file yet.") ::
    (theorems.map fun item => s!"- {item.name}: {item.states}") ++
    omitted.map fun why => s!"- {why}"
  pure <| Json.mkObj
    [("text", "\n".intercalate lines),
     ("literals", Json.arr (names.map Json.str).toArray),
     ("theorems", Json.arr (theorems.map fun item =>
        Json.mkObj [("name", item.name), ("states", item.states)]).toArray),
     ("omitted", Json.arr (omitted.map Json.str).toArray),
     ("cert", Cert.file subject)]

end Baroco.Command
