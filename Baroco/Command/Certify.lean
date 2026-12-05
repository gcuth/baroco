import Baroco.Cert.Gen
import Baroco.Wire.Annotations
import Baroco.Wire.Lexicon
import Baroco.Wire.Profile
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

The request can hold the documents of profiles, in the field `profiles`. The
file then has the findings of the checks of the coherence of the text for
the reader of each profile.
-/

namespace Baroco.Command

open Lean (Json)

/-- The profiles in the field `profiles` of a request: a list of documents of profiles, each
with a name of its own. A request with no such field has no profile. -/
private def profilesOf (fields : Wire.Fields) : Wire.Decoded (List State.Profile) :=
  match fields.optional "profiles" with
  | none => pure []
  | some cursor => do
    let items ← cursor.array
    let profiles ← items.mapM (·.profile)
    for (item, index) in items.zipIdx do
      let name := ((profiles[index]?).map (·.name)).getD ""
      if ((profiles.take index).map (·.name)).contains name then
        throw ⟨"repeated-profile",
          s!"The field \"{item.path}\" has a second profile with the name \"{name}\". Give " ++
          "each profile one time."⟩
    pure profiles

/-- The subcommand `certify`. -/
def certify : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    (["lexicon", "syntax", "readings", "reader", "proofs", "profiles"] ++ Wire.documentFields)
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
    runs := Wire.runsOf (← fields.proofs)
    profiles := ← profilesOf fields }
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
