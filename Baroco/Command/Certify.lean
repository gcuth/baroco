import Baroco.Cert.Gen
import Baroco.Wire.Annotations
import Baroco.Wire.Handle
import Baroco.Wire.Job
import Baroco.Wire.Lexicon
import Baroco.Wire.Profile
import Baroco.Wire.Proofs
import Baroco.Wire.Reading

/-!
# The `certify` subcommand

`certify` writes the certificate file for one reader's reading of a version of a document. The
file is Lean text. The executable does not run Lean: the MCP server stores the file in the
workspace and runs Lean on it.

The response contains the file's text in `cert`, the names of the file's literals, and every
theorem in the file with the result it states. A malformed reading gets no certificate.

Running Lean on the file is a job. The response carries the job's handle in `job` and its record
in `job_record`; the server keeps the record and passes it to the `job` subcommand.

Like a `check` request, the request may carry the runs of the proof files that the server holds,
in `proofs`. A step that needs a proof takes its verdict from such a run, and the certificate
file proves the step again. A step without a verdict gets no theorem, and the `omitted` field
says why.

The request may also carry profile documents in `profiles`. The file then contains the coherence
findings for the assumed reader of each profile.
-/

namespace Baroco.Command

open Lean (Json)

/-- Parses the `profiles` field of a request: a list of profile documents with distinct names.
A request without the field has no profiles. -/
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

/-- SHA-256 of a JSON value, computed over its text without spaces and with every object's
fields sorted by name. A field missing from the request hashes as `null`. -/
private def hashOf (value : Option Json) : String :=
  Wire.sha256 (value.getD Json.null).compress

/-- The `certify` subcommand. `version` is the executable's version. -/
def certify (version : String) : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    (["doc", "lexicon", "syntax", "readings", "reader", "proofs", "profiles"] ++
      Wire.documentFields)
  let docCursor ← fields.required "doc"
  let some handle := Wire.Handle.parse (← docCursor.string)
    | docCursor.mustBe "a handle such as \"essay-3f9a@v001\""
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
  let cert := Cert.file subject
  let field (name : String) : Option Json := (fields.optional name).map (·.value)
  let record : Cert.Job := {
    id := Cert.jobId handle.toString cert
    doc := handle.toString
    reader := reading.reader.id
    baroco := version
    lean := Lean.versionString
    hashes :=
      [("source", Wire.sha256Chars document.source),
       ("blocks", hashOf (field "blocks")),
       ("lexicon", hashOf (field "lexicon")),
       ("syntax", hashOf (field "syntax")),
       ("reading", hashOf ((field "readings").bind fun readings =>
          (readings.getObjVal? reading.reader.id).toOption)),
       ("profiles", hashOf (field "profiles")),
       ("cert", Wire.sha256 cert)]
    theorems := theorems.map fun item => (item.name, item.states)
    omitted }
  let lines :=
    (s!"The certificate file of {record.doc} for the reading of {record.reader} has " ++
     s!"{names.length} literals and {theorems.length} theorems.") ::
    (theorems.map fun item => s!"- {item.name}: {item.states}") ++
    (omitted.map fun why => s!"- {why}") ++
    ["Lean did not check the file yet. The MCP server runs Lean on it: call job with the " ++
     s!"handle {record.id} for the result."]
  pure <| Json.mkObj
    [("text", "\n".intercalate lines),
     ("job", record.id),
     ("literals", Json.arr (names.map Json.str).toArray),
     ("theorems", Json.arr (theorems.map fun item =>
        Json.mkObj [("name", item.name), ("states", item.states)]).toArray),
     ("omitted", Json.arr (omitted.map Json.str).toArray),
     ("job_record", Wire.jobJson record),
     ("cert", cert)]

end Baroco.Command
