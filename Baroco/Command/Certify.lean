import Baroco.Cert.Gen
import Baroco.Wire.Annotations
import Baroco.Wire.Handle
import Baroco.Wire.Job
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

The run of Lean on the file is a job. The response has the handle of the
job in the field `job`, and the record of the job in the field `job_record`: the
server keeps the record, and sends it to the subcommand `job`.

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

/-- The SHA-256 of a JSON value: of its text with no space, and with the fields of each
object in the order of their names. A field that the request does not have is `null`. -/
private def hashOf (value : Option Json) : String :=
  Wire.sha256 (value.getD Json.null).compress

/-- The subcommand `certify`. `version` is the version of the executable. -/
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
