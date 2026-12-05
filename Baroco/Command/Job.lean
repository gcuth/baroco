import Baroco.Wire.Handle
import Baroco.Wire.Job

/-!
# The subcommand `job`

`job` gives the state of the job of a certificate: the run of Lean on the
certificate file of a version (the specification, section 16). The
executable does not run Lean. The MCP server sends the record of the job
that the version has, and what it read of the run of Lean, if the run ended.

The state is `running`, `lost`, `certified`, `failed` or `stopped`. When the
run ended, the response has the certificate of the document, in the field
`certificate`: the server writes it to the file `cert/certificate.json`.
-/

namespace Baroco.Command

open Lean (Json)

/-- Is the text the handle of a job: the handle of a version, the character `#` and eight
hexadecimal digits in lower case? -/
def isJobId (text : String) : Bool :=
  match text.splitOn "#" with
  | [doc, digits] =>
    (Wire.Handle.parse doc).isSome && digits.length == 8 &&
    digits.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')
  | _ => false

/-- The subcommand `job`. -/
def job : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object ["job", "record", "run", "running"]
  let handle ← fields.required "job"
  let id ← handle.string
  unless isJobId id do
    handle.mustBe "the handle of a job, such as \"essay-3f9a@v001#1a2b3c4d\""
  let doc := (id.splitOn "#").headD ""
  let some record := fields.optional "record"
    | throw ⟨"unknown-job",
        s!"The version {doc} has no job of a certificate. Call certify for a reading of " ++
        "the version."⟩
  let found ← record.job
  unless found.id == id do
    throw ⟨"replaced-job",
      s!"The job {id} is not the last job of the version: a later call of certify made the " ++
      s!"job {found.id}. Call job with this handle."⟩
  let ended ← (fields.optional "run").mapM (·.ended)
  let running ← match fields.optional "running" with
    | some cursor => cursor.bool
    | none => pure false
  let state := found.stateOf ended running
  pure <| Json.mkObj <|
    [("text", ("\n".intercalate (found.lines ended running) : Json)),
     ("job", id),
     ("doc", found.doc),
     ("reader", found.reader),
     ("status", state.name)] ++
    match ended, fields.optional "run" with
    | some run, some cursor =>
      [("certificate",
        Wire.certificateJson found run
          ((cursor.value.getObjVal? "seconds").toOption.getD Json.null))]
    | _, _ => []

end Baroco.Command
