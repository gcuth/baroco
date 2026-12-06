import Baroco.Wire.Handle
import Baroco.Wire.Job

/-!
# The `job` subcommand

`job` reports the state of a certificate job: the run of Lean on the certificate file of a
version. The executable does not run Lean. The MCP server sends the version's job record and,
if the run has ended, what it read from the run.

The state is `running`, `lost`, `certified`, `failed` or `stopped`. Once the run has ended, the
response carries the document's certificate in the `certificate` field, and the server writes
it to `cert/certificate.json`.
-/

namespace Baroco.Command

open Lean (Json)

/-- Whether `text` is a job handle: a version handle, the character `#`, and eight lowercase
hexadecimal digits. -/
def isJobId (text : String) : Bool :=
  match text.splitOn "#" with
  | [doc, digits] =>
    (Wire.Handle.parse doc).isSome && digits.length == 8 &&
    digits.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')
  | _ => false

/-- The `job` subcommand. -/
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
