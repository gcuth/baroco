import Baroco.Cert.Job
import Baroco.Wire.Decode

/-!
# The wire format of the job of a certificate

The record of a job is the file `cert/job.json` of a version: `certify`
gives it, and the MCP server writes it. The server sends it back to `job`
with what it read of the run of Lean on the certificate file: if Lean
accepted the file, if the run used its time, the axioms that Lean printed
for each theorem, the time of the run, and the start of its output.

When the run ended, `job` gives the certificate of the document: the record
of the job with the state of the job, the state and the axioms of each
theorem, the axioms of the file, the time of the run, and the result of the
replay of the file by the kernel checker, if the server started one. The
server writes it to the file `cert/certificate.json`.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Cert

/-- The names of two things as a JSON object of strings. -/
private def pairsJson (pairs : List (String × String)) : Json :=
  Json.mkObj (pairs.map fun (name, value) => (name, (value : Json)))

/-- The record of a job. -/
def jobJson (job : Job) : Json :=
  Json.mkObj [
    ("schema", schemaId),
    ("id", job.id),
    ("doc", job.doc),
    ("reader", job.reader),
    ("baroco", job.baroco),
    ("lean", job.lean),
    ("hashes", pairsJson job.hashes),
    ("theorems", Json.arr (job.theorems.map fun (name, states) =>
      Json.mkObj [("name", name), ("states", states)]).toArray),
    ("omitted", Json.arr (job.omitted.map Json.str).toArray)]

/-- The record of a job at a cursor. -/
def Cursor.job (cursor : Cursor) : Decoded Job := do
  let fields ← cursor.object
    ["schema", "id", "doc", "reader", "baroco", "lean", "hashes", "theorems", "omitted"]
  let schema ← fields.required "schema"
  unless (← schema.string) == schemaId do
    schema.mustBe s!"\"{schemaId}\""
  let text (name : String) : Decoded String := do (← fields.required name).string
  let hashes ← (← fields.required "hashes").anyObject
  let theorems ← (← (← fields.required "theorems").array).mapM fun item => do
    let parts ← item.object ["name", "states"]
    pure (← (← parts.required "name").string, ← (← parts.required "states").string)
  pure {
    id := ← text "id"
    doc := ← text "doc"
    reader := ← text "reader"
    baroco := ← text "baroco"
    lean := ← text "lean"
    hashes := ← hashes.fields.toList.mapM fun (name, _) => do
      pure (name, ← (← hashes.required name).string)
    theorems
    omitted := ← (← (← fields.required "omitted").array).mapM (·.string) }

/-- The time at a cursor, in tenths of a second: a number of seconds that is not negative,
to the nearest tenth. -/
private def tenths (cursor : Cursor) : Decoded Nat :=
  match cursor.value with
  | .num number =>
    if number.mantissa < 0 then cursor.mustBe "a number of seconds that is not negative"
    else
      let unit := 10 ^ number.exponent
      pure ((2 * number.mantissa.toNat * 10 + unit) / (2 * unit))
  | _ => cursor.mustBe "a number of seconds"

/-- The names of the results of a replay. -/
private def replayNames : List String := ["passed", "failed", "stopped", "absent"]

/-- The replay of a certificate file by the kernel checker, at a cursor. -/
private def replay (cursor : Cursor) : Decoded Replay := do
  let fields ← cursor.object ["status", "seconds", "output"]
  let result ← closed
    (fun name => [Replayed.passed, .failed, .stopped, .absent].find? (·.name == name))
    replayNames (← fields.required "status")
  pure {
    result
    tenths := ← tenths (← fields.required "seconds")
    output := ← (← fields.required "output").string }

/-- The end of a run of Lean on a certificate file, at a cursor. -/
def Cursor.ended (cursor : Cursor) : Decoded Ended := do
  let fields ← cursor.object ["elaborated", "stopped", "axioms", "seconds", "output", "replay"]
  let printed ← (← fields.required "axioms").anyObject
  let axioms ← printed.fields.toList.mapM fun (name, _) => do
    pure (name, ← (← (← printed.required name).array).mapM (·.string))
  pure {
    run := {
      elaborated := ← (← fields.required "elaborated").bool
      stopped := ← (← fields.required "stopped").bool
      axioms }
    tenths := ← tenths (← fields.required "seconds")
    output := ← (← fields.required "output").string
    replay := ← (fields.optional "replay").mapM replay }

/-- The certificate of a document: the record of the job `job`, with what the run `ended`
says of the file. `seconds` is the time of the run, as the server gave it. -/
def certificateJson (job : Job) (ended : Ended) (seconds : Json) : Json :=
  let run := ended.run
  let used := (job.names.flatMap fun name => match run.statusOf name with
    | .proved axioms => axioms
    | .forbidden _ | .unchecked => []).eraseDups
  Json.mkObj [
    ("schema", schemaId),
    ("job", job.id),
    ("doc", job.doc),
    ("reader", job.reader),
    ("status", (job.stateOf (some ended) false).name),
    ("baroco", job.baroco),
    ("lean", job.lean),
    ("hashes", pairsJson job.hashes),
    ("theorems", Json.arr (job.theorems.map fun (name, states) =>
      let status := run.statusOf name
      Json.mkObj [
        ("name", name), ("states", states), ("status", status.name),
        ("axioms", Json.arr ((match status with
          | .proved axioms | .forbidden axioms => axioms
          | .unchecked => []).map Json.str).toArray)]).toArray),
    ("omitted", Json.arr (job.omitted.map Json.str).toArray),
    ("axioms", Json.arr (used.map Json.str).toArray),
    ("seconds", seconds),
    ("replay", match ended.replay with
      | some found => (found.result.name : Json)
      | none => Json.null)]

end Baroco.Wire
