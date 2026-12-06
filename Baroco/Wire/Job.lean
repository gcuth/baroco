import Baroco.Cert.Job
import Baroco.Wire.Decode

/-!
# Certificate job format

A job record lives in a version's `cert/job.json`: `certify` returns it and the MCP server
writes it. The server later sends it back to `job`, together with what it observed of the
Lean run on the certificate file: whether Lean accepted the file, whether the run hit its time
limit, the axioms Lean printed for each theorem, the run time, and the start of the output.

Once the run has ended, `job` returns the document's certificate: the job record together
with the job state, the state and axioms of each theorem, the axioms of the whole file, the
run time, and the result of the kernel checker's replay of the file, if the server started
one. The server writes the certificate to `cert/certificate.json`.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Cert

/-- Encodes name-value pairs as a JSON object of strings. -/
private def pairsJson (pairs : List (String × String)) : Json :=
  Json.mkObj (pairs.map fun (name, value) => (name, (value : Json)))

/-- Encodes a job record. -/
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

/-- Decodes the job record at a cursor. -/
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

/-- Decodes a non-negative number of seconds at a cursor, rounded to the nearest tenth, and
returns it in tenths of a second. -/
private def tenths (cursor : Cursor) : Decoded Nat :=
  match cursor.value with
  | .num number =>
    if number.mantissa < 0 then cursor.mustBe "a number of seconds that is not negative"
    else
      let unit := 10 ^ number.exponent
      pure ((2 * number.mantissa.toNat * 10 + unit) / (2 * unit))
  | _ => cursor.mustBe "a number of seconds"

/-- Wire names of the replay results. -/
private def replayNames : List String := ["passed", "failed", "stopped", "absent"]

/-- Decodes, at a cursor, the kernel checker's replay of a certificate file. -/
private def replay (cursor : Cursor) : Decoded Replay := do
  let fields ← cursor.object ["status", "seconds", "output"]
  let result ← closed
    (fun name => [Replayed.passed, .failed, .stopped, .absent].find? (·.name == name))
    replayNames (← fields.required "status")
  pure {
    result
    tenths := ← tenths (← fields.required "seconds")
    output := ← (← fields.required "output").string }

/-- Decodes, at a cursor, what the server observed when a Lean run on a certificate file
ended. -/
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

/-- Encodes the document's certificate: the record of `job` combined with what the ended run
reports about the file. `seconds` is the run time exactly as the server sent it. -/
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
