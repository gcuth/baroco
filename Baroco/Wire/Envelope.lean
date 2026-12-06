import Lean.Data.Json

/-!
# Request and response envelope

Every request and every response is one JSON object that carries the schema id in the field
`schema`. The response to a rejected request has the field `error`, which holds a code and a
message that says how to correct the request.
-/

namespace Baroco.Wire

open Lean (Json)

/--
The id of the wire schema.

The id changes only when a released wire format changes. A request with a
different id is rejected.
-/
def schemaId : String := "baroco/0.1"

/-- A rejected request. -/
structure Rejection where
  /-- A short, stable name for the kind of fault, such as `bad-json`. -/
  code : String
  /-- Text that says how to correct the request. -/
  message : String
  deriving DecidableEq, Repr

/-- Rejection for a request that has the right schema id but is malformed. -/
def badRequest (message : String) : Rejection := ⟨"bad-request", message⟩

/-- A subcommand: a function from the fields of a request to the fields of a result. -/
abbrev Handler := Json → Except Rejection Json

/-- Parses the request in `input`, checks its schema id, and returns its fields without the
field `schema`. -/
def openRequest (input : String) : Except Rejection Json :=
  match Json.parse input with
  | .error problem =>
    throw ⟨"bad-json", s!"The request is not JSON ({problem}). Send one JSON object."⟩
  | .ok (.obj fields) =>
    match fields.get? "schema" with
    | some (.str id) =>
      if id == schemaId then pure (.obj (fields.erase "schema"))
      else throw ⟨"bad-schema",
        s!"The request has the schema id \"{id}\". This build reads \"{schemaId}\". " ++
        s!"Set the field \"schema\" to \"{schemaId}\"."⟩
    | _ => throw ⟨"bad-schema",
        s!"The request has no schema id. Set the field \"schema\" to \"{schemaId}\"."⟩
  | .ok _ => throw ⟨"bad-request", "The request is not a JSON object. Send one JSON object."⟩

/-- Wraps a result as a response by adding the schema id. A result that is not an object goes
in the field `result`. -/
def sealResult (result : Json) : Json :=
  match result with
  | .obj fields => .obj (fields.insert "schema" schemaId)
  | other => Json.mkObj [("schema", schemaId), ("result", other)]

/-- The response for a rejected request. -/
def sealRejection (rejection : Rejection) : Json :=
  Json.mkObj [
    ("schema", schemaId),
    ("error", Json.mkObj [("code", rejection.code), ("message", rejection.message)])]

end Baroco.Wire
