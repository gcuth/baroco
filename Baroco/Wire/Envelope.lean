import Lean.Data.Json

/-!
# The envelope of requests and responses

A request is one JSON object. A response is one JSON object. Each carries the
schema id in the field `schema`. The response for a rejected request has the
field `error`, with a code and a message that says how to correct the request.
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

/-- A rejection for a request that has the right schema id and not the right form. -/
def badRequest (message : String) : Rejection := ⟨"bad-request", message⟩

/-- A subcommand: a function from the fields of a request to the fields of a result. -/
abbrev Handler := Json → Except Rejection Json

/-- The fields of the request in `input`, without the field `schema`. -/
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

/-- The response for a result. A result that is not an object becomes the field `result`. -/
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
