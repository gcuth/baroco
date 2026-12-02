import Baroco.Wire.Envelope

/-!
# Reading the fields of a request

A subcommand names the fields that it reads. A request with another field is
rejected, so a misspelt field is not ignored.
-/

namespace Baroco.Wire

open Lean (Json)

/-- A rejection for a request that has the right schema and the wrong content. -/
def badRequest (message : String) : Rejection := ⟨"bad-request", message⟩

/-- A list of field names for a message: `"a", "b"`. -/
private def quoted (names : List String) : String :=
  ", ".intercalate (names.map fun name => s!"\"{name}\"")

/-- Reject `request` if it has a field that is not in `known`. -/
def onlyFields (known : List String) (request : Json) : Except Rejection Unit :=
  match request with
  | .obj fields =>
    let unknown := fields.keys.filter (!known.contains ·)
    if unknown.isEmpty then pure ()
    else throw <| badRequest <|
      s!"The request has the unknown field{if unknown.length == 1 then "" else "s"} " ++
      s!"{quoted unknown}. The fields of this subcommand are: {quoted known}."
  | _ => throw <| badRequest "The request is not a JSON object. Send one JSON object."

/-- The string in the field `name`, or `none` if the field is absent or `null`. -/
def optString (request : Json) (name : String) : Except Rejection (Option String) :=
  match request.getObjVal? name with
  | .error _ | .ok .null => pure none
  | .ok (.str value) => pure (some value)
  | .ok _ => throw <| badRequest s!"The field \"{name}\" must be a string."

end Baroco.Wire
