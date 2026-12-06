import Baroco.Wire.Envelope

/-!
# JSON decoding

A decoder turns a JSON value into a Lean value, or rejects the request with a message that
says where the fault is and what must be there instead. Decoders are strict: an object with a
field the decoder does not know is a fault, so a misspelt field is never silently ignored.

A malformed value is rejected with the code `bad-request`. The schema files describe the same
shapes, so such a request also violates its schema.
-/

namespace Baroco.Wire

open Lean (Json)

/-- The result of a decoder: a value, or a rejection that says how to correct the request. -/
abbrev Decoded := Except Rejection

/-- A JSON value and its path in the request. -/
structure Cursor where
  /-- Path of the value, such as `blocks[2].start`. The request itself has the path `""`. -/
  path : String
  /-- The value. -/
  value : Json

/-- The fields of a JSON object, with the object's path. -/
structure Fields where
  /-- Path of the object. -/
  path : String
  /-- The fields. -/
  fields : Std.TreeMap.Raw String Json

/-- Cursor at the root of a request. -/
def Cursor.top (request : Json) : Cursor := { path := "", value := request }

/-- Formats names for a message: `"a", "b"`. -/
private def quoted (names : List String) : String :=
  ", ".intercalate (names.map fun name => s!"\"{name}\"")

/-- Names the value at `path` as the subject of a sentence. -/
private def subject (path : String) : String :=
  if path.isEmpty then "The request" else s!"The value at \"{path}\""

/-- Formats names as a choice for a message: `"a", "b" or "c"`. -/
def alternatives (names : List String) : String :=
  let quoted := names.map fun name => s!"\"{name}\""
  match quoted.reverse with
  | [] => ""
  | [only] => only
  | last :: before => s!"{", ".intercalate before.reverse} or {last}"

/-- Rejects the value at a cursor with a message that it must be `expected`. -/
def Cursor.mustBe {α : Type} (cursor : Cursor) (expected : String) : Decoded α :=
  throw <| badRequest <|
    if cursor.path.isEmpty then s!"The request must be {expected}."
    else s!"The field \"{cursor.path}\" must be {expected}."

/-- The fields of the object at a cursor. A field that is not in `known` is rejected. -/
def Cursor.object (cursor : Cursor) (known : List String) : Decoded Fields :=
  match cursor.value with
  | .obj fields =>
    let unknown := fields.keys.filter (!known.contains ·)
    if unknown.isEmpty then pure { path := cursor.path, fields }
    else
      let listed := if cursor.path.isEmpty then "The fields of this subcommand are" else "Its fields are"
      throw <| badRequest <|
        s!"{subject cursor.path} has the unknown field{if unknown.length == 1 then "" else "s"} " ++
        s!"{quoted unknown}. {listed}: {quoted known}."
  | _ => cursor.mustBe "an object"

/-- The fields of the object at a cursor, accepting any field. Use it only for a record that
the executable wrote itself, when a decoder needs only part of it. -/
def Cursor.anyObject (cursor : Cursor) : Decoded Fields :=
  match cursor.value with
  | .obj fields => pure { path := cursor.path, fields }
  | _ => cursor.mustBe "an object"

/-- Path of the field `name` in the object at `path`. -/
private def fieldPath (path name : String) : String :=
  if path.isEmpty then name else s!"{path}.{name}"

/-- The field `name`, which must be present. -/
def Fields.required (fields : Fields) (name : String) : Decoded Cursor :=
  match fields.fields.get? name with
  | some value => pure { path := fieldPath fields.path name, value }
  | none => throw <| badRequest s!"{subject fields.path} has no field \"{name}\"."

/-- The field `name`, or `none` if the field is absent or `null`. -/
def Fields.optional (fields : Fields) (name : String) : Option Cursor :=
  match fields.fields.get? name with
  | none | some .null => none
  | some value => some { path := fieldPath fields.path name, value }

/-- The string at a cursor. -/
def Cursor.string (cursor : Cursor) : Decoded String :=
  match cursor.value with
  | .str value => pure value
  | _ => cursor.mustBe "a string"

/-- The natural number at a cursor. -/
def Cursor.nat (cursor : Cursor) : Decoded Nat :=
  match cursor.value.getNat? with
  | .ok value => pure value
  | .error _ => cursor.mustBe "a whole number that is not negative"

/-- The Boolean at a cursor. -/
def Cursor.bool (cursor : Cursor) : Decoded Bool :=
  match cursor.value with
  | .bool value => pure value
  | _ => cursor.mustBe "true or false"

/-- Decodes a name from a closed list at a cursor: `parse` maps a name to its value, and
`names` lists the accepted names for the error message. -/
def closed {α : Type} (parse : String → Option α) (names : List String) (cursor : Cursor) :
    Decoded α := do
  match parse (← cursor.string) with
  | some value => pure value
  | none => cursor.mustBe (alternatives names)

/-- The elements of the list at a cursor, each with its path. -/
def Cursor.array (cursor : Cursor) : Decoded (List Cursor) :=
  match cursor.value with
  | .arr elements => pure <| elements.toList.zipIdx.map fun (value, index) =>
      { path := s!"{cursor.path}[{index}]", value }
  | _ => cursor.mustBe "a list"

/-- Whether `text` is a name: lower-case ASCII letters, digits and hyphens, starting with a
letter. Sense ids and profile names must be names. -/
def isName (text : String) : Bool :=
  match text.toList with
  | first :: rest => first.isLower && rest.all fun c => c.isLower || c.isDigit || c == '-'
  | [] => false

/-- Whether `text` is a citation key: ASCII letters, digits and the characters `_`, `:`, `.`
and `-`, starting with a letter or a digit. A registered source is identified by its citation
key. -/
def isCitationKey (text : String) : Bool :=
  match text.toList with
  | first :: rest =>
    first.isAlphanum &&
    rest.all fun c => c.isAlphanum || c == '_' || c == ':' || c == '.' || c == '-'
  | [] => false

/-- The sense id at a cursor, which must be a name (`isName`). -/
def Cursor.senseId (cursor : Cursor) : Decoded String := do
  let id ← cursor.string
  unless isName id do
    cursor.mustBe <|
      "the id of a sense: lower-case letters, digits and hyphens, with a letter first, such " ++
      "as \"sense-1\""
  pure id

end Baroco.Wire
