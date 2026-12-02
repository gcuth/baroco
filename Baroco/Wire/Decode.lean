import Lean.Data.Json

/-!
# Reading JSON values

A decoder reads a JSON value into a Lean value, or gives a message that names
the place of the fault and says what must be there. The decoders are strict:
an object with a field that the decoder does not know is a fault, so a misspelt
field is not ignored.
-/

namespace Baroco.Wire

open Lean (Json)

/-- The result of a decoder: a value, or a message that says how to correct the input. -/
abbrev Decoded := Except String

/-- A JSON value and its place in the request. -/
structure Cursor where
  /-- The place of the value, such as `blocks[2].start`. The request itself has the place `""`. -/
  path : String
  /-- The value. -/
  value : Json

/-- The fields of a JSON object and the place of the object. -/
structure Fields where
  /-- The place of the object. -/
  path : String
  /-- The fields. -/
  fields : Std.TreeMap.Raw String Json

/-- The cursor for a request. -/
def Cursor.top (request : Json) : Cursor := { path := "", value := request }

/-- A list of names for a message: `"a", "b"`. -/
private def quoted (names : List String) : String :=
  ", ".intercalate (names.map fun name => s!"\"{name}\"")

/-- The words that name the value at `path` as the subject of a sentence. -/
private def subject (path : String) : String :=
  if path.isEmpty then "The request" else s!"The value at \"{path}\""

/-- The message for a value that has the wrong type. -/
private def mustBe (path expected : String) : String :=
  if path.isEmpty then s!"The request must be {expected}."
  else s!"The field \"{path}\" must be {expected}."

/-- The fields of the object at a cursor. The object can have only the fields `known`. -/
def Cursor.object (cursor : Cursor) (known : List String) : Decoded Fields :=
  match cursor.value with
  | .obj fields =>
    let unknown := fields.keys.filter (!known.contains ·)
    if unknown.isEmpty then pure { path := cursor.path, fields }
    else
      let listed := if cursor.path.isEmpty then "The fields of this subcommand are" else "Its fields are"
      throw <|
        s!"{subject cursor.path} has the unknown field{if unknown.length == 1 then "" else "s"} " ++
        s!"{quoted unknown}. {listed}: {quoted known}."
  | _ => throw (mustBe cursor.path "an object")

/-- The place of the field `name` of the object at `path`. -/
private def fieldPath (path name : String) : String :=
  if path.isEmpty then name else s!"{path}.{name}"

/-- The field `name`, which must be present. -/
def Fields.required (fields : Fields) (name : String) : Decoded Cursor :=
  match fields.fields.get? name with
  | some value => pure { path := fieldPath fields.path name, value }
  | none => throw s!"{subject fields.path} has no field \"{name}\"."

/-- The field `name`, or `none` if the field is absent or `null`. -/
def Fields.optional (fields : Fields) (name : String) : Option Cursor :=
  match fields.fields.get? name with
  | none | some .null => none
  | some value => some { path := fieldPath fields.path name, value }

/-- The string at a cursor. -/
def Cursor.string (cursor : Cursor) : Decoded String :=
  match cursor.value with
  | .str value => pure value
  | _ => throw (mustBe cursor.path "a string")

/-- The natural number at a cursor. -/
def Cursor.nat (cursor : Cursor) : Decoded Nat :=
  match cursor.value.getNat? with
  | .ok value => pure value
  | .error _ => throw (mustBe cursor.path "a whole number that is not negative")

/-- The Boolean at a cursor. -/
def Cursor.bool (cursor : Cursor) : Decoded Bool :=
  match cursor.value with
  | .bool value => pure value
  | _ => throw (mustBe cursor.path "true or false")

/-- The elements of the list at a cursor, each with its place. -/
def Cursor.array (cursor : Cursor) : Decoded (List Cursor) :=
  match cursor.value with
  | .arr elements => pure <| elements.toList.zipIdx.map fun (value, index) =>
      { path := s!"{cursor.path}[{index}]", value }
  | _ => throw (mustBe cursor.path "a list")

end Baroco.Wire
