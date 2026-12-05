import Baroco.Wire.Envelope

/-!
# Reading JSON values

A decoder reads a JSON value into a Lean value, or rejects the request with a
message that names the place of the fault and says what must be there. The
decoders are strict: an object with a field that the decoder does not know is
a fault, so a misspelt field is not ignored.

A fault of the form of a value has the code `bad-request`. The schema files
describe the same form, so such a request also breaks its schema.
-/

namespace Baroco.Wire

open Lean (Json)

/-- The result of a decoder: a value, or a rejection that says how to correct the request. -/
abbrev Decoded := Except Rejection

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

/-- A list of names for a message: `"a", "b" or "c"`. -/
def alternatives (names : List String) : String :=
  let quoted := names.map fun name => s!"\"{name}\""
  match quoted.reverse with
  | [] => ""
  | [only] => only
  | last :: before => s!"{", ".intercalate before.reverse} or {last}"

/-- Reject the value at a cursor: the value must be `expected`. -/
def Cursor.mustBe {α : Type} (cursor : Cursor) (expected : String) : Decoded α :=
  throw <| badRequest <|
    if cursor.path.isEmpty then s!"The request must be {expected}."
    else s!"The field \"{cursor.path}\" must be {expected}."

/-- The fields of the object at a cursor. The object can have only the fields `known`. -/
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

/-- The fields of the object at a cursor, where the object can have any field. Use this
only for a record that the executable wrote and of which a decoder needs a part. -/
def Cursor.anyObject (cursor : Cursor) : Decoded Fields :=
  match cursor.value with
  | .obj fields => pure { path := cursor.path, fields }
  | _ => cursor.mustBe "an object"

/-- The place of the field `name` of the object at `path`. -/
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

/-- The value of a closed list at a cursor: `parse` reads a name, and `names` are the names
of the list. -/
def closed {α : Type} (parse : String → Option α) (names : List String) (cursor : Cursor) :
    Decoded α := do
  match parse (← cursor.string) with
  | some value => pure value
  | none => cursor.mustBe (alternatives names)

/-- The elements of the list at a cursor, each with its place. -/
def Cursor.array (cursor : Cursor) : Decoded (List Cursor) :=
  match cursor.value with
  | .arr elements => pure <| elements.toList.zipIdx.map fun (value, index) =>
      { path := s!"{cursor.path}[{index}]", value }
  | _ => cursor.mustBe "a list"

/-- Is `text` a name: lower-case ASCII letters, digits and hyphens, with a letter first? The
id of a sense of a term and the name of a profile are such names. -/
def isName (text : String) : Bool :=
  match text.toList with
  | first :: rest => first.isLower && rest.all fun c => c.isLower || c.isDigit || c == '-'
  | [] => false

/-- Is `text` a citation key: ASCII letters, digits and the characters `_`, `:`, `.` and `-`,
with a letter or a digit first? The id of a source is its citation key. -/
def isCitationKey (text : String) : Bool :=
  match text.toList with
  | first :: rest =>
    first.isAlphanum &&
    rest.all fun c => c.isAlphanum || c == '_' || c == ':' || c == '.' || c == '-'
  | [] => false

/-- The id of a sense of a term at a cursor. -/
def Cursor.senseId (cursor : Cursor) : Decoded String := do
  let id ← cursor.string
  unless isName id do
    cursor.mustBe <|
      "the id of a sense: lower-case letters, digits and hyphens, with a letter first, such " ++
      "as \"sense-1\""
  pure id

end Baroco.Wire
