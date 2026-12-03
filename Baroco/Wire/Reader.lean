import Baroco.Wire.Decode

/-!
# The name of a reader

A reader is a named producer of layers: a model session, a parser or a
person. The caller gives the name. A name has only lower-case ASCII letters,
digits and hyphens, with a letter first, so it is safe as the name of a
directory.
-/

namespace Baroco.Wire

/-- Is `name` the name of a reader: lower-case ASCII letters, digits and hyphens, with a
letter first? -/
def isReaderName (name : String) : Bool :=
  match name.toList with
  | first :: rest => first.isLower && rest.all fun c => c.isLower || c.isDigit || c == '-'
  | [] => false

/-- The name of a reader at a cursor. -/
def Cursor.reader (cursor : Cursor) : Decoded String := do
  let name ← cursor.string
  unless isReaderName name do
    cursor.mustBe <| "the name of a reader: lower-case letters, digits and hyphens, with a " ++
      "letter first, such as \"b1\""
  pure name

/-- The values of the object at a cursor, which has a value for each reader by the name of the
reader: each name with the cursor of its value, in the order of the names. -/
def Cursor.readerValues (cursor : Cursor) : Decoded (List (String × Cursor)) := do
  let fields ← cursor.anyObject
  fields.fields.toList.mapM fun (name, _) => do
    unless isReaderName name do
      throw <| badRequest <|
        s!"The field \"{cursor.path}\" has the name \"{name}\", which is not the name of " ++
        "a reader: lower-case letters, digits and hyphens, with a letter first, such as \"b1\"."
    pure (name, ← fields.required name)

end Baroco.Wire
