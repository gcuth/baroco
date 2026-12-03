import Baroco.Read.Reader
import Baroco.Wire.Decode

/-!
# The name of a reader

A reader is a named producer of layers: a model session, a parser or a
person. The caller gives the name. A name has only lower-case ASCII letters,
digits and hyphens, with a letter first, so it is safe as the name of a
directory. The word `intent` is no name of a reader: in a comparison it is
the name of the intent sheet.
-/

namespace Baroco.Wire

/-- Is `name` the name of a reader: lower-case ASCII letters, digits and hyphens, with a
letter first, and not the name of the intent sheet? -/
def isReaderName (name : String) : Bool :=
  name != Read.sheetName &&
  match name.toList with
  | first :: rest => first.isLower && rest.all fun c => c.isLower || c.isDigit || c == '-'
  | [] => false

/-- What the name of a reader is, for a message. -/
def readerNameRule : String :=
  "the name of a reader: lower-case letters, digits and hyphens, with a letter first, such " ++
  s!"as \"b1\", and not the word \"{Read.sheetName}\""

/-- The name of a reader at a cursor. -/
def Cursor.reader (cursor : Cursor) : Decoded String := do
  let name ← cursor.string
  unless isReaderName name do
    cursor.mustBe readerNameRule
  pure name

/-- The values of the object at a cursor, which has a value for each reader by the name of the
reader: each name with the cursor of its value, in the order of the names. -/
def Cursor.readerValues (cursor : Cursor) : Decoded (List (String × Cursor)) := do
  let fields ← cursor.anyObject
  fields.fields.toList.mapM fun (name, _) => do
    unless isReaderName name do
      throw <| badRequest <|
        s!"The field \"{cursor.path}\" has the name \"{name}\", which is not " ++
        s!"{readerNameRule}."
    pure (name, ← fields.required name)

end Baroco.Wire
