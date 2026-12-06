import Baroco.Read.Reader
import Baroco.Wire.Decode

/-!
# Reader names

A reader is a named producer of layers: a model session, a parser or a person. The caller
chooses the name. A name contains only lower-case ASCII letters, digits and hyphens, and
starts with a letter, so it is safe to use as a directory name. The word `intent` cannot be a
reader name, because a comparison uses it for the intent sheet.
-/

namespace Baroco.Wire

/-- Whether `name` is a reader name: lower-case ASCII letters, digits and hyphens, starting
with a letter, and not the name of the intent sheet. -/
def isReaderName (name : String) : Bool :=
  name != Read.sheetName &&
  match name.toList with
  | first :: rest => first.isLower && rest.all fun c => c.isLower || c.isDigit || c == '-'
  | [] => false

/-- Describes a valid reader name, for error messages. -/
def readerNameRule : String :=
  "the name of a reader: lower-case letters, digits and hyphens, with a letter first, such " ++
  s!"as \"b1\", and not the word \"{Read.sheetName}\""

/-- The reader name at a cursor. -/
def Cursor.reader (cursor : Cursor) : Decoded String := do
  let name ← cursor.string
  unless isReaderName name do
    cursor.mustBe readerNameRule
  pure name

/-- The entries of an object keyed by reader name: each name with a cursor at its value,
sorted by name. Every key must be a valid reader name. -/
def Cursor.readerValues (cursor : Cursor) : Decoded (List (String × Cursor)) := do
  let fields ← cursor.anyObject
  fields.fields.toList.mapM fun (name, _) => do
    unless isReaderName name do
      throw <| badRequest <|
        s!"The field \"{cursor.path}\" has the name \"{name}\", which is not " ++
        s!"{readerNameRule}."
    pure (name, ← fields.required name)

end Baroco.Wire
