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

end Baroco.Wire
