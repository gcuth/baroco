import Baroco.Wire.Reader

/-!
# Tests for `Baroco.Wire.Reader`
-/

namespace BarocoTest.Wire.Reader

open Lean (Json)
open Baroco.Wire

#guard ["b1", "owner", "reader-2", "a"].all isReaderName
#guard !["", "1b", "B1", "b 1", "b_1", "-b", "bé"].any isReaderName
-- The word `intent` is the name of the intent sheet in a comparison: no reader has it.
#guard !isReaderName "intent" && isReaderName "intent-1"

/-- The name of the reader in the JSON value `value` of the field `reader`, or the message of
the rejection. -/
def named (value : Json) : Except String String :=
  (Cursor.reader { path := "reader", value }).mapError (·.message)

#guard (named "s1").toOption = some "s1"
#guard (named "Reader 1").toOption = none
#guard (match named "Reader 1" with
  | .error message => message ==
      "The field \"reader\" must be the name of a reader: lower-case letters, digits and " ++
      "hyphens, with a letter first, such as \"b1\", and not the word \"intent\"."
  | .ok _ => false)
#guard (named (1 : Nat)).toOption = none

/-- The names of the readers of the object in the JSON text `text`, with the place of the
value of each, or the message of the rejection. -/
def values (text : String) : Except String (List (String × String)) :=
  let cursor : Cursor := { path := "syntax", value := (Json.parse text).toOption.getD .null }
  match cursor.readerValues with
  | .ok found => .ok (found.map fun (name, value) => (name, value.path))
  | .error rejection => .error rejection.message

deriving instance DecidableEq for Except

-- An object can have a value for each reader, by the name of the reader. The values are in
-- the order of the names.
#guard values "{\"s2\": 1, \"b1\": 2}" = .ok [("b1", "syntax.b1"), ("s2", "syntax.s2")]
#guard values "{}" = .ok []
#guard values "{\"Reader 1\": 1}" = .error
  ("The field \"syntax\" has the name \"Reader 1\", which is not the name of a reader: " ++
   "lower-case letters, digits and hyphens, with a letter first, such as \"b1\", and not " ++
   "the word \"intent\".")
#guard values "[]" = .error "The field \"syntax\" must be an object."

end BarocoTest.Wire.Reader
