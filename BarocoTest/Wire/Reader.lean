import Baroco.Wire.Reader

/-!
# Tests for `Baroco.Wire.Reader`
-/

namespace BarocoTest.Wire.Reader

open Lean (Json)
open Baroco.Wire

#guard ["b1", "owner", "reader-2", "a"].all isReaderName
#guard !["", "1b", "B1", "b 1", "b_1", "-b", "bé"].any isReaderName

/-- The name of the reader in the JSON value `value` of the field `reader`, or the message of
the rejection. -/
def named (value : Json) : Except String String :=
  (Cursor.reader { path := "reader", value }).mapError (·.message)

#guard (named "s1").toOption = some "s1"
#guard (named "Reader 1").toOption = none
#guard (match named "Reader 1" with
  | .error message => message ==
      "The field \"reader\" must be the name of a reader: lower-case letters, digits and " ++
      "hyphens, with a letter first, such as \"b1\"."
  | .ok _ => false)
#guard (named (1 : Nat)).toOption = none

end BarocoTest.Wire.Reader
