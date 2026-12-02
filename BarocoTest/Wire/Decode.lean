import Baroco.Wire.Decode

/-!
# Tests for `Baroco.Wire.Decode`
-/

namespace BarocoTest.Wire.Decode

open Lean (Json)
open Baroco.Wire

deriving instance DecidableEq for Except

/-- The value of a decoder, or the message of its rejection. -/
def messageOf {α : Type} (decoded : Decoded α) : Except String α := decoded.mapError (·.message)

/-- The JSON value in `text`, or `null` if `text` is not JSON. -/
def json (text : String) : Json := (Json.parse text).toOption.getD .null

/-- A record with a name, a count and a list of flags, for the tests. -/
structure Sample where
  /-- A string. -/
  name : String
  /-- A whole number. -/
  count : Nat
  /-- A list of Booleans. -/
  flags : List Bool
  /-- An optional string. -/
  note : Option String
  deriving DecidableEq, Repr

/-- Read a `Sample` at a cursor. -/
def sample (cursor : Cursor) : Decoded Sample := do
  let fields ← cursor.object ["name", "count", "flags", "note"]
  pure {
    name := ← (← fields.required "name").string
    count := ← (← fields.required "count").nat
    flags := ← (← (← fields.required "flags").array).mapM (·.bool)
    note := ← (fields.optional "note").mapM (·.string) }

/-- Read a `Sample` from the top of a request. -/
def top (text : String) : Except String Sample := messageOf (sample (Cursor.top (json text)))

/-- Read a list of `Sample` from the field `items` of a request. -/
def nested (text : String) : Except String (List Sample) := messageOf do
  let fields ← (Cursor.top (json text)).object ["items"]
  (← (← fields.required "items").array).mapM sample

-- A fault of the form of a value has the code `bad-request`.
#guard (sample (Cursor.top (json "[1]"))).mapError (·.code) = .error "bad-request"
#guard (sample (Cursor.top (json "{}"))).mapError (·.code) = .error "bad-request"
#guard (sample (Cursor.top (json "{\"x\": 1}"))).mapError (·.code) = .error "bad-request"

/-! ## Values that have the right form -/

#guard top "{\"name\": \"a\", \"count\": 3, \"flags\": [true, false]}" =
  .ok { name := "a", count := 3, flags := [true, false], note := none }
#guard top "{\"name\": \"a\", \"count\": 0, \"flags\": [], \"note\": \"n\"}" =
  .ok { name := "a", count := 0, flags := [], note := some "n" }
-- `null` is the same as an absent optional field.
#guard top "{\"name\": \"a\", \"count\": 0, \"flags\": [], \"note\": null}" =
  .ok { name := "a", count := 0, flags := [], note := none }

/-! ## Faults at the top of a request -/

#guard top "[1]" = .error "The request must be an object."
#guard top "{\"name\": \"a\", \"count\": 3}" = .error "The request has no field \"flags\"."
#guard top "{\"name\": \"a\", \"count\": 3, \"flags\": [], \"x\": 1}" = .error
  ("The request has the unknown field \"x\". " ++
   "The fields of this subcommand are: \"name\", \"count\", \"flags\", \"note\".")
#guard top "{\"name\": 1, \"count\": 3, \"flags\": []}" =
  .error "The field \"name\" must be a string."
#guard top "{\"name\": \"a\", \"count\": -3, \"flags\": []}" =
  .error "The field \"count\" must be a whole number that is not negative."
#guard top "{\"name\": \"a\", \"count\": 1.5, \"flags\": []}" =
  .error "The field \"count\" must be a whole number that is not negative."
#guard top "{\"name\": \"a\", \"count\": 3, \"flags\": true}" =
  .error "The field \"flags\" must be a list."
#guard top "{\"name\": \"a\", \"count\": 3, \"flags\": [true, 1]}" =
  .error "The field \"flags[1]\" must be true or false."
-- A required field cannot be `null`.
#guard top "{\"name\": null, \"count\": 3, \"flags\": []}" =
  .error "The field \"name\" must be a string."

/-! ## Faults inside a request name their place -/

#guard nested "{\"items\": [{\"name\": \"a\", \"count\": 3, \"flags\": []}]}" =
  .ok [{ name := "a", count := 3, flags := [], note := none }]
#guard nested "{\"items\": [{\"name\": \"a\", \"count\": 3, \"flags\": []}, 7]}" =
  .error "The field \"items[1]\" must be an object."
#guard nested "{\"items\": [{\"name\": \"a\", \"flags\": []}]}" =
  .error "The value at \"items[0]\" has no field \"count\"."
#guard nested "{\"items\": [{\"name\": \"a\", \"count\": 3, \"flags\": [], \"a\": 1, \"b\": 2}]}" =
  .error ("The value at \"items[0]\" has the unknown fields \"a\", \"b\". " ++
          "Its fields are: \"name\", \"count\", \"flags\", \"note\".")
#guard nested "{\"items\": [{\"name\": \"a\", \"count\": 3, \"flags\": [0]}]}" =
  .error "The field \"items[0].flags[0]\" must be true or false."

end BarocoTest.Wire.Decode
