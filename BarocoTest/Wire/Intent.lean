import Baroco.Wire.Intent

/-!
# Tests for `Baroco.Wire.Intent`
-/

namespace BarocoTest.Wire.Intent

open Lean (Json)
open Baroco
open Baroco.Source
open Baroco.Read
open Baroco.Wire

instance : BEq (Except String Intent) where
  beq
    | .ok first, .ok second => first == second
    | .error first, .error second => first == second
    | _, _ => false

instance : BEq (Except String StoredIntent) where
  beq
    | .ok first, .ok second => first == second
    | .error first, .error second => first == second
    | _, _ => false

/-- The sheet in the fields of a JSON object, or the message of the rejection. -/
def sheet (text : String) : Except String Intent :=
  match Json.parse text with
  | .error message => .error message
  | .ok json =>
    match (Cursor.top json).object intentFields >>= (·.intent) with
    | .ok found => .ok found
    | .error rejection => .error s!"{rejection.code}: {rejection.message}"

/-- A place of the first paragraph. -/
def place (start stop : Nat) : Place := ⟨⟨1⟩, ⟨start, stop⟩⟩

/-- The sheet of the specification, section 9.3, with ids for its claims. -/
def example1 : String :=
  "{\"thesis\": {\"gloss\": \"The first cause exists.\", " ++
  "\"at\": {\"para\": \"p01\", \"span\": [28, 33]}}, " ++
  "\"claims\": [{\"id\": \"c1\", \"gloss\": \"Each event has a cause.\", " ++
  "\"at\": {\"para\": \"p01\", \"span\": [0, 5]}}, " ++
  "{\"id\": \"c2\", \"gloss\": \"One thing caused each event.\", \"supported_by\": [\"c1\"], " ++
  "\"at\": null}], " ++
  "\"referents\": {\"O:p01:REF:21\": {\"para\": \"p01\", \"span\": [16, 17]}}, " ++
  "\"opponents\": [{\"id\": \"humean\", \"paras\": [\"p04\", \"p05\"]}], " ++
  "\"terms\": {\"supervenience\": \"defined in p02\"}}"

/-- The sheet of the example. -/
def intent : Intent :=
  { thesis := some { gloss := "The first cause exists.", place := some (place 28 33) }
    claims :=
      [{ id := some "c1", gloss := "Each event has a cause.", place := some (place 0 5) },
       { id := some "c2", gloss := "One thing caused each event.", supportedBy := ["c1"] }]
    referents := [(⟨⟨1⟩, .ref, 21⟩, place 16 17)]
    opponents := [{ id := "humean", paras := [⟨4⟩, ⟨5⟩] }]
    terms := [("supervenience", "defined in p02")] }

/-! ## A sheet in the fields of a request -/

#guard sheet example1 == .ok intent
-- Each part is optional, and `null` is the same as no part.
#guard sheet "{}" == .ok {}
#guard sheet "{\"thesis\": null, \"claims\": null, \"terms\": null}" == .ok {}
#guard sheet "{\"thesis\": {\"gloss\": \"A thesis.\"}}" ==
  .ok { thesis := some { gloss := "A thesis." } }
-- The referents are in the order of the obligations, and the terms in the order of the terms.
#guard (sheet ("{\"referents\": {\"O:p02:REF:3\": {\"para\": \"p01\", \"span\": [0, 1]}, " ++
    "\"O:p01:REF:10\": {\"para\": \"p01\", \"span\": [0, 1]}, " ++
    "\"O:p01:REF:9\": {\"para\": \"p01\", \"span\": [0, 1]}}, " ++
    "\"terms\": {\"mind\": \"a\", \"first cause\": \"b\"}}")).toOption.map
    (fun found => (found.referents.map (·.1.toString), found.terms.map (·.1))) =
  some (["O:p01:REF:9", "O:p01:REF:10", "O:p02:REF:3"], ["first cause", "mind"])

/-! ## Faults of the form -/

#guard sheet "{\"thesis\": {\"at\": null}}" ==
  .error "bad-request: The value at \"thesis\" has no field \"gloss\"."
#guard sheet "{\"thesis\": {\"gloss\": \"  \"}}" ==
  .error "bad-request: The field \"thesis.gloss\" must be a text with one character or more."
#guard sheet "{\"thesis\": {\"gloss\": \"A.\", \"note\": 1}}" ==
  .error ("bad-request: The value at \"thesis\" has the unknown field \"note\". Its fields " ++
          "are: \"gloss\", \"at\".")
#guard sheet "{\"claims\": [{\"gloss\": \"A.\", \"id\": \"root\"}]}" ==
  .error ("bad-request: The field \"claims[0].id\" must be an id: a letter, and then " ++
          "letters, digits, hyphens and underscores, such as \"u1\". The words \"root\" and " ++
          "\"outside\" are no ids.")
#guard sheet "{\"claims\": [{\"gloss\": \"A.\", \"supported_by\": \"c1\"}]}" ==
  .error "bad-request: The field \"claims[0].supported_by\" must be a list."
#guard sheet "{\"claims\": [{\"gloss\": \"A.\", \"at\": {\"para\": \"p01\"}}]}" ==
  .error "bad-request: The value at \"claims[0].at\" has no field \"span\"."
-- A referent is for an obligation of the kind `REF`.
#guard sheet "{\"referents\": {\"O:p01:CONN:6\": {\"para\": \"p01\", \"span\": [0, 1]}}}" ==
  .error ("bad-request: The field \"referents\" has the name \"O:p01:CONN:6\", which is not " ++
          "the id of an obligation of the kind REF, such as \"O:p03:REF:21\".")
#guard (sheet "{\"referents\": {\"it\": {\"para\": \"p01\", \"span\": [0, 1]}}}").toOption.isNone
-- An opponent has an id that is no holder of the closed list, and one paragraph at least.
#guard sheet "{\"opponents\": [{\"id\": \"author\", \"paras\": [\"p01\"]}]}" ==
  .error ("bad-request: The field \"opponents[0].id\" must be the id of an opponent, such as " ++
          "\"humean\": letters, digits and the characters \"_\", \":\", \".\" and \"-\", with " ++
          "a letter or a digit first. The words \"author\", \"reader\", \"hypothetical\" or " ++
          "\"common\" are no ids of opponents.")
#guard sheet "{\"opponents\": [{\"id\": \"humean\", \"paras\": []}]}" ==
  .error "bad-request: The field \"opponents[0].paras\" must name one paragraph at least."
#guard sheet "{\"opponents\": [{\"id\": \"humean\", \"paras\": [\"4\"]}]}" ==
  .error "bad-request: The field \"opponents[0].paras[0]\" must be a paragraph id such as \"p01\"."
-- A term is one word or more in lower case, and its note is a text.
#guard sheet "{\"terms\": {\"First Cause\": \"a note\"}}" ==
  .error ("bad-request: The field \"terms\" has the name \"First Cause\", which is not a " ++
          "term: one word or more in lower case, with one space between two words.")
#guard sheet "{\"terms\": {\"mind\": \"\"}}" ==
  .error "bad-request: The field \"terms.mind\" must be a text with one character or more."
#guard ["mind", "first cause", "mind-body problem", "hume's fork"].all isTerm
#guard !["", "Mind", "first  cause", " mind", "mind ", "hume’s fork", "a\tb", "and/or"].any
  isTerm
#guard ["humean", "smith2020", "x:1"].all isOpponentId
#guard !["author", "reader", "hypothetical", "common", "", "-x", "a b"].any isOpponentId

/-! ## The record of a stored sheet -/

/-- A SHA-256 of the tests. -/
def sha : String := String.ofList (List.replicate 64 'a')

/-- The stored sheet in a JSON text, or the message of the rejection. -/
def stored (text : String) : Except String StoredIntent :=
  match Json.parse text with
  | .error message => .error message
  | .ok json =>
    match ({ path := "intent", value := json } : Cursor).storedIntent with
    | .ok found => .ok found
    | .error rejection => .error s!"{rejection.code}: {rejection.message}"

/-- The record of the sheet of the example. -/
def record : StoredIntent := { intent, stamps := [(⟨1⟩, sha)] }

-- The record has the schema id, the stamps and each part. A place that the author did not
-- give has no field, and a claim with no support has no field for it.
#guard (storedIntentJson record).compress =
  "{\"claims\":[{\"at\":{\"para\":\"p01\",\"span\":[0,5]},\"gloss\":\"Each event has a cause.\"," ++
  "\"id\":\"c1\"},{\"gloss\":\"One thing caused each event.\",\"id\":\"c2\"," ++
  "\"supported_by\":[\"c1\"]}]," ++
  "\"opponents\":[{\"id\":\"humean\",\"paras\":[\"p04\",\"p05\"]}]," ++
  "\"paras\":{\"p01\":\"" ++ sha ++ "\"}," ++
  "\"referents\":{\"O:p01:REF:21\":{\"para\":\"p01\",\"span\":[16,17]}}," ++
  "\"schema\":\"baroco/0.1\"," ++
  "\"terms\":{\"supervenience\":\"defined in p02\"}," ++
  "\"thesis\":{\"at\":{\"para\":\"p01\",\"span\":[28,33]},\"gloss\":\"The first cause exists.\"}}"
-- A record is the same after a round trip.
#guard stored (storedIntentJson record).compress == .ok record
#guard stored (storedIntentJson { intent := {}, stamps := [] }).compress ==
  .ok { intent := {}, stamps := [] }
#guard (storedIntentJson { intent := {}, stamps := [] }).compress =
  "{\"claims\":[],\"opponents\":[],\"paras\":{},\"referents\":{},\"schema\":\"baroco/0.1\"," ++
  "\"terms\":{}}"

-- A record has its schema id, its stamps and each part but the thesis.
#guard stored "{\"paras\": {}, \"claims\": [], \"referents\": {}, \"opponents\": [], \"terms\": {}}" ==
  .error "bad-request: The value at \"intent\" has no field \"schema\"."
#guard stored ("{\"schema\": \"baroco/0.1\", \"paras\": {}, \"claims\": [], \"referents\": {}, " ++
    "\"opponents\": []}") ==
  .error "bad-request: The record at \"intent\" has no part \"terms\"."
#guard stored ("{\"schema\": \"baroco/0.1\", \"claims\": [], \"referents\": {}, " ++
    "\"opponents\": [], \"terms\": {}}") ==
  .error "bad-request: The value at \"intent\" has no field \"paras\"."
#guard stored ("{\"schema\": \"baroco/0.1\", \"paras\": {\"p01\": \"abc\"}, \"claims\": [], " ++
    "\"referents\": {}, \"opponents\": [], \"terms\": {}}") ==
  .error ("bad-request: The field \"intent.paras.p01\" must be a SHA-256: 64 hexadecimal " ++
          "digits in lower case.")

-- The numbers of a sheet for a response.
#guard (intentCounts intent).compress =
  "{\"claims\":2,\"opponents\":1,\"referents\":1,\"terms\":1,\"thesis\":true}"

end BarocoTest.Wire.Intent
