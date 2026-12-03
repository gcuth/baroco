import Baroco.Command.ReaderState
import Baroco.Wire.Cli
import BarocoTest.State.Step

/-!
# Tests for the subcommand `reader_state`

The golden tests in `fixtures/golden/reader_state` compare whole responses.
These tests look at single fields, with the reading of the worked example of
the tests for `Baroco.State.Step`.
-/

namespace BarocoTest.Command.ReaderState

open Lean (Json)
open Baroco
open Baroco.Source
open BarocoTest.State.Step (worked)

/-- The text of the worked example of the specification, appendix C. -/
def text : String :=
  "Every event has a cause. So there is something that caused every event. If something " ++
  "caused every event, it existed before anything else. Therefore something existed before " ++
  "anything else."

/-- The lexicon of the tests: a base document with the two connectives of the steps. -/
def lexicon : Json :=
  (Json.parse <|
    "{\"base\": {\"schema\": \"baroco/0.1\", \"cls\": {}, \"trigger\": {" ++
    "\"CONN\": {\"so\": {\"types\": [\"inference\"]}, " ++
    "\"therefore\": {\"types\": [\"inference\"]}}}}}").toOption.getD .null

/-- The reading of the worked example with the answers to its two connectives: the map
names them as the markers of its steps. -/
def reading : Read.Reading :=
  { worked with
    answers := [(⟨⟨1⟩, .conn, 6⟩, .given (.inference ["u1"] "u2" .deductive)),
                (⟨⟨1⟩, .conn, 27⟩, .given (.inference ["u2", "u3"] "u4" .deductive))] }

/-- The document of a profile that accepts the sorts of ground `accepts`. -/
def profile (accepts : List String) : Json :=
  Json.mkObj [("schema", "baroco/0.1"), ("name", "sceptic"), ("background", Json.arr #[]),
              ("accepts", Json.arr (accepts.map fun (name : String) => (name : Json)).toArray)]

/-- The response to a request for the state after the unit `unit` of the reading of the
reader `reader`, with the fields `more`. -/
def ask (unit : String) (reader : String := "b1") (more : List (String × Json) := []) : Json :=
  let parts := layout text.toList
  let stored := Wire.storedJson (Read.stamp (Wire.stampOf (segment text.toList)) reading)
  let common : List (String × Json) :=
    [("schema", "baroco/0.1"), ("source", text), ("lexicon", lexicon),
     ("blocks", Wire.encodeBlocks text.toList parts (Wire.lastId parts)),
     ("readings", Json.mkObj [("b1", stored)]),
     ("reader", reader), ("profile", profile ["argued"]), ("at", unit)]
  let request := Json.mkObj (common.filter (fun (name, _) => !more.any (·.1 == name)) ++ more)
  (Json.parse (Wire.respond Command.readerState request.compress).stdout).toOption.getD .null

/-- A field of a response, as compact JSON. -/
def field (response : Json) (name : String) : Option String :=
  (response.getObjVal? name).toOption.map (·.compress)

/-- A field of the state in the field `part` of a response, as compact JSON. -/
def inState (response : Json) (part name : String) : Option String :=
  (response.getObjVal? part >>= (·.getObjVal? name)).toOption.map (·.compress)

/-- The lines of the text of a response. -/
def lines (response : Json) : List String :=
  ((response.getObjValAs? String "text").toOption.getD "").splitOn "\n"

/-- The code of a rejection. -/
def code (response : Json) : Option String :=
  (response.getObjVal? "error" >>= (·.getObjValAs? String "code")).toOption

/-! ## The state after a unit -/

-- The response names the reader, the profile and the unit, with the words of the unit.
#guard (field (ask "u3") "reader", field (ask "u3") "profile", field (ask "u3") "at") =
  (some "\"b1\"", some "\"sceptic\"", some "\"u3\"")
#guard (field (ask "u3") "para", field (ask "u3") "span") = (some "\"p01\"", some "[15,26]")
#guard field (ask "u3") "quote" =
  some "\"If something caused every event, it existed before anything else\""
-- The state has what the units to this one give. The unit `u3` has the first mention of the
-- chain, and it commits the author to one more proposition.
#guard inState (ask "u3") "state" "chains" = some "[\"e1\"]"
#guard inState (ask "u2") "state" "chains" = some "[]"
#guard inState (ask "u3") "added" "chains" = some "[\"e1\"]"
#guard inState (ask "u3") "added" "commits" =
  some ("[{\"accepted\":false,\"ground\":\"bare\",\"holder\":\"author\",\"polarity\":true," ++
        "\"prop\":\"P2\",\"unit\":\"u3\"}]")
#guard inState (ask "u4") "added" "commits" =
  some ("[{\"accepted\":true,\"ground\":\"argued\",\"holder\":\"author\",\"polarity\":true," ++
        "\"prop\":\"C2\",\"step\":\"s2\",\"unit\":\"u4\"}]")
-- The first unit has the empty state before it.
#guard inState (ask "u1") "state" "commits" = inState (ask "u1") "added" "commits"
#guard inState (ask "u4") "removed" "commits" = some "[]"
-- The text has the unit and the profile first, then what the unit changed, then the state.
#guard (lines (ask "u3")).take 5 =
  ["State after the unit u3 of the reading of b1: p01 [15, 26) \"If something caused every " ++
     "event, it existed before anything else\" (assert, author).",
   "Profile: sceptic (accepts: argued).",
   "Added by the unit: 2.",
   "- chain e1 \"the first cause\"",
   "- commitment u3 author: P2 \"P2\" (bare, not accepted)"]
#guard (lines (ask "u3")).contains "Commitments: 3."
#guard (lines (ask "u3" "b1" [("profile", profile [])])).contains
  "Profile: sceptic (accepts no ground)."

/-! ## Rejections -/

#guard code (ask "u9") = some "unknown-unit"
#guard code (ask "u1" "b2") = some "unknown-reader"
#guard code (ask "u1" "b1" [("readings", .null)]) = some "unknown-reader"
#guard code (ask "u1" "b1" [("profile", "sceptic")]) = some "bad-request"
#guard code (ask "root") = some "bad-request"
#guard code (ask "u1" "intent") = some "bad-request"

end BarocoTest.Command.ReaderState
