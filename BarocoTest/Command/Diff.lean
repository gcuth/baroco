import Baroco.Command.Diff
import Baroco.Wire.Cli
import BarocoTest.Read.Comparison

/-!
# Tests for the subcommand `diff`

The golden tests in `fixtures/golden/diff` compare whole responses. These
tests look at single fields, with the readings and the sheet of the tests
for `Baroco.Read.Comparison`.
-/

namespace BarocoTest.Command.Diff

open Lean (Json)
open Baroco
open Baroco.Source
open BarocoTest.Read.Comparison (first second sheet)

/-- The text of the document of the tests. -/
def text : String :=
  "Smith argues that the mind is a machine. So it thinks.\n\n" ++
  "This view has critics. Are they right?"

/-- The lexicon of the tests: a base document with the triggers of the text. -/
def lexicon : Json :=
  (Json.parse <|
    "{\"base\": {\"schema\": \"baroco/0.1\", \"cls\": {}, \"trigger\": {" ++
    "\"REF\": {\"it\": {}, \"this\": {}, \"they\": {}}, " ++
    "\"CONN\": {\"so\": {\"types\": [\"inference\"]}}, " ++
    "\"ATTR\": {\"argues\": {}}}}}").toOption.getD .null

/-- The record of a reading for the workspace. -/
def record (reading : Read.Reading) : Json :=
  Wire.storedJson (Read.stamp (Wire.stampOf (segment text.toList)) reading)

/-- The record of the sheet of the tests for the workspace. -/
def sheetRecord : Json :=
  Wire.storedIntentJson (sheet.stamped (Wire.stampOf (segment text.toList)))

/-- The response to a request that compares the sides `a` and `b`. The version has the two
readings, and the fields `more`. -/
def ask (a b : String) (more : List (String × Json) := []) : Json :=
  let parts := layout text.toList
  let common : List (String × Json) :=
    [("schema", "baroco/0.1"), ("source", text), ("lexicon", lexicon),
     ("blocks", Wire.encodeBlocks text.toList parts (Wire.lastId parts)),
     ("readings", Json.mkObj [("b1", record first), ("b2", record second)]),
     ("a", a), ("b", b)]
  let request := Json.mkObj (common ++ more)
  (Json.parse (Wire.respond Command.diff request.compress).stdout).toOption.getD .null

/-- A field of a response, as compact JSON. -/
def field (response : Json) (name : String) : Option String :=
  (response.getObjVal? name).toOption.map (·.compress)

/-- The lines of the text of a response. -/
def lines (response : Json) : List String :=
  ((response.getObjValAs? String "text").toOption.getD "").splitOn "\n"

/-- The checks of the findings of a response. -/
def checks (response : Json) : List String :=
  ((response.getObjVal? "findings" >>= (·.getArr?)).toOption.getD #[]).toList.filterMap
    fun item => (item.getObjValAs? String "check").toOption

/-- The code and the message of a rejection. -/
def rejection (response : Json) : Option (String × String) :=
  (response.getObjVal? "error").toOption.bind fun error =>
    match error.getObjValAs? String "code", error.getObjValAs? String "message" with
    | .ok code, .ok message => some (code, message)
    | _, _ => none

/-! ## Two readings -/

#guard (field (ask "b1" "b2") "a", field (ask "b1" "b2") "b") = (some "\"b1\"", some "\"b2\"")
#guard field (ask "b1" "b2") "rates" =
  some ("[{\"agreed\":2,\"compared\":3,\"kind\":\"REF\"}," ++
        "{\"agreed\":0,\"compared\":1,\"kind\":\"CONN\"}," ++
        "{\"agreed\":1,\"compared\":1,\"kind\":\"ATTR\"}," ++
        "{\"agreed\":0,\"compared\":1,\"kind\":\"QUEST\"}," ++
        "{\"agreed\":0,\"compared\":0,\"kind\":\"SCOPE\"}," ++
        "{\"agreed\":0,\"compared\":0,\"kind\":\"MODAL\"}," ++
        "{\"agreed\":3,\"compared\":4,\"kind\":\"UNIT\"}," ++
        "{\"agreed\":0,\"compared\":0,\"kind\":\"STEP\"}," ++
        "{\"agreed\":0,\"compared\":1,\"kind\":\"THESIS\"}]")
#guard field (ask "b1" "b2") "unaligned" = some "{\"a\":0,\"b\":0}"
-- The findings are in text order: the items in which the two readers differ, and the answer
-- of a reader with a live alternative.
#guard checks (ask "b1" "b2") =
  ["DIFF-UNIT", "DIFF-CONN", "DIFF-THESIS", "DIFF-REF", "DIFF-REF", "DIFF-QUEST"]
#guard field (ask "b1" "b2") "findings_total" = some "6"
#guard (lines (ask "b1" "b2")).take 3 =
  ["Comparison of the readings of b1 and b2.",
   "Agreement: REF 2 of 3, CONN 0 of 1, ATTR 1 of 1, QUEST 0 of 1, UNIT 3 of 4, THESIS 0 of 1.",
   "Contested: 6 findings."]
#guard (lines (ask "b1" "b2")).contains
  ("F-0002 DIFF-CONN warn p01 [9, 10) \"So\": The reader b1 and the reader b2 do not agree " ++
   "about the answer to O:p01:CONN:9. The reader b1: inference from u1 to u2, deductive. " ++
   "The reader b2: explanation from the unit v1 to the unit v2. Differences: relation. " ++
   "Readers: b1, b2.")
-- The finding of a live alternative rests on the reading of its reader alone.
#guard (lines (ask "b1" "b2")).contains
  ("F-0005 DIFF-REF warn p02 [0, 1) \"This\": The reader b1 has a live alternative for the " ++
   "answer to O:p02:REF:0: the part of the text p01 [2, 8) \"that the mind is a machine\"; or " ++
   "the chain m1 \"the mind\". Readers: b1.")
#guard (((ask "b1" "b2").getObjVal? "findings" >>= (·.getArr?)).toOption.getD #[]).toList.map
    (fun item => (item.getObjVal? "readers").toOption.map (·.compress)) =
  [some "[\"b1\",\"b2\"]", some "[\"b1\",\"b2\"]", some "[\"b1\",\"b2\"]",
   some "[\"b1\",\"b2\"]", some "[\"b1\"]", some "[\"b1\",\"b2\"]"]
-- Each finding is new, so the response has its record for the findings log. With the log of
-- these records, the same request has no new record.
#guard ((ask "b1" "b2").getObjVal? "append" >>= (·.getArr?)).toOption.map (·.size) = some 6
#guard field (ask "b1" "b2" [("log", ((ask "b1" "b2").getObjVal? "append").toOption.getD .null)])
    "append" = some "[]"

-- The request can name kinds: the response has the items of these kinds only.
#guard field (ask "b1" "b2" [("kinds", Json.arr #["THESIS", "REF"])]) "rates" =
  some ("[{\"agreed\":2,\"compared\":3,\"kind\":\"REF\"}," ++
        "{\"agreed\":0,\"compared\":1,\"kind\":\"THESIS\"}]")
#guard checks (ask "b1" "b2" [("kinds", Json.arr #["THESIS", "REF"])]) =
  ["DIFF-THESIS", "DIFF-REF", "DIFF-REF"]
#guard (lines (ask "b1" "b2" [("kinds", Json.arr #["CONN"])])).take 2 =
  ["Comparison of the readings of b1 and b2.", "Agreement: CONN 0 of 1."]
#guard (lines (ask "b1" "b2" [("kinds", Json.arr #["PROM"])])).take 3 =
  ["Comparison of the readings of b1 and b2.", "Agreement: no item that a rule compares.",
   "Contested: 0 findings."]

-- The two readers are compared in the order of their names, so each order of the request
-- gives the same comparison and the same findings.
#guard ask "b2" "b1" == ask "b1" "b2"

-- A reading agrees with itself: the findings are its live alternatives.
#guard checks (ask "b1" "b1") = ["DIFF-REF"]
#guard checks (ask "b2" "b2") = []
#guard (lines (ask "b1" "b1")).head? = some "Comparison of the reading of b1 and the same reading."

/-! ## The intent sheet and a reading -/

/-- The response to a request with the intent sheet of the tests. -/
def withSheet (a b : String) : Json := ask a b [("intent", sheetRecord)]

#guard (field (withSheet "intent" "b1") "a", field (withSheet "intent" "b1") "b") =
  (some "\"intent\"", some "\"b1\"")
-- The sheet is the first side, in each order of the request.
#guard withSheet "b1" "intent" == withSheet "intent" "b1"
#guard checks (withSheet "intent" "b1") = ["DIFF-UNIT", "DIFF-REF", "DIFF-UNIT", "DIFF-REF"]
#guard (lines (withSheet "intent" "b1")).take 4 =
  ["Comparison of the intent sheet and the reading of b1.",
   "Agreement: REF 1 of 2, UNIT 0 of 2, THESIS 1 of 1.",
   "Claims of the sheet with a place and no aligned unit: 1.",
   "Contested: 4 findings."]
#guard field (withSheet "intent" "b1") "unaligned" = some "{\"a\":1,\"b\":0}"

/-- The flags of the findings of a response. -/
def flags (response : Json) : List (Option String) :=
  ((response.getObjVal? "findings" >>= (·.getArr?)).toOption.getD #[]).toList.map fun item =>
    (item.getObjVal? "flags").toOption.map (·.compress)

-- A finding has the flags that it has in the report of the version. The two readers are fresh
-- readers, and each of them does not agree with the sheet about the paragraph of the opponent
-- and about the word `they`: these findings are corroborated.
#guard checks (withSheet "intent" "b1") = ["DIFF-UNIT", "DIFF-REF", "DIFF-UNIT", "DIFF-REF"]
#guard flags (withSheet "intent" "b1") =
  [some "[]", some "[]", some "[\"corroborated\"]", some "[\"corroborated\"]"]
#guard flags (ask "b1" "b2") = List.replicate 6 (some "[]")

/-! ## Rejected requests -/

/-- The record of the first reading with a unit of words that the paragraph does not have: a
person changed the file. -/
def damaged : Json :=
  record { first with units := first.units ++ [BarocoTest.Read.Comparison.unit "u9" 0 99] }

-- A reading with a fault of its form takes no part in a comparison.
#guard rejection (ask "b1" "b2" [("readings",
    Json.mkObj [("b1", damaged), ("b2", record second)])]) =
  some ("bad-reading",
        "The reading of the reader \"b1\" has a fault of its form. Call report for its " ++
        "findings, and send the reading again with reading_put.")


#guard rejection (ask "b1" "b7") =
  some ("unknown-reader",
        "There is no reading of the reader \"b7\". The readers with a reading are: b1, b2.")
#guard rejection (ask "intent" "b1") =
  some ("no-intent",
        "The version has no intent sheet. Call intent_put first, or compare the readings of " ++
        "two readers.")
#guard rejection (withSheet "intent" "intent") =
  some ("bad-request",
        "The fields \"a\" and \"b\" must not both be \"intent\": compare the intent sheet with " ++
        "the reading of a reader.")
#guard rejection (ask "b1" "B 2") =
  some ("bad-request",
        "The field \"b\" must be the name of a reader: lower-case letters, digits and " ++
        "hyphens, with a letter first, such as \"b1\", and not the word \"intent\".")
#guard rejection (ask "b1" "b2" [("kinds", Json.arr #["HEDGE"])]) =
  some ("bad-request",
        "The field \"kinds[0]\" must be \"REF\", \"CONN\", \"ATTR\", \"QUEST\", \"SCOPE\", " ++
        "\"MODAL\", \"UNIT\", \"STEP\", \"THESIS\", \"STANCE\", \"PROM\", \"BACK\", " ++
        "\"QUANT\", \"NEGC\", \"TERM\", \"DEF\", \"CMP\", \"EX\", \"QUOTE\", \"CITE\" or " ++
        "\"RANGE\".")
#guard rejection (ask "b1" "b2" [("kinds", Json.arr #[])]) =
  some ("bad-request", "The field \"kinds\" must name one kind at least.")
#guard rejection (ask "b1" "b2" [("kinds", Json.arr #["REF", "REF"])]) =
  some ("bad-request", "The field \"kinds[1]\" repeats the kind \"REF\".")
#guard (rejection (ask "b1" "b2" [("doc", "essay-0a1b@v001")])).map (·.1) = some "bad-request"

end BarocoTest.Command.Diff
