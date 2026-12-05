import Baroco.Command.Obligations
import Baroco.Wire.Cli

/-!
# Tests for the subcommand `obligations`

The golden tests in `fixtures/golden/obligations` compare whole responses.
These tests look at single fields.
-/

namespace BarocoTest.Command.Obligations

open Lean (Json)
open Baroco
open Baroco.Source

/-- The paragraph of the worked example of the specification, appendix C. -/
def worked : String :=
  "Every event has a cause. So there is something that caused every event. " ++
  "If something caused every event, it existed before anything else. " ++
  "Therefore something existed before anything else."

/-- The lexicon of the tests: a base document with some triggers. -/
def lexicon : Json :=
  (Json.parse <|
    "{\"base\": {\"schema\": \"baroco/0.1\", \"cls\": {}, \"trigger\": {" ++
    "\"REF\": {\"it\": {}, \"that\": {\"narrow\": [\"PRON\", \"DET\"]}}, " ++
    "\"CONN\": {\"so\": {\"types\": [\"inference\"]}, \"if\": {\"types\": [\"condition\"]}, " ++
    "\"therefore\": {\"types\": [\"inference\"]}, " ++
    "\"before\": {\"types\": [\"temporal\"], \"narrow\": [\"SCONJ\", \"CCONJ\"]}}, " ++
    "\"STANCE\": {\"of course\": {}}}}}").toOption.getD .null

/-- The response to a request for the obligations of the text `text`, with the other fields
`more`. -/
def ask (text : String) (more : List (String × Json) := []) : Json :=
  let parts := layout text.toList
  let common : List (String × Json) :=
    [("schema", "baroco/0.1"), ("source", text), ("lexicon", lexicon),
     ("blocks", Wire.encodeBlocks text.toList parts (Wire.lastId parts))]
  let request := Json.mkObj (common ++ more)
  (Json.parse (Wire.respond Command.obligations request.compress).stdout).toOption.getD .null

/-- A field of a response, as compact JSON. -/
def field (response : Json) (name : String) : Option String :=
  (response.getObjVal? name).toOption.map (·.compress)

/-- The lines of the text of a response. -/
def lines (response : Json) : List String :=
  ((response.getObjValAs? String "text").toOption.getD "").splitOn "\n"

/-- The items of a field of a response that is a list. -/
def items (response : Json) (name : String) : List Json :=
  ((response.getObjVal? name >>= (·.getArr?)).toOption.getD #[]).toList

/-- The ids of the obligations of a response. -/
def ids (response : Json) : List String :=
  (items response "obligations").filterMap fun item => (item.getObjValAs? String "id").toOption

/-- The code and the message of a rejection. -/
def rejection (response : Json) : Option (String × String) :=
  (response.getObjVal? "error").toOption.bind fun error =>
    match error.getObjValAs? String "code", error.getObjValAs? String "message" with
    | .ok code, .ok message => some (code, message)
    | _, _ => none

/-- A list of strings as JSON. -/
def texts (values : List String) : Json := Json.arr (values.map Json.str).toArray

/-! ## The worked example -/

#guard ids (ask worked) =
  ["O:p01:UNIT:0", "O:p01:UNIT:6", "O:p01:CONN:6", "O:p01:UNIT:15", "O:p01:CONN:15",
   "O:p01:REF:21", "O:p01:UNIT:27", "O:p01:CONN:27"]
-- The record of an obligation of a sentence, and of a trigger.
#guard ((items (ask worked) "obligations").take 3).map (·.compress) =
  ["{\"answer_type\":\"units\",\"id\":\"O:p01:UNIT:0\",\"kind\":\"UNIT\",\"para\":\"p01\"," ++
   "\"question\":\"What does this sentence say, with what force, and who says it?\"," ++
   "\"source\":\"sentence\",\"span\":[0,6]}",
   "{\"answer_type\":\"units\",\"id\":\"O:p01:UNIT:6\",\"kind\":\"UNIT\",\"para\":\"p01\"," ++
   "\"question\":\"What does this sentence say, with what force, and who says it?\"," ++
   "\"source\":\"sentence\",\"span\":[6,15]}",
   "{\"answer_type\":\"relation\",\"id\":\"O:p01:CONN:6\",\"kind\":\"CONN\",\"para\":\"p01\"," ++
   "\"question\":\"Which relation does \\\"So\\\" signal, and between which units?\"," ++
   "\"source\":\"trigger\",\"span\":[6,7],\"trigger\":\"so\"}"]
-- The narrow forms `that` and `before` raise nothing, and the response counts their places.
#guard field (ask worked) "silent" =
  some ("[{\"count\":1,\"kind\":\"REF\",\"trigger\":\"that\"}," ++
        "{\"count\":2,\"kind\":\"CONN\",\"trigger\":\"before\"}]")
#guard field (ask worked) "in_force" = some "[]"
#guard lines (ask worked) =
  ["Obligations: 8 (UNIT 4, REF 1, CONN 3).",
   "O:p01:UNIT:0 [0, 6) What does this sentence say, with what force, and who says it?",
   "O:p01:UNIT:6 [6, 15) What does this sentence say, with what force, and who says it?",
   "O:p01:CONN:6 [6, 7) Which relation does \"So\" signal, and between which units?",
   "O:p01:UNIT:15 [15, 27) What does this sentence say, with what force, and who says it?",
   "O:p01:CONN:15 [15, 16) Which relation does \"If\" signal, and between which units?",
   "O:p01:REF:21 [21, 22) What does \"it\" refer to?",
   "O:p01:UNIT:27 [27, 34) What does this sentence say, with what force, and who says it?",
   "O:p01:CONN:27 [27, 28) Which relation does \"Therefore\" signal, and between which units?",
   "Places where a narrow form raised no obligation: 3 (REF that 1, CONN before 2)."]

/-! ## An order of scope -/

/-- A lexicon with scope-bearing forms: a quantifier, and a weak form of the kind `SCOPE`. -/
def bearing : Json :=
  (Json.parse <|
    "{\"base\": {\"schema\": \"baroco/0.1\", \"cls\": {}, \"trigger\": {" ++
    "\"QUANT\": {\"every\": {}}, \"SCOPE\": {\"a\": {\"weak\": true}}}}}").toOption.getD .null

/-- The response for the first sentence of the worked example, with the scope-bearing
forms. -/
def ordered : Json := ask "Every event has a cause." [("lexicon", bearing)]

-- The record of an obligation of the kind `SCOPE` has the words of each of its items. A
-- sentence raises the obligation, so the record has no trigger.
#guard ((items ordered "obligations").filter fun item =>
    (item.getObjValAs? String "kind").toOption == some "SCOPE").map (·.compress) =
  ["{\"answer_type\":\"order\",\"id\":\"O:p01:SCOPE:0\",\"items\":[[0,1],[3,4]]," ++
   "\"kind\":\"SCOPE\",\"para\":\"p01\"," ++
   "\"question\":\"Which takes scope over which: \\\"Every\\\" (0), \\\"a\\\" (3)?\"," ++
   "\"source\":\"sentence\",\"span\":[0,6]}"]
#guard lines ordered =
  ["Obligations: 3 (UNIT 1, SCOPE 1, QUANT 1).",
   "O:p01:UNIT:0 [0, 6) What does this sentence say, with what force, and who says it?",
   "O:p01:SCOPE:0 [0, 6) Which takes scope over which: \"Every\" (0), \"a\" (3)?",
   "O:p01:QUANT:0 [0, 1) How many does \"Every\" say, and of which things?"]
-- No other record has the field.
#guard ((items ordered "obligations").filter fun item =>
    (item.getObjVal? "items").toOption.isSome).length = 1

/-! ## The paragraphs and the kinds of a request -/

/-- A text of two paragraphs. -/
def two : String := "It follows. So what?\n\nOf course it does."

#guard ids (ask two) =
  ["O:p01:UNIT:0", "O:p01:REF:0", "O:p01:UNIT:3", "O:p01:CONN:3", "O:p01:QUEST:3",
   "O:p02:UNIT:0", "O:p02:STANCE:0", "O:p02:REF:2"]
-- A request can name paragraphs: the response has the obligations of these paragraphs, in
-- the order of the request.
#guard ids (ask two [("paras", texts ["p02"])]) =
  ["O:p02:UNIT:0", "O:p02:STANCE:0", "O:p02:REF:2"]
#guard ids (ask two [("paras", texts ["p02", "p01"])]) =
  ["O:p02:UNIT:0", "O:p02:STANCE:0", "O:p02:REF:2",
   "O:p01:UNIT:0", "O:p01:REF:0", "O:p01:UNIT:3", "O:p01:CONN:3", "O:p01:QUEST:3"]
-- A request can name kinds: the response has the obligations of these kinds.
#guard ids (ask two [("kinds", texts ["REF", "QUEST"])]) =
  ["O:p01:REF:0", "O:p01:QUEST:3", "O:p02:REF:2"]
#guard (lines (ask two [("kinds", texts ["REF", "QUEST"])])).head? =
  some "Obligations: 3 (REF 2, QUEST 1)."
#guard lines (ask two [("kinds", texts ["PROM"])]) = ["Obligations: 0."]
-- The silent places are those of the kinds of the request.
#guard field (ask worked [("kinds", texts ["REF"])]) "silent" =
  some "[{\"count\":1,\"kind\":\"REF\",\"trigger\":\"that\"}]"
#guard (lines (ask worked [("kinds", texts ["REF"])])).getLast? =
  some "Places where a narrow form raised no obligation: 1 (REF that 1)."
#guard field (ask worked [("kinds", texts ["UNIT"])]) "silent" = some "[]"

/-! ## A request with syntax annotations -/

/-- A row of a file with the columns ID, FORM, UPOS, HEAD and DEPREL. The lemma is the form. -/
def line (id form upos head deprel : String) : String :=
  "\t".intercalate [id, form, form, upos, "_", "_", head, deprel, "_", "_"]

/-- The annotation of `We know that it holds.` where `that` has the part of speech `upos`. -/
def annotation (upos : String) : String :=
  "\n".intercalate
    [line "1" "We" "PRON" "2" "nsubj", line "2" "know" "VERB" "0" "root",
     line "3" "that" upos "5" "mark", line "4" "it" "PRON" "5" "nsubj",
     line "5" "holds" "VERB" "2" "ccomp", line "6" "." "PUNCT" "2" "punct", ""]

/-- The response for `We know that it holds.` with the annotation of the reader `s1`. -/
def known (upos : String) : Json :=
  ask "We know that it holds."
    [("syntax", Json.mkObj [("s1", Json.mkObj [("p01", annotation upos)])])]

-- With an annotation in force, the head of each clause raises a unit, and the response names
-- the reader of the annotation.
#guard ids (known "SCONJ") = ["O:p01:UNIT:0", "O:p01:UNIT:1", "O:p01:REF:3", "O:p01:UNIT:4"]
#guard field (known "SCONJ") "in_force" = some "[{\"para\":\"p01\",\"reader\":\"s1\"}]"
#guard ((items (known "SCONJ") "obligations").drop 1 |>.take 1).map (·.compress) =
  ["{\"answer_type\":\"units\",\"id\":\"O:p01:UNIT:1\",\"kind\":\"UNIT\",\"para\":\"p01\"," ++
   "\"question\":\"What does the clause with the head \\\"know\\\" say, with what force, " ++
   "and who says it?\",\"source\":\"clause\",\"span\":[1,2]}"]
#guard (lines (known "SCONJ")).drop 5 =
  ["Places where a narrow form raised no obligation: 1 (REF that 1).",
   "Syntax in force: s1 for p01."]
-- A narrow form raises an obligation with one of its parts of speech.
#guard ids (known "PRON") =
  ["O:p01:UNIT:0", "O:p01:UNIT:1", "O:p01:REF:2", "O:p01:REF:3", "O:p01:UNIT:4"]
#guard field (known "PRON") "silent" = some "[]"
-- An annotation of other words is stale, so it is not in force.
#guard field (ask "We know that it holds!"
    [("syntax", Json.mkObj [("s1", Json.mkObj [("p01", annotation "SCONJ")])])]) "in_force" =
  some "[]"

/-! ## Rejected requests -/

#guard rejection (ask two [("kinds", texts ["REF", "HEDGE"])]) =
  some ("bad-request",
        "The field \"kinds[1]\" must be \"UNIT\", \"REF\", \"CONN\", \"ATTR\", \"STANCE\", " ++
        "\"QUEST\", \"PROM\", \"BACK\", \"SCOPE\", \"MODAL\", \"QUANT\", \"NEGC\", " ++
        "\"TERM\", \"DEF\", \"CMP\", \"EX\", \"QUOTE\", \"CITE\" or \"RANGE\".")
#guard rejection (ask two [("kinds", texts [])]) =
  some ("bad-request", "The field \"kinds\" must name one kind at least.")
#guard rejection (ask two [("kinds", texts ["REF", "UNIT", "REF"])]) =
  some ("bad-request", "The field \"kinds[2]\" repeats the kind \"REF\".")
#guard (rejection (ask two [("paras", texts ["p03"])])).map (·.1) = some "unknown-paragraph"
#guard (rejection (ask two [("reader", "b1")])).map (·.1) = some "bad-request"

end BarocoTest.Command.Obligations
