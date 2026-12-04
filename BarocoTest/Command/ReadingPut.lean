import Baroco.Command.ReadingPut
import Baroco.Wire.Cli

/-!
# Tests for the subcommand `reading_put`

The golden tests in `fixtures/golden/reading_put` compare whole responses.
These tests look at single fields.
-/

namespace BarocoTest.Command.ReadingPut

open Lean (Json)
open Baroco
open Baroco.Source

/-- The paragraph of the worked example of the specification, appendix C. -/
def worked : String :=
  "Every event has a cause. So there is something that caused every event. " ++
  "If something caused every event, it existed before anything else. " ++
  "Therefore something existed before anything else."

/-- The lexicon of the tests: a base document with the triggers of the worked example. -/
def lexicon : Json :=
  (Json.parse <|
    "{\"base\": {\"schema\": \"baroco/0.1\", \"cls\": {}, \"trigger\": {" ++
    "\"REF\": {\"it\": {}, \"that\": {\"narrow\": [\"PRON\", \"DET\"]}}, " ++
    "\"CONN\": {\"so\": {\"types\": [\"inference\"]}, \"if\": {\"types\": [\"condition\"]}, " ++
    "\"therefore\": {\"types\": [\"inference\"]}, " ++
    "\"before\": {\"types\": [\"temporal\"], \"narrow\": [\"SCONJ\", \"CCONJ\"]}}}}}").toOption.getD .null

/-- The JSON value of a text. -/
def json (text : String) : Json := (Json.parse text).toOption.getD .null

/-- The record of the blind reader `b1`. -/
def b1 : Json :=
  json "{\"id\": \"b1\", \"role\": \"blind\", \"independence\": \"fresh\", \"saw\": [\"text\", \"words\"]}"

/-- A place of the first paragraph, as JSON text. -/
def at_ (start stop : Nat) : String := s!"\{\"para\": \"p01\", \"span\": [{start}, {stop}]}"

/-- A unit of the first paragraph that the author asserts, as JSON text. -/
def unit (id : String) (start stop : Nat) : String :=
  s!"\{\"id\": \"{id}\", \"para\": \"p01\", \"span\": [{start}, {stop}], \"force\": \"assert\", " ++
  "\"holder\": \"author\", \"ctx\": \"root\"}"

/-- The four units of the reading of the worked example. -/
def units : Json :=
  json s!"[{unit "u1" 0 5}, {unit "u2" 7 14}, {unit "u3" 15 26}, {unit "u4" 28 33}]"

/-- The chain of the reading of the worked example. -/
def chains : Json :=
  json ("[{\"id\": \"e1\", \"label\": \"the first cause\", \"kind\": \"abstract\", " ++
        s!"\"mentions\": [{at_ 16 17}, {at_ 21 22}]}]")

/-- The four answers of the reading of the worked example. -/
def answers : Json :=
  json ("{\"O:p01:CONN:6\": {\"type\": \"inference\", \"from\": [\"u1\"], \"to\": \"u2\", " ++
        "\"mode\": \"deductive\"}, " ++
        s!"\"O:p01:CONN:15\": \{\"type\": \"condition\", \"from\": [{at_ 16 20}], \"to\": {at_ 21 26}}, " ++
        s!"\"O:p01:REF:21\": \{\"type\": \"bound\", \"ante\": {at_ 16 17}}, " ++
        "\"O:p01:CONN:27\": {\"type\": \"inference\", \"from\": [\"u2\", \"u3\"], \"to\": \"u4\", " ++
        "\"mode\": \"deductive\"}}")

/-- The gist of the reading of the worked example. -/
def gist : Json :=
  json "{\"thesis\": \"u4\", \"supports\": [\"u1\", \"u3\"], \"unargued\": [\"u1\", \"u3\"]}"

/-- The response to a request with the sections `sections` for the text `text`. `stored` is
the stored reading of the reader, and `log` is the findings log. -/
def put (sections : List (String × Json)) (stored : Option Json := none)
    (log : List Json := []) (text : String := worked) (reader : Json := b1) : Json :=
  let parts := layout text.toList
  let common : List (String × Json) :=
    [("schema", "baroco/0.1"), ("source", text), ("lexicon", lexicon), ("reader", reader),
     ("blocks", Wire.encodeBlocks text.toList parts (Wire.lastId parts)),
     ("log", Json.arr log.toArray)]
  let request := Json.mkObj (common ++ sections ++ (stored.map (("reading", ·))).toList)
  (Json.parse (Wire.respond Command.readingPut request.compress).stdout).toOption.getD .null

/-- A field of a response, as compact JSON. -/
def field (response : Json) (name : String) : Option String :=
  (response.getObjVal? name).toOption.map (·.compress)

/-- The lines of the text of a response. -/
def lines (response : Json) : List String :=
  ((response.getObjValAs? String "text").toOption.getD "").splitOn "\n"

/-- The items of a field of a response that is a list. -/
def items (response : Json) (name : String) : List Json :=
  ((response.getObjVal? name >>= (·.getArr?)).toOption.getD #[]).toList

/-- The record of the stored reading of a response. -/
def record (response : Json) : Option Json := (response.getObjVal? "reading").toOption

/-- The ids of the items of a section of the record of a response. -/
def idsOf (response : Json) (section_ : String) : List String :=
  match (record response).bind fun found => (found.getObjVal? section_).toOption with
  | some (.arr found) => found.toList.filterMap fun item => (item.getObjValAs? String "id").toOption
  | some (.obj found) => found.keys
  | _ => []

/-- The code and the message of a rejection. -/
def rejection (response : Json) : Option (String × String) :=
  (response.getObjVal? "error").toOption.bind fun error =>
    match error.getObjValAs? String "code", error.getObjValAs? String "message" with
    | .ok code, .ok message => some (code, message)
    | _, _ => none

/-- The whole reading of the worked example, in one call. -/
def whole : Json := put [("chains", chains), ("units", units), ("answers", answers), ("gist", gist)]

/-! ## A reading in one call -/

#guard field whole "accepted" = some "true" && field whole "changed" = some "true"
#guard field whole "reader" = some "\"b1\""
#guard field whole "counts" =
  some ("{\"answers\":4,\"attacks\":0,\"bridges\":0,\"chains\":1,\"forms\":0,\"gist\":true,\"props\":0,\"reviews\":0,\"steps\":0," ++
        "\"thesis\":false,\"units\":4}")
#guard field whole "obligations" =
  some ("[{\"kind\":\"UNIT\",\"na\":0,\"open\":0,\"total\":4}," ++
        "{\"kind\":\"REF\",\"na\":0,\"open\":0,\"total\":1}," ++
        "{\"kind\":\"CONN\",\"na\":0,\"open\":0,\"total\":3}]")
#guard field whole "open" = some "[]" && field whole "open_total" = some "0"
#guard field whole "findings" = some "[]" && field whole "append" = some "[]"
#guard field whole "stale" = some "[]"
#guard field whole "scope" = some "[\"p01\"]"
#guard lines whole =
  ["Accepted the reading of the reader b1: 1 chain, 4 units, 4 answers, a gist.",
   "The reading has units or answers for each paragraph.",
   "Obligations: 8 (UNIT 4, REF 1, CONN 3). Open: 0.",
   "Reading: 0 findings."]
-- The record for the workspace has the sections, and the stamp of the paragraph.
#guard idsOf whole "units" = ["u1", "u2", "u3", "u4"] && idsOf whole "chains" = ["e1"]
#guard idsOf whole "answers" = ["O:p01:CONN:15", "O:p01:CONN:27", "O:p01:CONN:6", "O:p01:REF:21"]
#guard ((record whole).bind fun found => (found.getObjVal? "paras").toOption).map (·.compress) =
  some ("{\"p01\":\"" ++ Wire.sha256 worked ++ "\"}")
#guard ((record whole).bind fun found => (found.getObjVal? "gist").toOption) == some gist

-- The same sections a second time change nothing.
#guard field (put [("units", units), ("answers", answers)] (record whole)) "changed" = some "false"
#guard record (put [("units", units)] (record whole)) == record whole
#guard (lines (put [("units", units)] (record whole))).head? =
  some "Accepted the reading of the reader b1, with no change: 1 chain, 4 units, 4 answers, a gist."

/-! ## A reading in more than one call -/

/-- The first call of a reader: the units only. -/
def first : Json := put [("units", units)]

-- The obligations with no answer are open: the response counts them and lists them. They
-- are no findings.
#guard lines first =
  ["Accepted the reading of the reader b1: 0 chains, 4 units, 0 answers.",
   "The reading has units or answers for each paragraph.",
   "Obligations: 8 (UNIT 4, REF 1, CONN 3). Open: 4 (REF 1, CONN 3).",
   "O:p01:CONN:6 [6, 7) Which relation does \"So\" signal, and between which units?",
   "O:p01:CONN:15 [15, 16) Which relation does \"If\" signal, and between which units?",
   "O:p01:REF:21 [21, 22) What does \"it\" refer to?",
   "O:p01:CONN:27 [27, 28) Which relation does \"Therefore\" signal, and between which units?",
   "Reading: 0 findings."]
#guard field first "open_total" = some "4" && field first "findings_total" = some "0"
#guard ((items first "open").map fun item => (item.getObjValAs? String "id").toOption) =
  [some "O:p01:CONN:6", some "O:p01:CONN:15", some "O:p01:REF:21", some "O:p01:CONN:27"]
-- A unit that is not there is an open obligation of the kind `UNIT`.
#guard (lines (put [("units", json s!"[{unit "u1" 0 5}]")])).take 4 =
  ["Accepted the reading of the reader b1: 0 chains, 1 unit, 0 answers.",
   "The reading has units or answers for each paragraph.",
   "Obligations: 8 (UNIT 4, REF 1, CONN 3). Open: 7 (UNIT 3, REF 1, CONN 3).",
   "O:p01:UNIT:6 [6, 15) What does this sentence say, with what force, and who says it?"]
-- The second call merges the answers into the stored reading.
#guard (lines (put [("answers", answers)] (record first))) =
  ["Accepted the reading of the reader b1: 0 chains, 4 units, 4 answers.",
   "The reading has units or answers for each paragraph.",
   "Obligations: 8 (UNIT 4, REF 1, CONN 3). Open: 0.",
   "Reading: 0 findings."]
-- A reason for no answer is in the numbers.
#guard (lines (put [("answers", json "{\"O:p01:REF:21\": {\"na\": \"other-sense\"}}")]
    (record whole))).drop 2 =
  ["Obligations: 8 (UNIT 4, REF 1, CONN 3). Open: 0. Reasons for no answer: 1 (REF 1).",
   "Reading: 0 findings."]
-- A call can remove items by their ids.
#guard (fun response : Json => (idsOf response "units", idsOf response "chains",
    idsOf response "answers", field response "open_total"))
    (put [("remove", json "[\"e1\", \"O:p01:REF:21\"]")] (record whole)) =
  (["u1", "u2", "u3", "u4"], [], ["O:p01:CONN:15", "O:p01:CONN:27", "O:p01:CONN:6"], some "1")

/-! ## A reading of a part of a document -/

/-- A text of three paragraphs. The third one is a code span, which has no word. -/
def three : String := "It follows. So what?\n\nIf it holds, it holds.\n\n`x`"

/-- A call with a unit of the second paragraph of the three paragraphs. -/
def part : Json :=
  put [("units", json ("[{\"id\": \"u1\", \"para\": \"p02\", \"span\": [0, 6], " ++
    "\"force\": \"assert\", \"holder\": \"author\", \"ctx\": \"root\"}]"))] none [] three

-- A reading reads the paragraphs in which it has a unit or an answer. The response counts
-- and lists the obligations of these paragraphs only: the reader was not asked for more.
#guard field part "scope" = some "[\"p02\"]"
#guard lines part =
  ["Accepted the reading of the reader b1: 0 chains, 1 unit, 0 answers.",
   "The reading has units or answers for 1 of 2 paragraphs: p02.",
   "Obligations: 4 (UNIT 1, REF 2, CONN 1). Open: 3 (REF 2, CONN 1).",
   "O:p02:CONN:0 [0, 1) Which relation does \"If\" signal, and between which units?",
   "O:p02:REF:1 [1, 2) What does \"it\" refer to?",
   "O:p02:REF:4 [4, 5) What does \"it\" refer to?",
   "Reading: 0 findings."]
#guard field part "obligations" =
  some ("[{\"kind\":\"UNIT\",\"na\":0,\"open\":0,\"total\":1}," ++
        "{\"kind\":\"REF\",\"na\":0,\"open\":2,\"total\":2}," ++
        "{\"kind\":\"CONN\",\"na\":0,\"open\":1,\"total\":1}]")
-- An answer puts its paragraph among those that the reading reads. The words that an answer
-- names do not.
#guard field (put [("answers", json ("{\"O:p02:REF:1\": {\"type\": \"discourse\", \"range\": " ++
    "{\"para\": \"p01\", \"span\": [0, 3]}}}"))] none [] three) "scope" = some "[\"p02\"]"
-- A reading with no unit and no answer reads no paragraph.
#guard (lines (put [] none [] three)).drop 1 =
  ["The reading has no unit and no answer.", "Obligations: 0. Open: 0.", "Reading: 0 findings."]
#guard field (put [] none [] three) "scope" = some "[]"

/-! ## A reading with a map -/

/-- The map of the worked example: a step for each of its two inferences. -/
def argMap : Json :=
  json ("{\"props\": {\"P1\": {\"gloss\": \"Each event has some cause.\"}, " ++
        "\"C1\": {\"gloss\": \"One thing caused each event.\"}, " ++
        "\"P2\": {\"gloss\": \"The cause of each event was before each other thing.\"}, " ++
        "\"C2\": {\"gloss\": \"One thing was before each other thing.\"}}, " ++
        "\"steps\": [{\"id\": \"s1\", \"prems\": [\"P1\"], \"concl\": \"C1\", " ++
        "\"mode\": \"deductive\", \"marker\": \"O:p01:CONN:6\", \"ctx\": \"root\"}, " ++
        "{\"id\": \"s2\", \"prems\": [\"C1\", \"P2\"], \"concl\": \"C2\", " ++
        "\"mode\": \"deductive\", \"marker\": \"O:p01:CONN:27\", \"ctx\": \"root\"}], " ++
        "\"thesis\": \"C2\"}")

/-- The response to a call with the map, for the stored reading of the worked example. -/
def mapped : Json := put [("map", argMap)] (record whole)

-- A call can send the map of a reading. The response has the numbers of its items, and the
-- record for the workspace has the map.
#guard field mapped "accepted" = some "true" && field mapped "changed" = some "true"
#guard field mapped "counts" =
  some ("{\"answers\":4,\"attacks\":0,\"bridges\":0,\"chains\":1,\"forms\":0,\"gist\":true,\"props\":4,\"reviews\":0,\"steps\":2," ++
        "\"thesis\":true,\"units\":4}")
#guard (lines mapped).head? =
  some ("Accepted the reading of the reader b1: 1 chain, 4 units, 4 answers, a map with " ++
        "4 propositions, 2 steps and 0 attacks, a gist.")
#guard (((record mapped).bind fun found => (found.getObjVal? "map").toOption).bind fun map =>
    (map.getObjVal? "thesis").toOption) == some (Json.str "C2")
-- A reading with no map has no field for it in its record.
#guard ((record whole).bind fun found => (found.getObjVal? "map").toOption).isNone
-- The same map a second time changes nothing.
#guard field (put [("map", argMap)] (record mapped)) "changed" = some "false"
-- A call can remove a step by its id, and the other items stay.
#guard field (put [("remove", json "[\"s2\"]")] (record mapped)) "counts" =
  some ("{\"answers\":4,\"attacks\":0,\"bridges\":0,\"chains\":1,\"forms\":0,\"gist\":true,\"props\":4,\"reviews\":0,\"steps\":1," ++
        "\"thesis\":true,\"units\":4}")
-- A map that names a proposition that the reading does not have rejects the call.
#guard (items (put [("map", json ("{\"steps\": [{\"id\": \"s3\", \"prems\": [\"P9\"], " ++
    "\"concl\": \"C2\", \"mode\": \"deductive\", \"marker\": null, \"ctx\": \"root\"}]}"))]
    (record mapped)) "findings").map (fun item => (item.getObjValAs? String "check").toOption) =
  [some "READ-WF-RESOLVE"]
-- The marker of a step is an obligation that the reading answers with an inference.
#guard (lines (put [("map", json ("{\"steps\": [{\"id\": \"s3\", \"prems\": [\"P1\"], " ++
    "\"concl\": \"C2\", \"mode\": \"deductive\", \"marker\": \"O:p01:CONN:15\", " ++
    "\"ctx\": \"root\"}]}"))] (record mapped))).drop 1 =
  ["READ-WF-RESOLVE error p01 [15, 16) \"If\": The step \"s3\" has the marker O:p01:CONN:15, " ++
   "and the reading has no answer of the type inference to this obligation."]

/-! ## A reading with an error -/

/-- A call whose answer names a unit that the reading does not have. -/
def dangling : Json :=
  put [("units", units), ("answers", json ("{\"O:p01:CONN:6\": {\"type\": \"inference\", " ++
    "\"from\": [\"u1\"], \"to\": \"u9\", \"mode\": \"deductive\"}}"))]

#guard field dangling "accepted" = some "false" && record dangling == none
#guard field dangling "changed" = none && field dangling "open" = none
#guard lines dangling =
  ["Rejected the reading of the reader b1: 1 error. Correct the sections and send them again.",
   "READ-WF-RESOLVE error p01 [6, 7) \"So\": The answer to O:p01:CONN:6 names the unit \"u9\", " ++
   "and the reading has no such unit."]
-- The findings of a rejected reading have no id, and the log gets no record.
#guard ((items dangling "findings").map fun item =>
    ((item.getObjValAs? String "check").toOption, (item.getObjVal? "id").toOption.isSome)) =
  [(some "READ-WF-RESOLVE", false)]
#guard field dangling "append" = some "[]" && field dangling "findings_total" = some "1"
-- Units that overlap, and an antecedent after its word, are errors too.
#guard (lines (put [("units", json s!"[{unit "u1" 0 5}, {unit "u2" 3 9}]")])).drop 1 =
  ["READ-COVER error p01 [3, 5) \"a cause\": The units \"u1\" and \"u2\" share these words, and " ++
   "neither has each word of the other. Two units share words only if one of them is inside " ++
   "the other."]
#guard (lines (put [("answers", json (s!"\{\"O:p01:REF:21\": \{\"type\": \"bound\", " ++
    s!"\"ante\": {at_ 28 29}}}"))])).drop 1 =
  ["OBL-ANTE error p01 [21, 22) \"it\": The antecedent of this answer is the words [28, 29) " ++
   "of p01, which do not start before the word. An antecedent starts before its word, unless " ++
   "the answer has the flag cataphoric."]
-- A fault of the form comes before the other errors.
#guard ((items (put [("units", json s!"[{unit "u1" 0 5}, {unit "u2" 3 9}, {unit "u2" 30 40}]")])
    "findings").map fun item => (item.getObjValAs? String "check").toOption) =
  [some "READ-WF-ID", some "READ-WF-SPAN"]

/-! ## A warning of an accepted reading -/

/-- A call with an answer to no obligation. -/
def unknown (log : List Json := []) : Json :=
  put [("answers", json "{\"O:p01:REF:3\": {\"type\": \"generic\"}}")] none log

-- The warning is a finding of the document: it has an id, and its record goes to the log.
#guard field (unknown) "accepted" = some "true"
#guard ((items (unknown) "findings").map fun item =>
    ((item.getObjValAs? String "id").toOption, (item.getObjValAs? String "check").toOption)) =
  [(some "F-0001", some "OBL-UNKNOWN")]
#guard (items (unknown) "append").map (·.compress) = (items (unknown) "findings").map (·.compress)
#guard (lines (unknown)).drop ((lines (unknown)).length - 2) =
  ["Reading: 1 finding.",
   "F-0001 OBL-UNKNOWN warn p01 [3, 4) \"a\": The answer to O:p01:REF:3 is an answer to no " ++
   "obligation: the document has no obligation with this id. Readers: b1."]
-- The same call with the log: the finding keeps its id, and the log gets no record.
#guard field (unknown (items (unknown) "append")) "append" = some "[]"

/-! ## A stored reading of another text -/

/-- The record of the whole reading with another stamp for its paragraph. -/
def other : Option Json :=
  (record whole).map fun found =>
    found.setObjVal! "paras" (Json.mkObj [("p01", String.ofList (List.replicate 64 '0'))])

-- The items of a paragraph whose text is another text now are removed before the merge.
#guard field (put [] other) "stale" = some "[\"p01\"]"
#guard (fun response : Json => (idsOf response "units", idsOf response "chains",
    idsOf response "answers")) (put [] other) = ([], [], [])
#guard lines (put [] other) =
  ["Accepted the reading of the reader b1: 0 chains, 0 units, 0 answers.",
   "Removed the stored items for p01: the text of this paragraph is another text now.",
   "The reading has no unit and no answer.",
   "Obligations: 0. Open: 0.",
   "Reading: 0 findings."]
#guard field (put [] other) "changed" = some "true"
#guard idsOf (put [("units", units)] other) "units" = ["u1", "u2", "u3", "u4"]

/-! ## Rejected requests -/

#guard rejection (put [] (record whole) [] worked
    (json "{\"id\": \"b2\", \"role\": \"blind\", \"independence\": \"fresh\", \"saw\": []}")) =
  some ("other-reader",
        "The stored reading is the reading of the reader \"b1\", and the request is for the " ++
        "reader \"b2\". Give the stored reading of the same reader, or no stored reading.")
#guard rejection (put [("remove", json "[\"u1\", \"the unit\"]")]) =
  some ("bad-request",
        "The field \"remove[1]\" must be the id of a chain, of a unit or of an item of the " ++
        "map, or the id of an obligation, such as \"O:p01:REF:21\".")
#guard (rejection (put [("remove", json "[\"O:p01:UNIT:0\"]")])).map (·.1) = some "bad-request"
#guard (rejection (put [("units", json "[{\"id\": \"u1\"}]")])).map (·.1) = some "bad-request"
#guard (rejection (put [("notes", "x")])).map (·.1) = some "bad-request"
#guard (rejection (put [("reading", json "{\"reader\": 1}")])).map (·.1) = some "bad-request"

end BarocoTest.Command.ReadingPut
