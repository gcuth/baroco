import Baroco.Command.BlindPacket
import Baroco.Wire.Cli

/-!
# Tests for the subcommand `blind_packet`

The golden tests in `fixtures/golden/blind_packet` compare whole responses.
These tests look at single fields, and at what a packet does not hold.
-/

namespace BarocoTest.Command.BlindPacket

open Lean (Json)
open Baroco
open Baroco.Source

/-- The protocol text of the tests. -/
def protocol : String := "# Protocol\n\nRead.\n"

/-- The lexicon of the tests: a base document with some triggers. -/
def lexicon : Json :=
  (Json.parse <|
    "{\"base\": {\"schema\": \"baroco/0.1\", \"cls\": {}, \"trigger\": {" ++
    "\"REF\": {\"it\": {}, \"that\": {\"narrow\": [\"PRON\", \"DET\"]}}, " ++
    "\"CONN\": {\"so\": {\"types\": [\"inference\"]}}, " ++
    "\"BACK\": {\"as noted\": {}}, \"STANCE\": {\"of course\": {}}}}}").toOption.getD .null

/-- The response to a request for a packet of the text `text`, with the other fields
`more`. A request has the level `words` if `more` does not give another one. -/
def ask (text : String) (more : List (String × Json) := []) : Json :=
  let parts := layout text.toList
  let common : List (String × Json) :=
    [("schema", "baroco/0.1"), ("source", text), ("lexicon", lexicon),
     ("blocks", Wire.encodeBlocks text.toList parts (Wire.lastId parts))]
  let level : List (String × Json) :=
    if more.any (·.1 == "level") then [] else [("level", "words")]
  let request := Json.mkObj (common ++ level ++ more)
  (Json.parse (Wire.respond (Command.blindPacket protocol) request.compress).stdout).toOption.getD
    .null

/-- A field of a response, as compact JSON. -/
def field (response : Json) (name : String) : Option String :=
  (response.getObjVal? name).toOption.map (·.compress)

/-- The text of a response. -/
def text (response : Json) : String := (response.getObjValAs? String "text").toOption.getD ""

/-- The lines of the text of a response. -/
def lines (response : Json) : List String := (text response).splitOn "\n"

/-- The code and the message of a rejection. -/
def rejection (response : Json) : Option (String × String) :=
  (response.getObjVal? "error").toOption.bind fun error =>
    match error.getObjValAs? String "code", error.getObjValAs? String "message" with
    | .ok code, .ok message => some (code, message)
    | _, _ => none

/-- A list of strings as JSON. -/
def texts (values : List String) : Json := Json.arr (values.map Json.str).toArray

/-- A reader record as JSON. -/
def record (id role independence : String) (saw : List String) : Json :=
  Json.mkObj [("id", id), ("role", role), ("independence", independence), ("saw", texts saw)]

/-- A document of four blocks. The third block has a comment of the author. -/
def four : String :=
  "# A title\n\nIt follows. So what?\n\nOf course it <!-- the first cause --> does.\n\nThe end."

/-! ## The packet of a new reader -/

-- A new reader gets the name `b1`, and the record of a new context that saw the text and the
-- word tables.
#guard field (ask four) "reader" =
  some "{\"id\":\"b1\",\"independence\":\"fresh\",\"role\":\"blind\",\"saw\":[\"text\",\"words\"]}"
#guard field (ask four) "level" = some "\"words\""
-- A request that names no paragraph gets the first paragraphs of the document.
#guard field (ask four) "paras" = some "[\"p01\",\"p02\",\"p03\",\"p04\"]"
#guard field (ask four) "before" = some "[]" && field (ask four) "later" = some "[]"
-- The response has the record of an empty reading for the workspace: the name is the name of
-- a reader of the version from then on.
#guard field (ask four) "reading" =
  some ("{\"answers\":{},\"chains\":[],\"paras\":{},\"reader\":{\"id\":\"b1\"," ++
        "\"independence\":\"fresh\",\"role\":\"blind\",\"saw\":[\"text\",\"words\"]}," ++
        "\"schema\":\"baroco/0.1\",\"units\":[]}")

/-- The packet for the second and the third paragraph. -/
def middle : Json := ask four [("paras", texts ["p03", "p02"])]

-- The packet has the text from the start of the document to the last paragraph that the
-- reader reads, in text order. The first block is context, and the last block is later.
#guard field middle "paras" = some "[\"p02\",\"p03\"]"
#guard field middle "before" = some "[\"p01\"]" && field middle "later" = some "[\"p04\"]"
#guard field middle "next" = some "[\"p04\"]" && field (ask four) "next" = some "[]"
#guard lines middle =
  ["Blind packet for the reader b1, at the level words.",
   "Paragraphs to read: p02, p03.",
   "Paragraphs of the context, with their text only: p01.",
   "Later paragraphs: p04.",
   "The next packet: call blind_packet with the reader \"b1\" and the paragraphs p04.",
   "The record of the reader, for the argument reader of reading_put: " ++
     "{\"id\":\"b1\",\"independence\":\"fresh\",\"role\":\"blind\",\"saw\":[\"text\",\"words\"]}",
   "",
   "# Protocol",
   "",
   "Read.",
   "",
   "# Paragraphs",
   "",
   "## p01 (heading), context",
   "",
   "# A title",
   "",
   "## p02 (para)",
   "",
   "It follows. So what?",
   "",
   "Words:",
   "0\tIt", "1\tfollows", "2\t.", "3\tSo", "4\twhat", "5\t?",
   "",
   "Obligations: 5 (UNIT 2, REF 1, CONN 1, QUEST 1).",
   "O:p02:UNIT:0 [0, 3) What does this sentence say, with what force, and who says it?",
   "O:p02:REF:0 [0, 1) What does \"It\" refer to?",
   "O:p02:UNIT:3 [3, 6) What does this sentence say, with what force, and who says it?",
   "O:p02:CONN:3 [3, 4) Which relation does \"So\" signal, and between which units?",
   "O:p02:QUEST:3 [3, 6) Is this a real question, and where does the text answer it?",
   "",
   "## p03 (para)",
   "",
   "Of course it  does.",
   "",
   "Words:",
   "0\tOf", "1\tcourse", "2\tit", "3\tdoes", "4\t.",
   "",
   "Obligations: 3 (UNIT 1, REF 1, STANCE 1).",
   "O:p03:UNIT:0 [0, 5) What does this sentence say, with what force, and who says it?",
   "O:p03:STANCE:0 [0, 2) What in the text supports the claim that \"Of course\" marks?",
   "O:p03:REF:2 [2, 3) What does \"it\" refer to?"]

/-! ## What a packet does not hold -/

-- A comment of the author is in no part of the packet: not in the text of a paragraph, and
-- not in the words that a question quotes.
#guard ((text (ask four)).splitOn "first cause").length = 1
#guard ((text (ask "It holds, as <!-- in the notes of the author --> noted. So it is.")).splitOn
    "notes of the author").length = 1
#guard (lines (ask "It holds, as <!-- in the notes of the author --> noted. So it is.")).contains
  "O:p01:BACK:3 [3, 5) What does \"as  noted\" point at?"

-- The request has no field for a reading, for the intent sheet or for the findings log.
#guard ["readings", "reading", "intent", "log", "doc", "records"].all fun name =>
  (rejection (ask four [(name, Json.mkObj [])])).map (·.1) == some "bad-request"
#guard (rejection (ask four [("readings", Json.mkObj [])])).map (·.2) =
  some ("The request has the unknown field \"readings\". The fields of this subcommand are: " ++
        "\"lexicon\", \"syntax\", \"readers\", \"paras\", \"level\", \"reader\", \"source\", " ++
        "\"blocks\".")

/-! ## The level `syntax` -/

/-- A row of a file with the columns ID, FORM, UPOS, HEAD and DEPREL. The lemma is the form. -/
def line (id form upos head deprel : String) : String :=
  "\t".intercalate [id, form, form, upos, "XP", "_", head, deprel, "_", "Note=mine"]

/-- An annotation of the second paragraph of the document, with a comment of its reader. -/
def annotation : String :=
  "\n".intercalate
    ["# the author means the proof", line "1" "It" "PRON" "2" "nsubj",
     line "2" "follows" "VERB" "0" "root", line "3" "." "PUNCT" "2" "punct", "",
     line "1" "So" "ADV" "2" "advmod", line "2" "what" "PRON" "0" "root",
     line "3" "?" "PUNCT" "2" "punct", ""]

/-- The annotations of the reader `s1`: the second paragraph only. -/
def layer : Json := Json.mkObj [("s1", Json.mkObj [("p02", annotation)])]

/-- The packet of the second and the third paragraph at the level `syntax`. -/
def withRows : Json :=
  ask four [("paras", texts ["p02", "p03"]), ("level", "syntax"), ("syntax", layer)]

#guard field withRows "reader" =
  some ("{\"id\":\"b1\",\"independence\":\"fresh\",\"role\":\"blind\"," ++
        "\"saw\":[\"text\",\"words\",\"syntax\"]}")
-- The rows are the columns that the checks read. A comment of the reader of the annotation,
-- and a column that the checks do not read, are not in the packet.
#guard ((lines withRows).dropWhile (· != "Syntax:")).take 9 =
  ["Syntax:",
   "1\tIt\tIt\tPRON\t_\t_\t2\tnsubj\t_\t_",
   "2\tfollows\tfollows\tVERB\t_\t_\t0\troot\t_\t_",
   "3\t.\t.\tPUNCT\t_\t_\t2\tpunct\t_\t_",
   "",
   "1\tSo\tSo\tADV\t_\t_\t2\tadvmod\t_\t_",
   "2\twhat\twhat\tPRON\t_\t_\t0\troot\t_\t_",
   "3\t?\t?\tPUNCT\t_\t_\t2\tpunct\t_\t_",
   ""]
#guard ["the author means", "Note=mine", "XP"].all fun hidden =>
  ((text withRows).splitOn hidden).length == 1
-- A paragraph with no annotation in force says so.
#guard (lines withRows).getLast? = some "Syntax: no annotation."
-- The obligations are those of the version with its annotations, at each level: the head of
-- a clause raises a unit.
#guard ["Obligations: 6 (UNIT 3, REF 1, CONN 1, QUEST 1).",
    "O:p02:UNIT:1 [1, 2) What does the clause with the head \"follows\" say, with what " ++
    "force, and who says it?"].all
  (lines (ask four [("paras", texts ["p02"]), ("syntax", layer)])).contains
-- At the level `words`, the packet has no rows.
#guard !(lines (ask four [("syntax", layer)])).any (·.startsWith "Syntax")
-- The name of a reader of an annotation is the name of a reader of the version.
#guard field (ask four [("syntax", Json.mkObj [("b1", Json.mkObj [("p02", annotation)])])])
    "reader" =
  some "{\"id\":\"b2\",\"independence\":\"fresh\",\"role\":\"blind\",\"saw\":[\"text\",\"words\"]}"

/-! ## One more packet for a reader of the version -/

/-- The records of the readers of a version: the drafting session, and a blind reader. -/
def readers : Json :=
  Json.mkObj [("a1", record "a1" "author" "shared" ["text", "intent"]),
    ("b1", record "b1" "blind" "fresh" ["text", "words"])]

-- A new reader gets a name that no reader of the version has.
#guard (field (ask four [("readers", readers)]) "reader").map (·.splitOn "\"b2\"" |>.length) =
  some 2
/-- One more packet for the reader `b1`, at the level `syntax`. -/
def again : Json :=
  ask four [("readers", readers), ("reader", "b1"), ("level", "syntax"), ("paras", texts ["p04"])]

-- The reader keeps its record, and it also saw what the packet shows. The workspace does not
-- change: the response has no record of a reading.
#guard field again "reader" =
  some ("{\"id\":\"b1\",\"independence\":\"fresh\",\"role\":\"blind\"," ++
        "\"saw\":[\"text\",\"words\",\"syntax\"]}")
#guard field again "reading" = none
-- The packet starts at the first paragraph that the reader reads: the reader has the text
-- before it from its earlier packets.
#guard field again "before" = some "[]"
#guard (lines again).take 3 =
  ["Blind packet for the reader b1, at the level syntax.",
   "Paragraphs to read: p04.",
   "The record of the reader, for the argument reader of reading_put: " ++
     "{\"id\":\"b1\",\"independence\":\"fresh\",\"role\":\"blind\"," ++
     "\"saw\":[\"text\",\"words\",\"syntax\"]}"]
#guard !(lines again).any (·.startsWith "## p03")
-- A paragraph between two paragraphs of the request is context.
#guard field (ask four [("readers", readers), ("reader", "b1"), ("paras", texts ["p02", "p04"])])
    "before" = some "[\"p03\"]"
#guard field (ask four [("readers", readers), ("reader", "a1")]) "reader" =
  some ("{\"id\":\"a1\",\"independence\":\"shared\",\"role\":\"author\"," ++
        "\"saw\":[\"text\",\"words\",\"intent\"]}")

/-! ## Rejected requests -/

#guard rejection (ask four [("readers", readers), ("reader", "b7")]) =
  some ("unknown-reader",
        "There is no reader \"b7\" with a reading of this version. The readers with a reading " ++
        "are: a1, b1. A request with no field \"reader\" gets the packet of a new reader.")
#guard rejection (ask four [("reader", "b1")]) =
  some ("unknown-reader",
        "There is no reader \"b1\" with a reading of this version. No reader has a reading. " ++
        "A request with no field \"reader\" gets the packet of a new reader.")
#guard rejection (ask four [("level", "rows")]) =
  some ("bad-request", "The field \"level\" must be \"words\" or \"syntax\".")
#guard (rejection (Json.null |> fun _ =>
    let parts := layout four.toList
    let request := Json.mkObj [("schema", "baroco/0.1"), ("source", four), ("lexicon", lexicon),
      ("blocks", Wire.encodeBlocks four.toList parts (Wire.lastId parts))]
    (Json.parse (Wire.respond (Command.blindPacket protocol) request.compress).stdout).toOption.getD
      .null)) =
  some ("bad-request", "The request has no field \"level\".")
#guard rejection (ask four [("paras", texts ["p09"])]) =
  some ("unknown-paragraph",
        "There is no paragraph \"p09\". The paragraphs are: p01, p02, p03, p04.")
#guard rejection (ask four [("paras", texts [])]) =
  some ("bad-request", "The field \"paras\" must name one paragraph at least.")
#guard (rejection (ask four [("readers", Json.mkObj [("b2", record "b1" "blind" "fresh" [])])])).map
    (·.1) = some "other-reader"
#guard rejection (ask four [("reader", "B 1")]) =
  some ("bad-request",
        "The field \"reader\" must be the name of a reader: lower-case letters, digits and " ++
        "hyphens, with a letter first, such as \"b1\", and not the word \"intent\".")

end BarocoTest.Command.BlindPacket
