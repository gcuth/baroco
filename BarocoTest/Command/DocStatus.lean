import Baroco.Command.DocOpen
import Baroco.Command.DocStatus
import Baroco.Wire.Cli

/-!
# Tests for the subcommand `doc_status`

The golden tests in `fixtures/golden/doc_status` compare whole responses. These
tests look at single fields.
-/

namespace BarocoTest.Command.DocStatus

open Lean (Json)
open Baroco
open Baroco.Source

/-- A lexicon whose class `stock` has the word `delve`. -/
def lexicon : Json :=
  Json.mkObj [("base", Json.mkObj [("schema", "baroco/0.1"),
    ("cls", Json.mkObj [("stock", Json.arr #["delve"])])])]

/-- The records of the words of the blocks of a text, by the name of each record. -/
def wordRecords (text : String) : List (String × Json) :=
  (segment text.toList).map fun block => (s!"{block.id}.words", Wire.encodeWords block)

/-- The fields of a request for the first version of the text `text`, with the layer records
`records`. -/
def version (text : String) (records : List (String × Json)) : List (String × Json) :=
  let parts := layout text.toList
  [("schema", "baroco/0.1"), ("doc", "essay-0a1b@v001"), ("source", text), ("lexicon", lexicon),
   ("blocks", Wire.encodeBlocks text.toList parts (Wire.lastId parts)),
   ("records", Json.mkObj records)]

/-- The response of `doc_status` to the request with the fields `fields`. -/
def respond (fields : List (String × Json)) : Json :=
  (Json.parse (Wire.respond Command.docStatus (Json.mkObj fields).compress).stdout).toOption.getD
    .null

/-- The response for the first version of a text with the layer records of the executable. -/
def status (text : String) : Json := respond (version text (wordRecords text))

/-- A field of a response, as compact JSON. -/
def field (response : Json) (name : String) : Option String :=
  (response.getObjVal? name).toOption.map (·.compress)

/-- The lines of the text of a response. -/
def lines (response : Json) : List String :=
  ((response.getObjValAs? String "text").toOption.getD "").splitOn "\n"

/-- The code of a rejection. -/
def code (response : Json) : Option String :=
  (response.getObjVal? "error" >>= (·.getObjValAs? String "code")).toOption

/-- Two paragraphs with nine words or more each. The first has a word of the lexicon. -/
def text : String :=
  "We delve into the question of the first part here.\n\n# A title\n\n" ++
  "The second part of the text has no fault at all."

/-! ## The layers of each paragraph -/

#guard field (status text) "doc" = some "\"essay-0a1b@v001\""
#guard field (status text) "paras" =
  some ("[{\"id\":\"p01\",\"kind\":\"para\",\"layers\":{\"words\":\"current\"},\"words\":10}," ++
        "{\"id\":\"p02\",\"kind\":\"heading\",\"layers\":{\"words\":\"current\"},\"words\":2}," ++
        "{\"id\":\"p03\",\"kind\":\"para\",\"layers\":{\"words\":\"current\"},\"words\":11}]")

/-- The state of the layer of the words of each paragraph of a response. -/
def layerStates (response : Json) : List (Option String) :=
  ((response.getObjVal? "paras" >>= (·.getArr?)).toOption.getD #[]).toList.map fun para =>
    (para.getObjVal? "layers" >>= (·.getObjValAs? String "words")).toOption

/-- The records of the text of the tests, where the record of the second paragraph is the
record of another text and the record of the third paragraph is not there. -/
def damaged : List (String × Json) :=
  ((wordRecords text).take 1) ++
  ((wordRecords "x\n\n# Another title").drop 1)

-- A record with the stamp of another text is stale, and a record that is not there is
-- absent.
#guard layerStates (respond (version text damaged)) = [some "current", some "stale", some "absent"]
-- A request with no records has no layer.
#guard layerStates (respond ((version text []).filter (·.1 != "records"))) =
  [some "absent", some "absent", some "absent"]

/-! ## The findings of each tier, and the next call -/

#guard field (status text) "tiers" = some "[{\"findings\":1,\"open\":1,\"tier\":\"T0\"}]"
#guard field (status text) "next" = some "\"report\""
#guard lines (status text) =
  ["Status of essay-0a1b@v001: 3 paragraphs, 23 words.",
   "Layer words: current for each paragraph.",
   "Tier T0: 1 finding, 1 open.",
   "Next: call report to read each finding. Then record each decision with finding_set, " ++
   "or revise the draft and call doc_revise."]

/-- A log where the finding of the text of the tests has the decision `status`. -/
def decided (status : String) : Json :=
  let key := ((Json.parse (Wire.respond Command.docOpen (Json.mkObj
    [("schema", "baroco/0.1"), ("text", text), ("lexicon", lexicon)]).compress).stdout).toOption.bind
    fun response => (response.getObjVal? "append" >>= (·.getArrVal? 0) >>=
      (·.getObjValAs? String "key")).toOption).getD ""
  Json.arr #[Json.mkObj [("id", "F-0001"), ("key", key)],
    Json.mkObj [("finding", "F-0001"), ("status", status), ("blame", "text"), ("reason", "r")]]

-- A finding with a decision is not open. With no open finding, no call is next.
#guard field (respond (version text (wordRecords text) ++ [("log", decided "waived")])) "tiers" =
  some "[{\"findings\":1,\"open\":0,\"tier\":\"T0\"}]"
#guard field (respond (version text (wordRecords text) ++ [("log", decided "waived")])) "next" = none
#guard (lines (respond (version text (wordRecords text) ++ [("log", decided "waived")]))).drop 2 =
  ["Tier T0: 1 finding, 0 open.",
   "Next: no call. No finding is open, and this build has no check of a later tier."]
#guard (lines (status "The second part of the text has no fault at all.")).drop 2 =
  ["Tier T0: 0 findings.",
   "Next: no call. No finding is open, and this build has no check of a later tier."]

-- A layer that is not current comes first: the next call makes a version with its records.
#guard field (respond (version text damaged)) "next" = some "\"doc_revise\""
#guard (lines (respond (version text damaged))).filter (!·.startsWith "Tier") =
  ["Status of essay-0a1b@v001: 3 paragraphs, 23 words.",
   "Layer words: stale for p02; absent for p03.",
   "Next: call doc_revise with the text of the draft. The next version has a current record " ++
   "for each paragraph."]

/-! ## Rejections -/

#guard code (respond ((version text []).filter (·.1 != "doc"))) = some "bad-request"
#guard code (respond (version text [] ++ [("doc", ("essay" : Json))])) = some "bad-request"
#guard code (respond (version text [] ++ [("paras", Json.arr #[])])) = some "bad-request"
-- A record must be the record of the words of a paragraph of the version.
#guard code (respond (version text [("p01.syntax", Json.mkObj [("sha", "00")])])) =
  some "bad-request"
#guard code (respond (version text [("p01.words", Json.mkObj [])])) = some "bad-request"
#guard code (respond (version text [("p09.words", Json.mkObj [("sha", "00")])])) =
  some "unknown-paragraph"
#guard ((respond (version text [("p09.words", Json.mkObj [("sha", "00")])])).getObjVal? "error" >>=
    (·.getObjValAs? String "message")).toOption =
  some ("The record \"p09.words\" is for the paragraph \"p09\", and the version has no such " ++
        "paragraph. The paragraphs are: p01, p02, p03.")

end BarocoTest.Command.DocStatus
