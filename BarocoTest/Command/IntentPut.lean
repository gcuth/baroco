import Baroco.Command.IntentPut
import Baroco.Wire.Cli

/-!
# Tests for the subcommand `intent_put`

The golden tests in `fixtures/golden/intent_put` compare whole responses.
These tests look at single fields.
-/

namespace BarocoTest.Command.IntentPut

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
    "\"REF\": {\"it\": {}, \"that\": {\"narrow\": [\"PRON\", \"DET\"]}}}}}").toOption.getD .null

/-- A JSON value from its text. -/
def json (text : String) : Json := (Json.parse text).toOption.getD .null

/-- The response to a request with a sheet about the worked example. `sheet` has the parts
of the sheet as JSON text, and `more` has the other fields. -/
def ask (sheet : String) (more : List (String × Json) := []) : Json :=
  let parts := layout worked.toList
  let common : List (String × Json) :=
    [("schema", "baroco/0.1"), ("source", worked), ("lexicon", lexicon),
     ("blocks", Wire.encodeBlocks worked.toList parts (Wire.lastId parts))]
  let given := ((json sheet).getObj?.toOption.map (·.toList)).getD []
  let request := Json.mkObj (common ++ given ++ more)
  (Json.parse (Wire.respond Command.intentPut request.compress).stdout).toOption.getD .null

/-- A field of a response, as compact JSON. -/
def field (response : Json) (name : String) : Option String :=
  (response.getObjVal? name).toOption.map (·.compress)

/-- The record of the sheet for the workspace, in the response to a request with the sheet
of the tests. -/
def storedSheet (response : Json) : Json := (response.getObjVal? "intent").toOption.getD .null

/-- The text of a response. -/
def text (response : Json) : String := (response.getObjValAs? String "text").toOption.getD ""

/-- The code and the message of a rejection. -/
def rejection (response : Json) : Option (String × String) :=
  (response.getObjVal? "error").toOption.bind fun error =>
    match error.getObjValAs? String "code", error.getObjValAs? String "message" with
    | .ok code, .ok message => some (code, message)
    | _, _ => none

/-- A sheet for the worked example. -/
def sheet : String :=
  "{\"thesis\": {\"gloss\": \"Something existed before each other thing.\", " ++
  "\"at\": {\"para\": \"p01\", \"span\": [28, 33]}}, " ++
  "\"claims\": [{\"id\": \"c1\", \"gloss\": \"Each event has a cause.\"}, " ++
  "{\"gloss\": \"One thing caused each event.\", \"supported_by\": [\"c1\"]}], " ++
  "\"referents\": {\"O:p01:REF:21\": {\"para\": \"p01\", \"span\": [16, 17]}}}"

/-! ## An accepted sheet -/

#guard field (ask sheet) "accepted" = some "true"
#guard field (ask sheet) "changed" = some "true"
#guard field (ask sheet) "counts" =
  some "{\"claims\":2,\"opponents\":0,\"referents\":1,\"terms\":0,\"thesis\":true}"
#guard text (ask sheet) =
  "Accepted the intent sheet: a thesis, 2 claims, 1 referent, 0 opponents, 0 terms."
-- The record for the workspace has the sheet and the stamp of the paragraph whose words the
-- sheet names.
#guard ((ask sheet).getObjVal? "intent" >>= (·.getObjVal? "paras")).toOption.map (·.compress) =
  some ("{\"p01\":\"" ++ Wire.sha256Chars worked.toList ++ "\"}")
#guard field (ask sheet) "findings" = none

-- The sheet of a request is the whole sheet. The same sheet again changes nothing.
#guard field (ask sheet [("intent", storedSheet (ask sheet))]) "changed" = some "false"
#guard text (ask sheet [("intent", storedSheet (ask sheet))]) =
  "Accepted the intent sheet, with no change: a thesis, 2 claims, 1 referent, 0 opponents, " ++
  "0 terms."
#guard field (ask "{}" [("intent", storedSheet (ask sheet))]) "changed" = some "true"
#guard field (ask "{}" [("intent", storedSheet (ask sheet))]) "intent" =
  some ("{\"claims\":[],\"opponents\":[],\"paras\":{},\"referents\":{},\"schema\":\"baroco/0.1\"," ++
        "\"terms\":{}}")
-- A sheet with no part is a sheet.
#guard text (ask "{}") =
  "Accepted the intent sheet: no thesis, 0 claims, 0 referents, 0 opponents, 0 terms."

/-! ## A sheet with an error -/

/-- A sheet with a referent for a word that raises no obligation, and with words that the
paragraph does not have. -/
def wrong : String :=
  "{\"thesis\": {\"gloss\": \"A thesis.\", \"at\": {\"para\": \"p01\", \"span\": [30, 40]}}, " ++
  "\"referents\": {\"O:p01:REF:10\": {\"para\": \"p01\", \"span\": [9, 10]}}}"

#guard field (ask wrong) "accepted" = some "false"
#guard field (ask wrong) "findings_total" = some "2"
#guard field (ask wrong) "intent" = none && field (ask wrong) "changed" = none
#guard (text (ask wrong)).splitOn "\n" =
  ["Rejected the intent sheet: 2 errors. Correct the sheet and send it again.",
   "READ-INTENT-RESOLVE error p01 [10, 11) \"that\": The intent sheet has a referent for " ++
     "O:p01:REF:10, and the document has no such obligation.",
   "READ-INTENT-SPAN error: The thesis has the words [30, 40) of p01, and the paragraph has " ++
     "34 words."]
-- A finding of a rejected sheet has no id.
#guard (((ask wrong).getObjVal? "findings" >>= (·.getArr?)).toOption.getD #[]).all fun item =>
  (item.getObjVal? "id").toOption.isNone

/-- A row of a file with the columns ID, FORM, UPOS, HEAD and DEPREL. The lemma is the form. -/
def line (id form upos head deprel : String) : String :=
  "\t".intercalate [id, form, form, upos, "_", "_", head, deprel, "_", "_"]

/-- An annotation of the worked example in which the word `that` is a pronoun. -/
def annotation : String :=
  "\n".intercalate
    [line "1" "Every" "DET" "2" "det", line "2" "event" "NOUN" "3" "nsubj",
     line "3" "has" "VERB" "0" "root", line "4" "a" "DET" "5" "det",
     line "5" "cause" "NOUN" "3" "obj", line "6" "." "PUNCT" "3" "punct", "",
     line "1" "So" "ADV" "3" "advmod", line "2" "there" "PRON" "3" "expl",
     line "3" "is" "VERB" "0" "root", line "4" "something" "PRON" "3" "nsubj",
     line "5" "that" "PRON" "6" "nsubj", line "6" "caused" "VERB" "4" "acl:relcl",
     line "7" "every" "DET" "8" "det", line "8" "event" "NOUN" "6" "obj",
     line "9" "." "PUNCT" "3" "punct", "",
     line "1" "If" "SCONJ" "3" "mark", line "2" "something" "PRON" "3" "nsubj",
     line "3" "caused" "VERB" "8" "advcl", line "4" "every" "DET" "5" "det",
     line "5" "event" "NOUN" "3" "obj", line "6" "," "PUNCT" "3" "punct",
     line "7" "it" "PRON" "8" "nsubj", line "8" "existed" "VERB" "0" "root",
     line "9" "before" "ADP" "10" "case", line "10" "anything" "PRON" "8" "obl",
     line "11" "else" "ADJ" "10" "amod", line "12" "." "PUNCT" "8" "punct", "",
     line "1" "Therefore" "ADV" "3" "advmod", line "2" "something" "PRON" "3" "nsubj",
     line "3" "existed" "VERB" "0" "root", line "4" "before" "ADP" "5" "case",
     line "5" "anything" "PRON" "3" "obl", line "6" "else" "ADJ" "5" "amod",
     line "7" "." "PUNCT" "3" "punct", ""]

-- The obligations are those of the version with its annotations: with a pronoun `that`, the
-- sheet can give its referent.
#guard (field (ask wrong [("syntax", Json.mkObj [("s1", Json.mkObj [("p01", annotation)])])])
    "findings_total") = some "1"

/-! ## Rejected requests -/

#guard rejection (ask "{\"reader\": \"a1\"}") =
  some ("bad-request",
        "The request has the unknown field \"reader\". The fields of this subcommand are: " ++
        "\"lexicon\", \"syntax\", \"intent\", \"thesis\", \"claims\", \"referents\", " ++
        "\"opponents\", \"terms\", \"source\", \"blocks\".")
#guard rejection (ask "{\"claims\": {}}") =
  some ("bad-request", "The field \"claims\" must be a list.")
#guard rejection (ask "{}" [("intent", json "{\"schema\": \"baroco/0.1\"}")]) =
  some ("bad-request", "The record at \"intent\" has no part \"claims\".")

end BarocoTest.Command.IntentPut
