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
  some ("[{\"id\":\"p01\",\"kind\":\"para\",\"layers\":{\"reading\":{},\"syntax\":{},\"words\":\"current\"}," ++
        "\"words\":10}," ++
        "{\"id\":\"p02\",\"kind\":\"heading\",\"layers\":{\"reading\":{},\"syntax\":{},\"words\":\"current\"}," ++
        "\"words\":2}," ++
        "{\"id\":\"p03\",\"kind\":\"para\",\"layers\":{\"reading\":{},\"syntax\":{},\"words\":\"current\"}," ++
        "\"words\":11}]")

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
   "Layer syntax: no annotation.",
   "Layer reading: no reading.",
   "Intent sheet: none.",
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
#guard (lines (respond (version text (wordRecords text) ++ [("log", decided "waived")]))).drop 5 =
  ["Tier T0: 1 finding, 0 open.",
   "Next: no call. No finding is open, and this build has no check of a later tier."]
#guard (lines (status "The second part of the text has no fault at all.")).drop 5 =
  ["Tier T0: 0 findings.",
   "Next: no call. No finding is open, and this build has no check of a later tier."]

-- A layer that is not current comes first: the next call makes a version with its records.
#guard field (respond (version text damaged)) "next" = some "\"doc_revise\""
#guard (lines (respond (version text damaged))).filter (!·.startsWith "Tier") =
  ["Status of essay-0a1b@v001: 3 paragraphs, 23 words.",
   "Layer words: stale for p02; absent for p03.",
   "Layer syntax: no annotation.",
   "Layer reading: no reading.",
   "Intent sheet: none.",
   "Next: call doc_revise with the text of the draft. The next version has a current record " ++
   "for each paragraph."]

/-! ## The syntax annotations of each reader -/

/-- A text of three blocks. The last one is a code span: it has no word. -/
def short : String := "It follows.\n\nSo what?\n\n`x`"

/-- A row of a file with the columns ID, FORM, UPOS, HEAD and DEPREL. -/
def line (id form upos head deprel : String) : String :=
  "\t".intercalate [id, form, form, upos, "_", "_", head, deprel, "_", "_"]

/-- The annotation of `It follows.` -/
def follows : String :=
  "\n".intercalate [line "1" "It" "PRON" "2" "nsubj", line "2" "follows" "NOUN" "0" "root",
    line "3" "." "PUNCT" "2" "punct", ""]

/-- The annotation of `So what?` -/
def what : String :=
  "\n".intercalate [line "1" "So" "ADV" "2" "advmod", line "2" "what" "PRON" "0" "root",
    line "3" "?" "PUNCT" "2" "punct", ""]

/-- The response for the text `short` with the annotations `annotations`: for each reader,
the text for each paragraph. -/
def annotated (annotations : List (String × List (String × String)))
    (records : List (String × Json) := wordRecords short) : Json :=
  respond (version short records ++ [("syntax", Json.mkObj (annotations.map fun (reader, texts) =>
    (reader, Json.mkObj (texts.map fun (para, content) => (para, (content : Json))))))])

/-- The state of the annotations of each paragraph of a response, as compact JSON. -/
def syntaxStates (response : Json) : List (Option String) :=
  ((response.getObjVal? "paras" >>= (·.getArr?)).toOption.getD #[]).toList.map fun para =>
    (para.getObjVal? "layers" >>= (·.getObjVal? "syntax")).toOption.map (·.compress)

/-- The lines of the text of a response about the layer of syntax. -/
def syntaxLines (response : Json) : List String :=
  (lines response).filter (·.startsWith "Layer syntax")

-- A reader with a correct annotation of each paragraph that has a word.
#guard syntaxStates (annotated [("s1", [("p01", follows), ("p02", what)])]) =
  [some "{\"s1\":\"current\"}", some "{\"s1\":\"current\"}", some "{}"]
#guard syntaxLines (annotated [("s1", [("p01", follows), ("p02", what)])]) =
  ["Layer syntax of the reader s1: current for each paragraph."]
-- With no gap in a layer, the open findings are next.
#guard field (annotated [("s1", [("p01", follows), ("p02", what)])]) "next" = some "\"report\""

-- An annotation of other words is stale, and a reader with an annotation has the state
-- `absent` for each other paragraph. The readers are in the order of their names.
#guard syntaxStates (annotated [("s1", [("p01", follows)]), ("parser", [("p02", follows)])]) =
  [some "{\"parser\":\"absent\",\"s1\":\"current\"}", some "{\"parser\":\"stale\",\"s1\":\"absent\"}",
   some "{}"]
#guard syntaxLines (annotated [("s1", [("p01", follows)]), ("parser", [("p02", follows)])]) =
  ["Layer syntax of the reader parser: stale for p02; absent for p01.",
   "Layer syntax of the reader s1: absent for p02."]

-- A gap in the layer of syntax comes before the open findings: the next call is for the
-- first gap, in the order of the readers and then of the paragraphs.
#guard field (annotated [("s1", [("p01", follows)]), ("parser", [("p02", follows)])]) "next" =
  some "\"syntax_put\""
#guard (lines (annotated [("s1", [("p01", follows)]), ("parser", [("p02", follows)])])).getLast? =
  some ("Next: call syntax_put with the annotation of p01 by the reader parser. The reader " ++
        "gave an annotation of other paragraphs, and not of this one.")
#guard (lines (annotated [("s1", [("p01", follows), ("p02", follows)])])).getLast? =
  some ("Next: call syntax_put with a new annotation of p02 by the reader s1. The annotation " ++
        "of the workspace is stale: it is not a correct annotation of the words of the " ++
        "paragraph.")
-- A gap in the layer of the words comes first.
#guard field (annotated [("s1", [("p01", follows)])] []) "next" = some "\"doc_revise\""

/-- The numbers of findings and of open findings of tier T1 of a response, if the response
has this tier. -/
def tierOne (response : Json) : Option (Option Nat × Option Nat) :=
  (((response.getObjVal? "tiers" >>= (·.getArr?)).toOption.getD #[]).toList.find? fun tier =>
    (tier.getObjValAs? String "tier").toOption == some "T1").map fun tier =>
      ((tier.getObjValAs? Nat "findings").toOption, (tier.getObjValAs? Nat "open").toOption)

-- A version with a current annotation has the tier T1: the findings of the validation of
-- the annotations. A verb with no feature gives a warning.
#guard tierOne (annotated [("s1", [("p01", follows), ("p02", what)])]) = some (some 0, some 0)
#guard tierOne (annotated [("s1", [("p01", follows.replace "NOUN" "VERB")])]) =
  some (some 1, some 1)
#guard ((lines (annotated [("s1", [("p01", follows.replace "NOUN" "VERB")])])).filter
    (·.startsWith "Tier T1")) = ["Tier T1: 1 finding, 1 open."]
#guard ((lines (annotated [("s1", [("p01", follows)])])).filter (·.startsWith "Tier T1")) =
  ["Tier T1: 0 findings."]
-- A version with no current annotation has no tier T1.
#guard tierOne (annotated []) = none && tierOne (annotated [("s1", [("p02", follows)])]) = none
#guard tierOne (status text) = none

-- A text that is not CoNLL-U text is a stale annotation too.
#guard syntaxStates (annotated [("s1", [("p01", "1 It it PRON")])]) =
  [some "{\"s1\":\"stale\"}", some "{\"s1\":\"absent\"}", some "{}"]
-- A paragraph with no word has no layer of syntax: an annotation of it is not read.
#guard syntaxStates (annotated [("s1", [("p01", follows), ("p02", what), ("p03", follows)])]) =
  [some "{\"s1\":\"current\"}", some "{\"s1\":\"current\"}", some "{}"]

/-! ## The reading of each reader -/

/-- A unit of the first two words of a paragraph that the author asserts, as JSON. -/
def unit (id para : String) : Json :=
  Json.mkObj [("id", id), ("para", para), ("span", Json.arr #[0, 2]), ("force", "assert"),
    ("holder", "author"), ("ctx", "root")]

/-- The answer of a reading to the question of the second paragraph of the text `short`. -/
def answered : Json :=
  Json.mkObj [("O:p02:QUEST:0", Json.mkObj [("type", "rhetorical"), ("asserts", "u2")])]

/-- The record of a reading of the text `short` by a reader, with the units `units` and the
answers `answers`. The stamps are those of the two paragraphs with a word, and `first` is
the text of the first paragraph when the reading was stored. -/
def reading (reader : String) (units : List Json) (answers : Json := Json.mkObj [])
    (first : String := "It follows.") : String × Json :=
  (reader, Json.mkObj
    [("schema", "baroco/0.1"),
     ("paras", Json.mkObj [("p01", Wire.sha256 first), ("p02", Wire.sha256 "So what?")]),
     ("reader", Json.mkObj [("id", reader), ("role", "blind"), ("independence", "fresh"),
        ("saw", Json.arr #["text"])]),
     ("chains", Json.arr #[]), ("units", Json.arr units.toArray), ("answers", answers)])

/-- The response for the text `short` with the readings `readings`. -/
def read (readings : List (String × Json)) : Json :=
  respond (version short (wordRecords short) ++ [("readings", Json.mkObj readings)])

/-- The state of the readings of each paragraph of a response, as compact JSON. -/
def readingStates (response : Json) : List (Option String) :=
  ((response.getObjVal? "paras" >>= (·.getArr?)).toOption.getD #[]).toList.map fun para =>
    (para.getObjVal? "layers" >>= (·.getObjVal? "reading")).toOption.map (·.compress)

/-- The lines of the text of a response about the layer of the readings and about tier T2,
and the line of the next call. -/
def readingLines (response : Json) : List String :=
  (lines response).filter fun line =>
    line.startsWith "Layer reading" || line.startsWith "Tier T2" || line.startsWith "Next"

-- A reading reads the paragraphs in which it has a unit or an answer. It is current for such
-- a paragraph if it answers each obligation of the paragraph, and absent for each other
-- paragraph with a word. An absent paragraph is no gap: a reader can read a part of a text.
#guard readingStates (read [reading "b1" [unit "u1" "p01"]]) =
  [some "{\"b1\":\"current\"}", some "{\"b1\":\"absent\"}", some "{}"]
#guard readingLines (read [reading "b1" [unit "u1" "p01"]]) =
  ["Layer reading of the reader b1: absent for p02.",
   "Tier T2: 0 findings.",
   "Next: call report to read each finding. Then record each decision with finding_set, " ++
   "or revise the draft and call doc_revise."]
#guard field (read [reading "b1" [unit "u1" "p01"]]) "open_obligations" =
  some "[{\"open\":0,\"reader\":\"b1\"}]"
-- A paragraph with an obligation that has no answer is open for the reading. The open
-- obligation is a finding of tier T2, and the next call is for this paragraph.
#guard readingStates (read [reading "b1" [unit "u2" "p02"]]) =
  [some "{\"b1\":\"absent\"}", some "{\"b1\":\"open\"}", some "{}"]
#guard readingLines (read [reading "b1" [unit "u2" "p02"]]) =
  ["Layer reading of the reader b1: open for p02; absent for p01.",
   "Tier T2: 1 finding, 1 open.",
   "Next: call reading_put with the rest of the reading of p02 by the reader b1: an " ++
   "obligation of the paragraph has no answer."]
#guard field (read [reading "b1" [unit "u2" "p02"]]) "next" = some "\"reading_put\""
#guard field (read [reading "b1" [unit "u2" "p02"]]) "open_obligations" =
  some "[{\"open\":1,\"reader\":\"b1\"}]"
#guard field (read [reading "b1" [unit "u2" "p02"]]) "tiers" =
  some ("[{\"findings\":2,\"open\":2,\"tier\":\"T0\"}," ++
        "{\"findings\":1,\"open\":1,\"tier\":\"T2\"}]")
-- A reading that answers each obligation of each paragraph is current.
#guard readingLines (read [reading "b1" [unit "u1" "p01", unit "u2" "p02"] answered]) =
  ["Layer reading of the reader b1: current for each paragraph.",
   "Tier T2: 0 findings.",
   "Next: call report to read each finding. Then record each decision with finding_set, " ++
   "or revise the draft and call doc_revise."]
-- A paragraph whose text is another text now is stale for the reading: its items take no
-- part in a check, and the reader sends them again.
#guard readingStates (read [reading "b1" [unit "u1" "p01"] (Json.mkObj []) "It followed."]) =
  [some "{\"b1\":\"stale\"}", some "{\"b1\":\"absent\"}", some "{}"]
#guard readingLines (read [reading "b1" [unit "u1" "p01"] (Json.mkObj []) "It followed."]) =
  ["Layer reading of the reader b1: stale for p01; absent for p02.",
   "Tier T2: 0 findings.",
   "Next: call reading_put with the items of p01 by the reader b1 again. The stored items " ++
   "of the paragraph were for another text."]
-- Each reader has a state for each paragraph, in the order of the names.
#guard readingStates (read [reading "b1" [unit "u2" "p02"],
    reading "a1" [unit "u1" "p01", unit "u2" "p02"] answered]) =
  [some "{\"a1\":\"current\",\"b1\":\"absent\"}",
   some "{\"a1\":\"current\",\"b1\":\"open\"}", some "{}"]
#guard (readingLines (read [reading "b1" [unit "u2" "p02"],
    reading "a1" [unit "u1" "p01", unit "u2" "p02"] answered])).take 2 =
  ["Layer reading of the reader a1: current for each paragraph.",
   "Layer reading of the reader b1: open for p02; absent for p01."]
-- A version with no reading has no tier T2.
#guard ((lines (status short)).filter (·.startsWith "Tier T2")) = []
#guard code (read [("b2", (reading "b1" []).2)]) = some "other-reader"

/-! ## The intent sheet -/

/-- The record of an intent sheet with a thesis, and with a place in the first paragraph
whose stamp is `sha`. -/
def sheet (sha : String) : Json :=
  (Json.parse <|
    "{\"schema\": \"baroco/0.1\", \"paras\": {\"p01\": \"" ++ sha ++ "\"}, " ++
    "\"thesis\": {\"gloss\": \"A thesis.\", \"at\": {\"para\": \"p01\", \"span\": [0, 2]}}, " ++
    "\"claims\": [], \"referents\": {}, \"opponents\": [], \"terms\": {}}").toOption.getD .null

/-- The response for the short text with the record of an intent sheet. -/
def withSheet (record : Json) : Json :=
  respond (version short (wordRecords short) ++ [("intent", record)])

-- A version with no sheet says so. The sheet is no layer that a reader must give, so it
-- changes no next call.
#guard field (status short) "intent_sheet" = some "{\"state\":\"absent\"}"
#guard (lines (status short)).contains "Intent sheet: none."
-- A stored sheet has the numbers of its parts.
#guard field (withSheet (sheet (Wire.sha256Chars "It follows.".toList))) "intent_sheet" =
  some ("{\"counts\":{\"claims\":0,\"opponents\":0,\"referents\":0,\"terms\":0," ++
        "\"thesis\":true},\"stale\":[],\"state\":\"current\"}")
#guard (lines (withSheet (sheet (Wire.sha256Chars "It follows.".toList)))).contains
  "Intent sheet: a thesis, 0 claims, 0 referents, 0 opponents, 0 terms."
-- A place in a paragraph with another text is stale for the sheet.
#guard field (withSheet (sheet (String.ofList (List.replicate 64 'a')))) "intent_sheet" =
  some ("{\"counts\":{\"claims\":0,\"opponents\":0,\"referents\":0,\"terms\":0," ++
        "\"thesis\":true},\"stale\":[\"p01\"],\"state\":\"stale\"}")
#guard (lines (withSheet (sheet (String.ofList (List.replicate 64 'a'))))).contains
  "Intent sheet: a thesis, 0 claims, 0 referents, 0 opponents, 0 terms; stale for p01."
#guard field (status short) "next" = field (withSheet (sheet (Wire.sha256Chars "It follows.".toList)))
  "next"
#guard code (withSheet (Json.mkObj [("schema", "baroco/0.1")])) = some "bad-request"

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
-- An annotation must be for a paragraph of the version.
#guard code (annotated [("s1", [("p09", follows)])]) = some "unknown-paragraph"
#guard code (annotated [("Reader 1", [("p01", follows)])]) = some "bad-request"
#guard ((respond (version text [("p09.words", Json.mkObj [("sha", "00")])])).getObjVal? "error" >>=
    (·.getObjValAs? String "message")).toOption =
  some ("The record \"p09.words\" is for the paragraph \"p09\", and the version has no such " ++
        "paragraph. The paragraphs are: p01, p02, p03.")

end BarocoTest.Command.DocStatus
