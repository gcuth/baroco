import Baroco.Command.DocOpen
import Baroco.Command.DocRevise
import Baroco.Wire.Cli

/-!
# Tests for the subcommand `doc_revise`

The golden tests in `fixtures/golden/doc_revise` compare whole responses. These
tests look at single fields.
-/

namespace BarocoTest.Command.DocRevise

open Lean (Json)
open Baroco
open Baroco.Source

/-- A lexicon whose class `stock` has the word `delve`. -/
def lexicon : Json :=
  Json.mkObj [("base", Json.mkObj [("schema", "baroco/0.1"),
    ("cls", Json.mkObj [("stock", Json.arr #["delve"])])])]

/-- The fields of a request that hold the first version of the text `old`. -/
def firstVersion (old : String) : List (String × Json) :=
  let parts := layout old.toList
  [("schema", "baroco/0.1"), ("doc", "essay-0a1b@v001"), ("source", old), ("lexicon", lexicon),
   ("blocks", Wire.encodeBlocks old.toList parts (Wire.lastId parts))]

/-- The response of `doc_revise` to the request with the fields `fields`. -/
def respond (fields : List (String × Json)) : Json :=
  (Json.parse (Wire.respond Command.docRevise (Json.mkObj fields).compress).stdout).toOption.getD
    .null

/-- The response to a request that revises the first version of the text `old` with the text
`new`. `log` is the findings log of the first version. -/
def response (old new : String) (log : List Json := []) : Json :=
  respond (firstVersion old ++ [("text", (new : Json)), ("log", Json.arr log.toArray)])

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
def first : String := "We delve into the question of the first part here."
@[inherit_doc first] def second : String := "The second part of the text has no fault at all."
@[inherit_doc first] def third : String := "A third block of words comes last in this version."

/-! ## The new version -/

-- The handle is the next version of the document.
#guard field (response s!"{first}\n\n{second}" s!"{first}\n\n{second}") "doc" =
  some "\"essay-0a1b@v002\""
-- Each block of text has its id and what it is to the version before it.
#guard field (response s!"{first}\n\n{second}"
    s!"{third}\n\nWe dig into the question of the first part here.") "paras" =
  some ("[{\"id\":\"p03\",\"kind\":\"para\",\"status\":\"new\",\"words\":10}," ++
        "{\"id\":\"p01\",\"kind\":\"para\",\"status\":\"changed\",\"words\":10}]")
#guard field (response s!"{first}\n\n{second}"
    s!"{third}\n\nWe dig into the question of the first part here.") "removed" = some "[\"p02\"]"
#guard field (response s!"{first}\n\n{second}" s!"{second}\n\n{first}") "removed" = some "[]"

-- The text names the two versions, counts the changes and lists the blocks.
#guard (lines (response s!"{first}\n\n{second}"
    s!"{third}\n\n# We dig into the question of the first part here.\n\n```\ncode\n```")).take 6 =
  ["Revised essay-0a1b@v001 to essay-0a1b@v002: 2 paragraphs, 20 words.",
   "Paragraphs: 0 unchanged, 1 changed, 1 new, 1 removed.",
   "p03 (new): 10 words",
   "p01 (heading, changed): 10 words",
   "Removed: p02.",
   "Not read as text: 1 code block."]
#guard (lines (response s!"{first}\n\n{second}" s!"{second}\n\n{first}")).take 4 =
  ["Revised essay-0a1b@v001 to essay-0a1b@v002: 2 paragraphs, 21 words.",
   "Paragraphs: 2 unchanged, 0 changed, 0 new, 0 removed.",
   "p02: 11 words",
   "p01: 10 words"]

-- The record of the blocks has the ids of the alignment and the new last id. The response
-- has the record of the words of each block of the new version.
#guard ((response s!"{first}\n\n{second}" s!"{third}\n\n{second}").getObjVal? "records" >>=
    (·.getObjVal? "blocks")).toOption.map (fun record =>
      ((record.getObjValAs? String "last_id").toOption,
       (record.getObjVal? "blocks" >>= (·.getArr?)).toOption.map fun blocks =>
         blocks.toList.map fun block => (block.getObjValAs? String "id").toOption)) =
  some (some "p03", some [some "p03", some "p02"])
#guard (((response s!"{first}\n\n{second}" s!"{third}\n\n{second}").getObjVal? "records").toOption.bind
    fun records => records.getObj?.toOption.map fun fields => fields.toList.map (·.1)) =
  some ["blocks", "p02.words", "p03.words"]

/-! ## The findings log of the new version -/

/-- The key of the finding of the first version of a text with one finding. -/
def keyOf (old : String) : String :=
  let opened := (Json.parse (Wire.respond Command.docOpen
    (Json.mkObj [("schema", "baroco/0.1"), ("text", old), ("lexicon", lexicon)]).compress).stdout)
  ((opened.toOption.bind fun response =>
    (response.getObjVal? "append" >>= (·.getArrVal? 0) >>= (·.getObjValAs? String "key")).toOption)).getD ""

/-- The log of the first version of the text `old`, which has one finding, with the decision
`status` about the finding. -/
def decided (old status : String) : List Json :=
  [Json.mkObj [("id", "F-0001"), ("key", keyOf old)],
   Json.mkObj [("finding", "F-0001"), ("status", status), ("blame", "text"), ("reason", "A reason.")]]

/-- The id and the status of each finding of a response. -/
def statuses (response : Json) : List (Option String × Option String) :=
  ((response.getObjVal? "findings" >>= (·.getArr?)).toOption.getD #[]).toList.map fun finding =>
    ((finding.getObjValAs? String "id").toOption, (finding.getObjValAs? String "status").toOption)

-- A finding of a block that does not change keeps its id and its decision.
#guard statuses (response s!"{first}\n\n{second}" s!"{third}\n\n{first}"
    (decided s!"{first}\n\n{second}" "waived")) = [(some "F-0001", some "waived")]
#guard field (response s!"{first}\n\n{second}" s!"{third}\n\n{first}"
    (decided s!"{first}\n\n{second}" "waived")) "append" = some "[]"
-- The decision `fixed` does not stay: the text of the new version still has the fault. The
-- finding is open again, and the log gets the record of this.
#guard statuses (response s!"{first}\n\n{second}" s!"{third}\n\n{first}"
    (decided s!"{first}\n\n{second}" "fixed")) = [(some "F-0001", some "open")]
#guard field (response s!"{first}\n\n{second}" s!"{third}\n\n{first}"
    (decided s!"{first}\n\n{second}" "fixed")) "append" =
  some ("[{\"blame\":\"open\",\"finding\":\"F-0001\",\"reason\":\"The next version of the " ++
        "text still has the finding.\",\"status\":\"open\"}]")
#guard (lines (response s!"{first}\n\n{second}" s!"{third}\n\n{first}"
    (decided s!"{first}\n\n{second}" "fixed"))).filter (·.startsWith "Open again") =
  ["Open again, because the text still has the fault: F-0001."]
-- A finding of a block that changes is the same finding if its span and its words stay. If
-- the span moves, the finding is new, and the old finding is no more.
#guard statuses (response s!"{first}\n\n{second}"
    s!"We delve into the question of the first part now.\n\n{second}"
    (decided s!"{first}\n\n{second}" "waived")) = [(some "F-0001", some "waived")]
#guard statuses (response s!"{first}\n\n{second}"
    s!"Now we delve into the question of the first part.\n\n{second}"
    (decided s!"{first}\n\n{second}" "waived")) = [(some "F-0002", some "open")]
-- With no log, each finding is new.
#guard statuses (respond (firstVersion first ++ [("text", (first : Json))])) =
  [(some "F-0001", some "open")]

/-! ## The syntax annotations of the new version -/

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

/-- The annotations of the first version: the two paragraphs by the reader `s1`, and the
second paragraph by the reader `parser`. -/
def stored : Json :=
  Json.mkObj [("s1", Json.mkObj [("p01", follows), ("p02", what)]),
    ("parser", Json.mkObj [("p02", what)])]

/-- The response to a request that revises the text `It follows.` and `So what?` with the
text `new`. The first version has the annotations `annotations`. -/
def carried (new : String) (annotations : Json := stored) : Json :=
  respond (firstVersion "It follows.\n\nSo what?" ++
    [("text", (new : Json)), ("syntax", annotations)])

/-- The reader and the paragraph of each item of a field of a response. -/
def named (response : Json) (name : String) : List (Option String × Option String) :=
  ((response.getObjVal? name >>= (·.getArr?)).toOption.getD #[]).toList.map fun item =>
    ((item.getObjValAs? String "reader").toOption, (item.getObjValAs? String "para").toOption)

/-- The line of the text of a response about the stale annotations. -/
def staleLine (response : Json) : List String :=
  (lines response).filter (·.startsWith "Stale annotations")

-- The new version takes each annotation of a paragraph that it keeps, in the order of the
-- readers and then of its paragraphs. An annotation of the same words is not stale.
#guard named (carried "It follows.\n\nSo what?") "annotations" =
  [(some "parser", some "p02"), (some "s1", some "p01"), (some "s1", some "p02")]
#guard field (carried "It follows.\n\nSo what?") "stale" = some "[]"
#guard staleLine (carried "It follows.\n\nSo what?") = []
#guard named (carried "So what?\n\nIt follows.") "annotations" =
  [(some "parser", some "p02"), (some "s1", some "p02"), (some "s1", some "p01")]
-- The text of an annotation does not change.
#guard (((carried "It follows.\n\nSo what?").getObjVal? "annotations" >>= (·.getArr?)).toOption.getD
    #[]).toList.map (fun item => (item.getObjValAs? String "conllu").toOption) =
  [some what, some follows, some what]

-- The rules of the new version read the annotation in force for each paragraph: that of the
-- first reader in the order of the names. A stale annotation is not in force.
#guard field (carried "It follows.\n\nSo what?") "in_force" =
  some "[{\"para\":\"p01\",\"reader\":\"s1\"},{\"para\":\"p02\",\"reader\":\"parser\"}]"
#guard field (carried "It follows now.\n\nSo what then?") "in_force" = some "[]"
#guard ((lines (carried "It follows.\n\nSo what?")).filter (·.startsWith "Syntax")) =
  ["Syntax: 0 findings.", "Syntax in force: parser for p02; s1 for p01."]

-- An annotation of a paragraph with other words is stale.
#guard named (carried "It follows now.\n\nSo what?") "annotations" =
  [(some "parser", some "p02"), (some "s1", some "p01"), (some "s1", some "p02")]
#guard named (carried "It follows now.\n\nSo what?") "stale" = [(some "s1", some "p01")]
#guard staleLine (carried "It follows now.\n\nSo what?") =
  ["Stale annotations: s1 for p01. Send a new annotation of each of these paragraphs with " ++
   "syntax_put."]
#guard staleLine (carried "It follows now.\n\nSo what then?") =
  ["Stale annotations: parser for p02; s1 for p01, p02. Send a new annotation of each of " ++
   "these paragraphs with syntax_put."]
-- The line is after the lines of the blocks and before the lines of the findings.
#guard ((lines (carried "It follows now.\n\nSo what?")).drop 4).take 1 =
  staleLine (carried "It follows now.\n\nSo what?")

-- A change of the markup keeps the words, so the annotation is not stale.
#guard field (carried "It *follows*.\n\nSo what?") "paras" =
  some ("[{\"id\":\"p01\",\"kind\":\"para\",\"status\":\"changed\",\"words\":2}," ++
        "{\"id\":\"p02\",\"kind\":\"para\",\"status\":\"unchanged\",\"words\":2}]")
#guard field (carried "It *follows*.\n\nSo what?") "stale" = some "[]"

-- The annotation of a removed paragraph does not go to the new version.
#guard field (carried "It follows.") "removed" = some "[\"p02\"]"
#guard named (carried "It follows.") "annotations" = [(some "s1", some "p01")]
#guard field (carried "It follows.") "stale" = some "[]"

-- A block with no word is no partner of a block of the version before: it is new, and it has
-- no annotation.
#guard field (carried "It follows.\n\n`So what?`") "paras" =
  some ("[{\"id\":\"p01\",\"kind\":\"para\",\"status\":\"unchanged\",\"words\":2}," ++
        "{\"id\":\"p03\",\"kind\":\"para\",\"status\":\"new\",\"words\":0}]")
#guard named (carried "It follows.\n\n`So what?`") "annotations" = [(some "s1", some "p01")]

-- A version with no annotation.
#guard field (response s!"{first}\n\n{second}" s!"{first}\n\n{second}") "annotations" = some "[]"
#guard field (response s!"{first}\n\n{second}" s!"{first}\n\n{second}") "stale" = some "[]"
#guard field (carried "It follows.\n\nSo what?" (Json.mkObj [])) "annotations" = some "[]"

-- An annotation must be for a paragraph of the version before.
#guard code (carried "It follows." (Json.mkObj [("s1", Json.mkObj [("p05", follows)])])) =
  some "unknown-paragraph"
#guard code (carried "It follows." (Json.mkObj [("S1", Json.mkObj [("p01", follows)])])) =
  some "bad-request"

/-! ## Rejections -/

#guard code (response first "") = some "empty-document"
#guard code (response first " \n ") = some "empty-document"
-- The handle must be a handle, and the record of the blocks must describe the source.
#guard code (respond (firstVersion first ++ [("text", (first : Json)), ("doc", "essay")])) =
  some "bad-request"
#guard code (respond ((firstVersion first).filter (·.1 != "doc") ++ [("text", (first : Json))])) =
  some "bad-request"
#guard code (respond ((firstVersion first).filter (·.1 != "source") ++
    [("text", (first : Json)), ("source", (second : Json))])) = some "bad-blocks"
#guard code (respond (firstVersion first ++ [("text", (first : Json)), ("title", "A")])) =
  some "bad-request"
#guard code (respond (firstVersion first)) = some "bad-request"

/-! ## The readings of the new version -/

/-- A unit of a paragraph that the author asserts, as JSON. -/
def unit (id para : String) : Json :=
  Json.mkObj [("id", id), ("para", para), ("span", Json.arr #[0, 2]), ("force", "assert"),
    ("holder", "author"), ("ctx", "root")]

/-- The record of a reading of the two paragraphs `It follows.` and `So what?` by a reader: a
unit of each paragraph, and an answer in the second paragraph that names the unit of the
first one. The stamps are those of the two texts. -/
def reading (reader : String) : Json :=
  Json.mkObj
    [("schema", "baroco/0.1"),
     ("paras", Json.mkObj [("p01", Wire.sha256 "It follows."), ("p02", Wire.sha256 "So what?")]),
     ("reader", Json.mkObj [("id", reader), ("role", "blind"), ("independence", "fresh"),
        ("saw", Json.arr #["text"])]),
     ("chains", Json.arr #[]),
     ("units", Json.arr #[unit "u1" "p01", unit "u2" "p02"]),
     ("answers", Json.mkObj [("O:p02:QUEST:0", Json.mkObj [("type", "open"), ("answer", "u1")])]),
     ("gist", Json.mkObj [("thesis", "u2"), ("supports", Json.arr #["u1"]),
        ("unargued", Json.arr #[])])]

/-- The response to a request that revises the two paragraphs with the text `new`. The first
version has the readings of the readers `readers`. -/
def reread (new : String) (readers : List String := ["b1"]) : Json :=
  respond (firstVersion "It follows.\n\nSo what?" ++
    [("text", (new : Json)),
     ("readings", Json.mkObj (readers.map fun reader => (reader, reading reader)))])

/-- The records of the readings of a response: the reader, the ids of the units, the ids of
the answers, and the paragraphs with a stamp. -/
def kept (response : Json) : List (Option String × List String × List String × List String) :=
  ((response.getObjVal? "readings" >>= (·.getArr?)).toOption.getD #[]).toList.map fun record =>
    let ids (name : String) : List String :=
      match (record.getObjVal? name).toOption with
      | some (.arr items) => items.toList.filterMap fun item =>
          (item.getObjValAs? String "id").toOption
      | some (.obj fields) => fields.keys
      | _ => []
    ((record.getObjVal? "reader" >>= (·.getObjValAs? String "id")).toOption, ids "units",
     ids "answers", ids "paras")

-- The new version takes the reading of each reader. With the same paragraphs, each item
-- stays, also when the paragraphs change their order.
#guard kept (reread "It follows.\n\nSo what?") =
  [(some "b1", ["u1", "u2"], ["O:p02:QUEST:0"], ["p01", "p02"])]
#guard field (reread "It follows.\n\nSo what?") "stale_readings" = some "[]"
#guard kept (reread "So what?\n\nIt follows.") =
  [(some "b1", ["u1", "u2"], ["O:p02:QUEST:0"], ["p01", "p02"])]
#guard field (reread "It follows.\n\nSo what?") "readings" =
  some (Json.arr #[reading "b1"]).compress
-- The items of a paragraph with another text are stale: the new version does not have
-- them, or an item that names one of them. The response names the reader and the paragraph.
#guard kept (reread "It follows now.\n\nSo what?") = [(some "b1", ["u2"], [], ["p02"])]
#guard field (reread "It follows now.\n\nSo what?") "stale_readings" =
  some "[{\"para\":\"p01\",\"reader\":\"b1\"}]"
#guard (lines (reread "It follows now.\n\nSo what?")).filter (·.startsWith "Stale readings") =
  ["Stale readings: b1 for p01. The items for these paragraphs are removed: send them again " ++
   "with reading_put."]
-- A paragraph that the new version does not have is stale too.
#guard kept (reread "It follows.") = [(some "b1", ["u1"], [], ["p01"])]
#guard field (reread "It follows.") "stale_readings" =
  some "[{\"para\":\"p02\",\"reader\":\"b1\"}]"
-- Each reader has a record, in the order of the names.
#guard (kept (reread "It follows.\n\nSo what now?" ["b2", "a1"])).map (·.1) = [some "a1", some "b2"]
#guard field (reread "It follows.\n\nSo what now?" ["b2", "a1"]) "stale_readings" =
  some ("[{\"para\":\"p02\",\"reader\":\"a1\"}," ++ "{\"para\":\"p02\",\"reader\":\"b2\"}]")
#guard (lines (reread "It follows.\n\nSo what now?" ["b2", "a1"])).filter
    (·.startsWith "Stale readings") =
  ["Stale readings: a1 for p02; b2 for p02. The items for these paragraphs are removed: send " ++
   "them again with reading_put."]
-- A version with no reading has none in its next version.
#guard field (response "It follows." "It follows.") "readings" = some "[]"

-- The name of a reading is the name of its reader.
#guard code (respond (firstVersion "It follows.\n\nSo what?" ++
    [("text", ("It follows." : Json)), ("readings", Json.mkObj [("b2", reading "b1")])])) =
  some "other-reader"
#guard code (respond (firstVersion "It follows.\n\nSo what?" ++
    [("text", ("It follows." : Json)), ("readings", Json.mkObj [("B 1", reading "b1")])])) =
  some "bad-request"

/-- The record of the reading by a reader who takes the question of the second paragraph as
rhetorical. -/
def rhetorical (reader : String) : Json :=
  (reading reader).setObjVal! "answers" <| Json.mkObj
    [("O:p02:QUEST:0", Json.mkObj [("type", "rhetorical"), ("asserts", "u2")])]

/-- The paragraph and the readers of each finding of the rule `STY-S03` in the response to a
request that revises the two paragraphs with the text `new`. The first version has the
reading `rhetorical` of the reader `b1`. -/
def questions (new : String) : List (Option String × Option String) :=
  let response := respond (firstVersion "It follows.\n\nSo what?" ++
    [("text", (new : Json)), ("readings", Json.mkObj [("b1", rhetorical "b1")])])
  (((response.getObjVal? "findings" >>= (·.getArr?)).toOption.getD #[]).toList.filter fun item =>
    (item.getObjValAs? String "check").toOption == some "STY-S03").map fun item =>
      ((item.getObjValAs? String "para").toOption,
       (item.getObjVal? "readers").toOption.map (·.compress))

-- The style rules of the new version read the reading of each reader for the new version.
-- The question of a paragraph with the same text is still a rhetorical question for the
-- reader. The answer for a paragraph with another text is stale, so it gives no finding.
#guard questions "It follows.\n\nSo what?" = [(some "p02", some "[\"b1\"]")]
#guard questions "It follows now.\n\nSo what?" = [(some "p02", some "[\"b1\"]")]
#guard questions "It follows.\n\nSo what now?" = []

/-! ## The intent sheet of the new version -/

/-- The record of an intent sheet for the document `It follows.` and `So what?`: a thesis in
the first paragraph, a claim in the second one, and an opponent in the second one. -/
def sheet : Json :=
  (Json.parse <|
    "{\"schema\": \"baroco/0.1\", " ++
    "\"paras\": {\"p01\": \"" ++ Wire.sha256Chars "It follows.".toList ++ "\", " ++
    "\"p02\": \"" ++ Wire.sha256Chars "So what?".toList ++ "\"}, " ++
    "\"thesis\": {\"gloss\": \"A thesis.\", \"at\": {\"para\": \"p01\", \"span\": [0, 2]}}, " ++
    "\"claims\": [{\"gloss\": \"A claim.\", \"at\": {\"para\": \"p02\", \"span\": [0, 2]}}], " ++
    "\"referents\": {}, \"opponents\": [{\"id\": \"humean\", \"paras\": [\"p02\"]}], " ++
    "\"terms\": {}}").toOption.getD .null

/-- The response for a new text of that document, where the old version has the sheet. -/
def resheet (new : String) : Json :=
  respond (firstVersion "It follows.\n\nSo what?" ++ [("text", (new : Json)), ("intent", sheet)])

/-- A part of the record of the sheet of a response, as compact JSON. -/
def part (response : Json) (name : String) : Option String :=
  ((response.getObjVal? "intent" >>= (·.getObjVal? name)).toOption).map (·.compress)

-- The new version takes the sheet. With the same text, the record is the same record.
#guard field (resheet "It follows.\n\nSo what?") "intent" = some sheet.compress
#guard field (resheet "It follows.\n\nSo what?") "stale_intent" = some "[]"
#guard (lines (resheet "It follows.\n\nSo what?")).filter (·.startsWith "Stale paragraphs") = []
-- A thesis keeps its gloss and loses its place in a paragraph with another text. The record
-- has no stamp for this paragraph.
#guard part (resheet "It follows now.\n\nSo what?") "thesis" = some "{\"gloss\":\"A thesis.\"}"
#guard part (resheet "It follows now.\n\nSo what?") "claims" =
  some "[{\"at\":{\"para\":\"p02\",\"span\":[0,2]},\"gloss\":\"A claim.\"}]"
#guard ((part (resheet "It follows now.\n\nSo what?") "paras").map (·.splitOn "p01" |>.length)) =
  some 1
#guard field (resheet "It follows now.\n\nSo what?") "stale_intent" = some "[\"p01\"]"
#guard (lines (resheet "It follows now.\n\nSo what?")).filter (·.startsWith "Stale paragraphs") =
  ["Stale paragraphs of the intent sheet: p01. The sheet has no place in this paragraph now: " ++
   "send the sheet again with intent_put."]
-- An opponent loses a paragraph that the new version does not have.
#guard part (resheet "It follows.") "opponents" = some "[]"
#guard part (resheet "It follows.") "claims" = some "[{\"gloss\":\"A claim.\"}]"
#guard field (resheet "It follows.") "stale_intent" = some "[\"p02\"]"
-- An opponent keeps a paragraph with another text: the sheet names no word of it.
#guard part (resheet "It follows.\n\nSo what now?") "opponents" =
  some "[{\"id\":\"humean\",\"paras\":[\"p02\"]}]"
-- A version with no sheet has none in its next version.
#guard field (response "It follows." "It follows.") "intent" = none
#guard field (response "It follows." "It follows.") "stale_intent" = some "[]"
#guard code (respond (firstVersion "It follows." ++
    [("text", ("It follows." : Json)), ("intent", Json.mkObj [])])) = some "bad-request"

end BarocoTest.Command.DocRevise
