import Baroco.Command.DocOpen
import Baroco.Wire.Cli

/-!
# Tests for the subcommand `doc_open`

The golden tests in `fixtures/golden/doc_open` compare whole responses. These
tests look at single fields.
-/

namespace BarocoTest.Command.DocOpen

open Lean (Json)
open Baroco

/-- A request with a lexicon whose class `stock` has the word `delve`, and with the other
fields `fields`. -/
def request (fields : String) : String :=
  "{\"schema\": \"baroco/0.1\", \"lexicon\": {\"base\": {\"schema\": \"baroco/0.1\", " ++
  "\"cls\": {\"stock\": [\"delve\"]}}}" ++ (if fields.isEmpty then "" else ", " ++ fields) ++ "}"

/-- The response of `doc_open` to a request, as JSON. -/
def response (fields : String) : Json :=
  (Json.parse (Wire.respond Command.docOpen (request fields)).stdout).toOption.getD .null

/-- A string field of a response. -/
def field (fields name : String) : Option String :=
  ((response fields).getObjValAs? String name).toOption

/-- The code of a rejection. -/
def code (fields : String) : Option String :=
  ((response fields).getObjVal? "error" >>= (·.getObjValAs? String "code")).toOption

-- The handle has the name of the title, the start of the SHA-256 of the text, and version 1.
#guard field "\"text\": \"abc\", \"title\": \"My Essay\"" "doc" = some "my-essay-ba78@v001"
#guard field "\"text\": \"abc\"" "doc" = some "doc-ba78@v001"

-- The response has the title only if the request has one.
#guard field "\"text\": \"abc\", \"title\": \"My Essay\"" "title" = some "My Essay"
#guard field "\"text\": \"abc\"" "title" = none
#guard field "\"text\": \"abc\", \"title\": null" "title" = none

-- The summary counts paragraphs and words, in the singular for one, and gives the findings.
#guard field "\"text\": \"One\"" "text" =
  some ("Opened doc-8b12@v001: 1 paragraph, 1 word.\np01: 1 word\n" ++
        "Style: 0 findings from 35 rules.\n" ++
        "Off: STY-F05.\n" ++
        "Not run, because the layer syntax is absent: STY-W09, STY-S07, STY-S09, STY-P02, " ++
        "STY-T07, STY-T08, STY-S10, STY-S11, STY-S12, STY-S13, STY-S14, STY-S15, STY-S16, " ++
        "STY-S17, STY-S18.\n" ++
        "Not run, because the layer reading is absent: STY-S01, STY-S08, STY-C03, STY-C04, " ++
        "STY-C05, STY-C06, STY-P04, STY-P05, STY-P06, STY-Q01.\n" ++
        "Not run, because the layer sources is absent: STY-Q02.\n" ++
        "Run without the layer syntax: STY-W04, STY-W06, STY-S02, STY-S03, STY-S04, STY-S05, " ++
        "STY-P01, STY-P03, STY-T06, STY-C07, STY-E03, STY-Q03.\n" ++
        "Run without the layer reading: STY-S03, STY-T05, STY-E01, STY-E04.")
-- With the field `packs`, only the rules of these packs run.
#guard field "\"text\": \"One\", \"packs\": [\"format\"]" "text" =
  some ("Opened doc-8b12@v001: 1 paragraph, 1 word.\np01: 1 word\n" ++
        "Style: 0 findings from 4 rules.\nOff: STY-F05.")
#guard ((response "\"text\": \"We delve\", \"packs\": [\"format\"]").getObjValAs? Nat
    "findings_total").toOption = some 0
#guard code "\"text\": \"One\", \"packs\": [\"style\"]" = some "bad-request"
#guard ((response "\"text\": \"We delve\"").getObjValAs? Nat "findings_total").toOption = some 1
#guard ((response "\"text\": \"We dig\"").getObjValAs? Nat "findings_total").toOption = some 0
-- A paragraph of one short sentence is a finding of its own.
#guard ((response "\"text\": \"We dig.\"").getObjValAs? Nat "findings_total").toOption = some 1

/-! ## The blocks of a Markdown source -/

/-- A request with a heading, a paragraph, a list item, a code block and a table. -/
def markdown : String :=
  "\"text\": \"# A title\\n\\nWe dig into the ground with a spade and with care.\\n\\n" ++
  "- one point\\n\\n```\\ncode\\n```\\n\\n| a | b |\\n\", \"packs\": [\"format\"]"

-- Each block of text has its kind and its number of words. The marker of a block is no word.
#guard ((response markdown).getObjVal? "paras").toOption.map (·.compress) =
  some ("[{\"id\":\"p01\",\"kind\":\"heading\",\"words\":2}," ++
        "{\"id\":\"p02\",\"kind\":\"para\",\"words\":11}," ++
        "{\"id\":\"p03\",\"kind\":\"item\",\"words\":2}]")
#guard ((response markdown).getObjVal? "other_blocks").toOption.map (·.compress) =
  some "{\"code\":1,\"comment\":0,\"unsupported\":1}"
#guard ((field markdown "text").map fun text => (text.splitOn "\n").take 8) = some
  ["Opened doc-523f@v001: 3 paragraphs, 15 words.",
   "p01 (heading): 2 words", "p02: 11 words", "p03 (item): 2 words",
   "Not read as text: 1 code block, 1 unsupported construct.",
   "Source: 1 finding.",
   "Style: 0 findings from 4 rules.",
   "F-0001 SRC-UNSUPPORTED warn: The source has a table at the bytes 90 to 99: \"| a | b |\". " ++
     "The checks do not read it."]
-- The record of the blocks has each block of the source.
#guard (((response markdown).getObjVal? "records" >>= (·.getObjVal? "blocks") >>=
    (·.getObjVal? "blocks") >>= (·.getArr?)).toOption.map fun blocks =>
      blocks.toList.map fun block => (block.getObjValAs? String "kind").toOption) =
  some [some "heading", some "para", some "item", some "code", some "unsupported"]

-- A text with no paragraph and a request with a field missing are rejected.
#guard code "\"text\": \"\"" = some "empty-document"
#guard code "\"text\": \" \\n \"" = some "empty-document"
#guard code "" = some "bad-request"
#guard code "\"text\": \"abc\", \"path\": \"x\"" = some "bad-request"
-- The lexicon is required.
#guard ((Json.parse (Wire.respond Command.docOpen
    "{\"schema\": \"baroco/0.1\", \"text\": \"abc\"}").stdout).toOption.bind fun response =>
    (response.getObjVal? "error" >>= (·.getObjValAs? String "message")).toOption) =
  some "The request has no field \"lexicon\"."

end BarocoTest.Command.DocOpen
