import Baroco.Command.Lexicon
import Baroco.Wire.Cli

/-!
# Tests for the subcommand `lexicon`

The golden tests in `fixtures/golden/lexicon` compare whole responses. These
tests look at single fields.
-/

namespace BarocoTest.Command.Lexicon

open Lean (Json)
open Baroco
open Baroco.Source

/-- A lexicon of three documents. The local document adds a class and a member, gives two
registers and drops a member of the base document. -/
def lexicon : Json :=
  let document (fields : List (String × Json)) : Json :=
    Json.mkObj (("schema", "baroco/0.1") :: fields)
  Json.mkObj [
    ("base", document [("cls", Json.mkObj [
      ("stock", Json.arr #["delve", "robust", Json.arr #["it", "is", "worth", "noting"]]),
      ("hype", Json.arr #["leverage/VERB"])])]),
    ("house", document [("cls", Json.mkObj [("stock", Json.arr #["utilize", "delve"])]),
      ("register", Json.mkObj [("kant", "proper")])]),
    ("local", document [("cls", Json.mkObj [("term", Json.arr #["supervenience"])]),
      ("register", Json.mkObj [("supervenience", "technical"), ("kant", "plain")]),
      ("drop", Json.mkObj [("stock", Json.arr #["robust"])])])]

/-- The response of `lexicon` to the request with the fields `fields` and the lexicon of the
tests. -/
def respond (fields : List (String × Json)) : Json :=
  (Json.parse (Wire.respond Command.lexicon (Json.mkObj
    ([("schema", ("baroco/0.1" : Json)), ("lexicon", lexicon)] ++ fields)).compress).stdout).toOption.getD
    .null

/-- A field of a response, as compact JSON. -/
def field (response : Json) (name : String) : Option String :=
  (response.getObjVal? name).toOption.map (·.compress)

/-- The lines of the text of a response. -/
def lines (response : Json) : List String :=
  ((response.getObjValAs? String "text").toOption.getD "").splitOn "\n"

/-- The code of a rejection. -/
def code (response : Json) : Option String :=
  (response.getObjVal? "error" >>= (·.getObjValAs? String "code")).toOption

/-! ## The operation `get` -/

-- The classes of the three documents, without the dropped member.
#guard field (respond [("op", "get")]) "classes" =
  some ("{\"hype\":[\"leverage/VERB\"]," ++
        "\"stock\":[\"delve\",[\"it\",\"is\",\"worth\",\"noting\"],\"utilize\"]," ++
        "\"term\":[\"supervenience\"]}")
-- A later document replaces the register of a word.
#guard field (respond [("op", "get")]) "register" =
  some "{\"kant\":\"plain\",\"supervenience\":\"technical\"}"
#guard field (respond [("op", "get")]) "drops" =
  some "[{\"cls\":\"stock\",\"member\":\"robust\"}]"
#guard field (respond [("op", "get")]) "op" = some "\"get\""
-- The text has one line for each class, in the order of the names.
#guard lines (respond [("op", "get")]) =
  ["The lexicon has 3 classes, 2 registers and 1 drop.",
   "hype: 1 member",
   "stock: 3 members",
   "term: 1 member",
   "Registers: kant (plain), supervenience (technical).",
   "Drops: robust from stock."]

-- With the name of a class, the response has this class only, and the text has its members.
#guard field (respond [("op", "get"), ("cls", "stock")]) "classes" =
  some "{\"stock\":[\"delve\",[\"it\",\"is\",\"worth\",\"noting\"],\"utilize\"]}"
#guard lines (respond [("op", "get"), ("cls", "stock")]) =
  ["Class stock: 3 members.", "delve, it is worth noting, utilize"]
#guard lines (respond [("op", "get"), ("cls", "hype")]) =
  ["Class hype: 1 member.", "leverage/VERB"]
#guard code (respond [("op", "get"), ("cls", "buzz")]) = some "unknown-class"
#guard ((respond [("op", "get"), ("cls", "buzz")]).getObjVal? "error" >>=
    (·.getObjValAs? String "message")).toOption =
  some "The lexicon has no class \"buzz\". The classes are: hype, stock, term."

/-! ## The operation `audit` -/

/-- The fields of a request for an audit of the first version of the text `text`, with the
list of common words `common`. -/
def audited (text : String) (common : List String) : List (String × Json) :=
  let parts := layout text.toList
  [("op", "audit"), ("doc", "essay-0a1b@v001"), ("source", text),
   ("blocks", Wire.encodeBlocks text.toList parts (Wire.lastId parts)),
   ("common", Json.arr (common.map Json.str).toArray)]

/-- The common words of the tests. -/
def common : List String := ["we", "read", "the", "book", "of", "and", "is", "here"]

-- The word `supervenience` has a register in the lexicon of the tests.
#guard field (respond (audited "We read Zeno.\n\nZeno and Hume read the supervenience book."
    common)) "undecided" =
  some ("[{\"count\":2,\"form\":\"zeno\",\"para\":\"p01\",\"span\":[2,3]}," ++
        "{\"count\":1,\"form\":\"hume\",\"para\":\"p02\",\"span\":[2,3]}]")
#guard field (respond (audited "We read Zeno." common)) "op" = some "\"audit\""
#guard field (respond (audited "We read Zeno." common)) "doc" = some "\"essay-0a1b@v001\""
#guard field (respond (audited "We read Zeno." common)) "total" = some "1"
#guard lines (respond (audited "We read Zeno.\n\nZeno and Hume read the supervenience book."
    common)) =
  ["Audit of essay-0a1b@v001: 2 words are not in the list of common words and have no register.",
   "zeno: 2 places, first in p01 [2, 3)",
   "hume: 1 place, first in p02 [2, 3)",
   "Each of them needs a register in the local lexicon: technical, proper, rare or plain."]
#guard lines (respond (audited "We read Zeno." common)) =
  ["Audit of essay-0a1b@v001: 1 word is not in the list of common words and has no register.",
   "zeno: 1 place, first in p01 [2, 3)",
   "It needs a register in the local lexicon: technical, proper, rare or plain."]
-- A document with no such word.
#guard field (respond (audited "We read the book." common)) "undecided" = some "[]"
#guard lines (respond (audited "We read the book." common)) =
  ["Audit of essay-0a1b@v001: each word is in the list of common words or has a register."]

/-- A text with `count` words that are not common: `w1`, `w2`, and so on are no words of
the vocabulary, so the words have letters only. -/
def many (count : Nat) : String :=
  " ".intercalate ((List.range count).map fun number =>
    String.ofList (List.replicate (number + 2) 'z'))

-- The text lists 30 words at most, and the structured content has each word.
#guard (lines (respond (audited (many 32) common))).drop 30 =
  ["zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz: 1 place, first in p01 [29, 30)",
   "... and 2 more words. The structured content has each word.",
   "Each of them needs a register in the local lexicon: technical, proper, rare or plain."]
#guard field (respond (audited (many 32) common)) "total" = some "32"

/-! ## Rejections -/

#guard code (respond []) = some "bad-request"
#guard code (respond [("op", "erase")]) = some "bad-request"
#guard ((respond [("op", "erase")]).getObjVal? "error" >>=
    (·.getObjValAs? String "message")).toOption =
  some "The field \"op\" must be \"get\" or \"audit\"."
#guard code (respond [("op", 3)]) = some "bad-request"
-- Each operation has its fields.
#guard code (respond [("op", "get"), ("doc", "essay-0a1b@v001")]) = some "bad-request"
#guard code (respond [("op", "get"), ("cls", 3)]) = some "bad-request"
#guard code (respond (audited "We read Zeno." common ++ [("cls", ("stock" : Json))])) = some "bad-request"
#guard code (respond ((audited "We read Zeno." common).filter (·.1 != "common"))) =
  some "bad-request"
#guard code (respond ((audited "We read Zeno." common).filter (·.1 != "doc"))) = some "bad-request"
#guard code (respond (audited "We read Zeno." common ++ [("doc", ("essay" : Json))])) =
  some "bad-request"
#guard code (respond ((audited "We read Zeno." common).filter (·.1 != "common") ++
    [("common", Json.arr #[1])])) = some "bad-request"
#guard code (respond ((audited "We read Zeno." common).filter (·.1 != "source") ++
    [("source", ("Another text." : Json))])) = some "bad-blocks"

end BarocoTest.Command.Lexicon
