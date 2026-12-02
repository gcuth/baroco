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

/-! ## Rejections -/

#guard code (respond []) = some "bad-request"
#guard code (respond [("op", "erase")]) = some "bad-request"
#guard ((respond [("op", "erase")]).getObjVal? "error" >>=
    (·.getObjValAs? String "message")).toOption = some "The field \"op\" must be \"get\"."
#guard code (respond [("op", "get"), ("doc", "essay-0a1b@v001")]) = some "bad-request"
#guard code (respond [("op", "get"), ("cls", 3)]) = some "bad-request"

end BarocoTest.Command.Lexicon
