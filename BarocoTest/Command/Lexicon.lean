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
      ("hype", Json.arr #["leverage/VERB"])]),
      ("trigger", Json.mkObj [
        ("REF", Json.mkObj [("it", Json.mkObj []),
                            ("that", Json.mkObj [("narrow", Json.arr #["PRON", "DET"])])]),
        ("CONN", Json.mkObj [("only if", Json.mkObj [("types", Json.arr #["condition"])])])])]),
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
-- The lexicon of the tests gives no senses to a word.
#guard field (respond [("op", "get")]) "sense" = some "{}"
-- The triggers of the lexicon, by kind and by form.
#guard field (respond [("op", "get")]) "triggers" =
  some ("{\"CONN\":{\"only if\":{\"types\":[\"condition\"]}}," ++
        "\"REF\":{\"it\":{},\"that\":{\"narrow\":[\"PRON\",\"DET\"]}}}")
-- The text has one line for each class, in the order of the names.
#guard lines (respond [("op", "get")]) =
  ["The lexicon has 3 classes, 2 registers and 1 drop.",
   "hype: 1 member",
   "stock: 3 members",
   "term: 1 member",
   "Registers: kant (plain), supervenience (technical).",
   "Drops: robust from stock.",
   "Triggers: REF 2, CONN 1."]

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

/-- The line of an audit of a document with no syntax annotation in force. -/
def noSyntax : String :=
  "The audit of the verbs and of the nouns needs the layer syntax: no paragraph has an " ++
  "annotation in force."

-- The word `supervenience` has a register in the lexicon of the tests.
#guard field (respond (audited "We read Zeno.\n\nZeno and Hume read the supervenience book."
    common)) "undecided" =
  some ("[{\"count\":2,\"para\":\"p01\",\"span\":[2,3],\"word\":\"zeno\"}," ++
        "{\"count\":1,\"para\":\"p02\",\"span\":[2,3],\"word\":\"hume\"}]")
#guard field (respond (audited "We read Zeno." common)) "op" = some "\"audit\""
#guard field (respond (audited "We read Zeno." common)) "doc" = some "\"essay-0a1b@v001\""
-- With no syntax annotation, the audit has no verb and no noun, and the text says why.
#guard (fun response => (field response "verbs", field response "nouns", field response "in_force"))
    (respond (audited "We read Zeno." common)) = (some "[]", some "[]", some "[]")
#guard lines (respond (audited "We read Zeno.\n\nZeno and Hume read the supervenience book."
    common)) =
  ["Audit of essay-0a1b@v001: 2 words are not in the list of common words and have no register.",
   "zeno: 2 places, first in p01 [2, 3)",
   "hume: 1 place, first in p02 [2, 3)",
   "Each of them needs a register in the local lexicon: technical, proper, rare or plain.",
   noSyntax]
#guard lines (respond (audited "We read Zeno." common)) =
  ["Audit of essay-0a1b@v001: 1 word is not in the list of common words and has no register.",
   "zeno: 1 place, first in p01 [2, 3)",
   "It needs a register in the local lexicon: technical, proper, rare or plain.", noSyntax]
-- A document with no such word.
#guard field (respond (audited "We read the book." common)) "undecided" = some "[]"
#guard lines (respond (audited "We read the book." common)) =
  ["Audit of essay-0a1b@v001: each word is in the list of common words or has a register.",
   noSyntax]

/-- A text with `count` words that are not common: `w1`, `w2`, and so on are no words of
the vocabulary, so the words have letters only. -/
def many (count : Nat) : String :=
  " ".intercalate ((List.range count).map fun number =>
    String.ofList (List.replicate (number + 2) 'z'))

-- The text lists 30 words at most, and the structured content has each word.
#guard (lines (respond (audited (many 32) common))).drop 30 =
  ["zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz: 1 place, first in p01 [29, 30)",
   "... and 2 more words. The structured content has each word.",
   "Each of them needs a register in the local lexicon: technical, proper, rare or plain.",
   noSyntax]

/-! ## The operation `audit` with the syntax layer -/

/-- The CoNLL-U text of one sentence: for each word, its form, its lemma, its part of speech,
the id of its head and its relation. -/
def conllu (rows : List (String × String × String × Nat × String)) : String :=
  "\n".intercalate (rows.zipIdx.map fun ((form, lemma, upos, head, relation), id) =>
    "\t".intercalate
      [toString (id + 1), form, lemma, upos, "_", "_", toString head, relation, "_", "_"]) ++ "\n"

/-- An audit with the annotation of the first paragraph by the reader `s1`. -/
def withSyntax (text : String) (rows : List (String × String × String × Nat × String)) :
    List (String × Json) :=
  audited text common ++
    [("syntax", Json.mkObj [("s1", Json.mkObj [("p01", (conllu rows : Json))])])]

/-- `We read Zenos.` -/
def zenos : List (String × String × String × Nat × String) :=
  [("We", "we", "PRON", 2, "nsubj"), ("read", "read", "VERB", 0, "root"),
   ("Zenos", "Zeno", "PROPN", 2, "obj"), (".", ".", "PUNCT", 2, "punct")]

-- The word is in the list under its lemma, and the verb needs a decision on `animate`.
#guard (fun response => (field response "undecided", field response "verbs",
      field response "nouns", field response "in_force"))
    (respond (withSyntax "We read Zenos.\n\nWe read the payments." zenos)) =
  (some "[{\"count\":1,\"para\":\"p01\",\"span\":[2,3],\"word\":\"zeno\"},{\"count\":1,\"para\":\"p02\",\"span\":[3,4],\"word\":\"payments\"}]",
   some "[{\"count\":1,\"para\":\"p01\",\"span\":[1,2],\"word\":\"read\"}]",
   some "[]", some "[{\"para\":\"p01\",\"reader\":\"s1\"}]")
#guard lines (respond (withSyntax "We read Zenos.\n\nWe read the payments." zenos)) =
  ["Audit of essay-0a1b@v001: 2 words are not in the list of common words and have no register.",
   "zeno: 1 place, first in p01 [2, 3)",
   "payments: 1 place, first in p02 [3, 4)",
   "Each of them needs a register in the local lexicon: technical, proper, rare or plain.",
   "Verbs with no decision on the class animate: 1.",
   "read: 1 place, first in p01 [1, 2)",
   "Add each verb that only a person does to the class animate, and give each other verb a " ++
     "register.",
   "Each noun that looks like a nominalisation has a decision on the class nominal.",
   "Syntax in force: s1 for p01.",
   "The audit did not read the verbs and the nouns of p02: no syntax annotation is in force " ++
     "there."]
-- A noun that looks like a nominalisation, and a document with a decision for each word.
#guard lines (respond (withSyntax "We delved the payments."
    [("We", "we", "PRON", 2, "nsubj"), ("delved", "delve", "VERB", 0, "root"),
     ("the", "the", "DET", 4, "det"), ("payments", "payment", "NOUN", 2, "obj"),
     (".", ".", "PUNCT", 2, "punct")])) =
  ["Audit of essay-0a1b@v001: 1 word is not in the list of common words and has no register.",
   "payment: 1 place, first in p01 [3, 4)",
   "It needs a register in the local lexicon: technical, proper, rare or plain.",
   "Each verb has a decision on the class animate.",
   "Nouns that look like nominalisations, with no decision on the class nominal: 1.",
   "payment: 1 place, first in p01 [3, 4)",
   "Add each noun that names an action to the class nominal, and give each other noun a " ++
     "register.",
   "Syntax in force: s1 for p01."]
-- An annotation that is not current is not in force, and an annotation of an unknown
-- paragraph is rejected.
#guard field (respond (withSyntax "We read Zeno." zenos)) "in_force" = some "[]"
#guard code (respond (audited "We read Zeno." common ++
    [("syntax", Json.mkObj [("s1", Json.mkObj [("p09", ("" : Json))])])])) =
  some "unknown-paragraph"

/-! ## The operation `put` -/

/-- The fields of a request that records the registers `registers` for the reader `reader`. -/
def decisions (registers : List (String × String)) (reader : String := "b1") :
    List (String × Json) :=
  [("op", "put"), ("reader", reader),
   ("entries", Json.mkObj [("register", Json.mkObj (registers.map fun (word, register) =>
      (word, (register : Json))))])]

-- The response has the new local document: the document of the request with the registers
-- and with the reader who decided each of them. Its other fields stay.
#guard field (respond (decisions [("hume", "proper"), ("kant", "technical")])) "local" =
  some ("{\"cls\":{\"term\":[\"supervenience\"]}," ++
        "\"decided\":{\"hume\":\"b1\",\"kant\":\"b1\"}," ++
        "\"drop\":{\"stock\":[\"robust\"]}," ++
        "\"register\":{\"hume\":\"proper\",\"kant\":\"technical\"," ++
        "\"supervenience\":\"technical\"},\"schema\":\"baroco/0.1\"}")
-- Each decision has its word, its register, its reader, and the register before it.
#guard field (respond (decisions [("hume", "proper"), ("kant", "technical")])) "decisions" =
  some ("[{\"reader\":\"b1\",\"register\":\"proper\",\"word\":\"hume\"}," ++
        "{\"before\":\"plain\",\"reader\":\"b1\",\"register\":\"technical\"," ++
        "\"word\":\"kant\"}]")
#guard lines (respond (decisions [("hume", "proper"), ("kant", "technical")])) =
  ["Recorded 2 decisions of the reader b1 in the local lexicon.",
   "hume: proper",
   "kant: technical (before: plain)"]
#guard lines (respond (decisions [("hume", "rare")] "owner")) =
  ["Recorded 1 decision of the reader owner in the local lexicon.", "hume: rare"]

/-- The response to a request with a lexicon that has no local document. -/
def withoutLocal (fields : List (String × Json)) : Json :=
  (Json.parse (Wire.respond Command.lexicon (Json.mkObj ([("schema", ("baroco/0.1" : Json)),
    ("lexicon", Json.mkObj [("base", Json.mkObj [("schema", "baroco/0.1"),
      ("cls", Json.mkObj [])])])] ++ fields)).compress).stdout).toOption.getD .null

-- With no local document, the response has a new one.
#guard field (withoutLocal (decisions [("hume", "proper")])) "local" =
  some ("{\"cls\":{},\"decided\":{\"hume\":\"b1\"},\"register\":{\"hume\":\"proper\"}," ++
        "\"schema\":\"baroco/0.1\"}")
-- A later decision about a word replaces the register and the reader.
#guard ((respond (decisions [("supervenience", "rare")] "b2")).getObjVal? "local" >>=
    (·.getObjVal? "decided")).toOption.map (·.compress) = some "{\"supervenience\":\"b2\"}"

-- The request must give a register to one word at least, in the form of a key, and the name
-- of a reader.
#guard code (respond (decisions [])) = some "bad-request"
#guard ((respond (decisions [])).getObjVal? "error" >>= (·.getObjValAs? String "message")).toOption =
  some ("The field \"entries\" must give one decision at least: a register for a word in " ++
        "\"register\", a member for a class in \"cls\", or the senses of a term in \"sense\".")
#guard code (respond (decisions [("Hume", "proper")])) = some "bad-request"
#guard code (respond (decisions [("hume", "name")])) = some "bad-request"
#guard code (respond (decisions [("hume", "proper")] "Reader 1")) = some "bad-request"
#guard code (respond ((decisions [("hume", "proper")]).filter (·.1 != "reader"))) =
  some "bad-request"
#guard code (respond ((decisions [("hume", "proper")]).filter (·.1 != "entries"))) =
  some "bad-request"
#guard code (respond (decisions [("hume", "proper")] ++ [("cls", ("stock" : Json))])) =
  some "bad-request"
#guard code (respond ((decisions [("hume", "proper")]).filter (·.1 != "entries") ++
    [("entries", Json.mkObj [("cls", Json.mkObj [])])])) = some "bad-request"

/-! ## The operation `put` for the members of a class -/

/-- The fields of a request that adds members to classes for the reader `reader`. -/
def additions (classes : List (String × List Json)) (reader : String := "b1") :
    List (String × Json) :=
  [("op", "put"), ("reader", reader),
   ("entries", Json.mkObj [("cls", Json.mkObj (classes.map fun (name, members) =>
      (name, Json.arr members.toArray)))])]

/-- A field of the new local document of a response, as compact JSON. -/
def localField (response : Json) (name : String) : Option String :=
  (response.getObjVal? "local" >>= (·.getObjVal? name)).toOption.map (·.compress)

-- The new local document has each member in its class, after the members that the class had,
-- and the name of the reader for each member.
#guard (fun response => (localField response "cls", localField response "added"))
    (respond (additions [("animate", ["argue", "lead/VERB"]), ("term", ["qualia"])])) =
  (some "{\"animate\":[\"argue\",\"lead/VERB\"],\"term\":[\"supervenience\",\"qualia\"]}",
   some "{\"animate\":{\"argue\":\"b1\",\"lead/VERB\":\"b1\"},\"term\":{\"qualia\":\"b1\"}}")
#guard field (respond (additions [("animate", ["argue", "lead/VERB"]), ("term", ["qualia"])]))
    "decisions" =
  some ("[{\"cls\":\"animate\",\"member\":\"argue\",\"reader\":\"b1\"}," ++
        "{\"cls\":\"animate\",\"member\":\"lead/VERB\",\"reader\":\"b1\"}," ++
        "{\"cls\":\"term\",\"member\":\"qualia\",\"reader\":\"b1\"}]")
#guard lines (respond (additions [("animate", ["argue", "lead/VERB"]), ("term", ["qualia"])])) =
  ["Recorded 3 decisions of the reader b1 in the local lexicon.",
   "argue: class animate", "lead/VERB: class animate", "qualia: class term"]
-- The other fields of the local document stay.
#guard localField (respond (additions [("animate", ["argue"])])) "register" =
  some "{\"kant\":\"plain\",\"supervenience\":\"technical\"}"
-- A member that the class has in the lexicon is no new member: the document does not change
-- for it, and the decision says so.
#guard (fun response => (localField response "cls", localField response "added",
      field response "decisions", lines response))
    (respond (additions [("stock", ["delve"]), ("term", ["supervenience"])])) =
  (some "{\"term\":[\"supervenience\"]}", none,
   some ("[{\"before\":true,\"cls\":\"stock\",\"member\":\"delve\",\"reader\":\"b1\"}," ++
         "{\"before\":true,\"cls\":\"term\",\"member\":\"supervenience\",\"reader\":\"b1\"}]"),
   ["Recorded 2 decisions of the reader b1 in the local lexicon.",
    "delve: class stock (a member before)", "supervenience: class term (a member before)"])
-- A request can give registers and members.
#guard lines (respond [("op", "put"), ("reader", "b2"), ("entries", Json.mkObj [
    ("register", Json.mkObj [("rise", "plain")]),
    ("cls", Json.mkObj [("nominal", Json.arr #["payment"])])])]) =
  ["Recorded 2 decisions of the reader b2 in the local lexicon.", "rise: plain",
   "payment: class nominal"]
-- A member that a lexicon document drops stays out of its class: the request is rejected.
#guard code (respond (additions [("stock", ["robust"])])) = some "dropped-member"
#guard ((respond (additions [("stock", ["robust"])])).getObjVal? "error" >>=
    (·.getObjValAs? String "message")).toOption =
  some ("The field \"entries.cls.stock\" has the member \"robust\", and a lexicon document " ++
        "drops this member from the class. Only the owner can remove a drop from a lexicon " ++
        "file.")
-- A member of a request is a form, or a lemma with a part of speech.
#guard ((respond (additions [("stock", [Json.arr #["it", "is"]])])).getObjVal? "error" >>=
    (·.getObjValAs? String "message")).toOption =
  some ("The field \"entries.cls.stock[0]\" must be a form or a lemma with a part of speech: " ++
        "the owner writes a member of more than one word in a lexicon file.")
#guard code (respond (additions [("Stock", ["delve"])])) = some "bad-request"
#guard code (respond (additions [("stock", ["Delve"])])) = some "bad-request"

/-! ## Rejections -/

#guard code (respond []) = some "bad-request"
#guard code (respond [("op", "erase")]) = some "bad-request"
#guard ((respond [("op", "erase")]).getObjVal? "error" >>=
    (·.getObjValAs? String "message")).toOption =
  some "The field \"op\" must be \"get\", \"audit\" or \"put\"."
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

/-! ## The senses of a term -/

/-- The fields of a request that records the senses `senses` of words for the reader `b1`,
with the registers `registers`. -/
def sensing (senses : List (String × List String)) (registers : List (String × String) := []) :
    List (String × Json) :=
  let entries : List (String × Json) :=
    [("sense", Json.mkObj (senses.map fun (word, ids) =>
       (word, Json.arr (ids.map Json.str).toArray)))] ++
    (if registers.isEmpty then [] else
      [("register", Json.mkObj (registers.map fun (word, register) => (word, (register : Json))))])
  [("op", "put"), ("reader", "b1"), ("entries", Json.mkObj entries)]

-- A reader gives the senses of a technical term: the new local document has them.
#guard localField (respond (sensing [("supervenience", ["strong", "weak"])])) "sense" =
  some "{\"supervenience\":[\"strong\",\"weak\"]}"
#guard field (respond (sensing [("supervenience", ["strong", "weak"])])) "decisions" =
  some "[{\"reader\":\"b1\",\"senses\":[\"strong\",\"weak\"],\"word\":\"supervenience\"}]"
#guard lines (respond (sensing [("supervenience", ["strong", "weak"])])) =
  ["Recorded 1 decision of the reader b1 in the local lexicon.",
   "supervenience: senses strong, weak"]
-- A request can give the register and the senses of a word.
#guard localField (respond (sensing [("cause", ["efficient", "final"])] [("cause", "technical")]))
    "sense" = some "{\"cause\":[\"efficient\",\"final\"]}"
#guard lines (respond (sensing [("cause", ["efficient", "final"])] [("cause", "technical")])) =
  ["Recorded 2 decisions of the reader b1 in the local lexicon.",
   "cause: technical",
   "cause: senses efficient, final"]
-- Only a technical term has senses.
#guard code (respond (sensing [("kant", ["early", "late"])])) = some "not-a-term"
#guard ((respond (sensing [("cause", ["efficient", "final"])])).getObjVal? "error" >>=
    (·.getObjValAs? String "message")).toOption =
  some ("The field \"entries.sense\" has the word \"cause\", and this word does not have the " ++
        "register \"technical\". Only a technical term has senses: give the register in the " ++
        "field \"register\" of the same request.")
#guard code (respond (sensing [("supervenience", ["strong"])])) = some "bad-request"
-- The merged lexicon of a request with senses shows them.
#guard lines (respond [("op", "get"), ("lexicon", lexicon.setObjVal! "local"
    (((lexicon.getObjVal? "local").toOption.getD .null).setObjVal! "sense"
      (Json.mkObj [("supervenience", Json.arr #["strong", "weak"])])))]) =
  ["The lexicon has 3 classes, 2 registers and 1 drop.",
   "hype: 1 member",
   "stock: 3 members",
   "term: 1 member",
   "Registers: kant (plain), supervenience (technical).",
   "Senses: supervenience (strong, weak).",
   "Drops: robust from stock.",
   "Triggers: REF 2, CONN 1."]

end BarocoTest.Command.Lexicon
