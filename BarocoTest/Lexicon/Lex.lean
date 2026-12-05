import Baroco.Wire.Lexicon

/-!
# Tests for `Baroco.Lexicon` and `Baroco.Wire.Lexicon`
-/

namespace BarocoTest.Lexicon.Lex

open Lean (Json)
open Baroco
open Baroco.Wire

deriving instance DecidableEq for Except

/-- The JSON value in `text`, or `null` if `text` is not JSON. -/
def json (text : String) : Json := (Json.parse text).toOption.getD .null

/-- A lexicon document with the classes `classes`, as JSON text. -/
def document (classes : String) : String :=
  "{\"schema\": \"baroco/0.1\", \"cls\": {" ++ classes ++ "}}"

/-- The lexicon of the request in `text`, or the message of its rejection. -/
def decode (text : String) : Except String Lexicon :=
  let decoded : Decoded Lexicon := do (← (Cursor.top (json text)).object ["lexicon"]).lexicon
  decoded.mapError (·.message)

/-- A request with the three lexicon documents `base`, `house` and `local`. -/
def request (base house «local» : String) : String :=
  "{\"lexicon\": {\"base\": " ++ base ++ ", \"house\": " ++ house ++ ", \"local\": " ++
  «local» ++ "}}"

/-! ## Classes -/

/-- A lexicon with two classes. -/
def sample : Lexicon :=
  { classes := [("stock", ["delve", "robust"]), ("grand-noun", ["tapestry"])] }

#guard sample.members "stock" = ["delve", "robust"]
#guard sample.members "nothing" = []
-- A form is compared in lower case.
#guard sample.has "stock" "delve" && sample.has "stock" "Delve" && sample.has "stock" "ROBUST"
#guard !sample.has "stock" "delves" && !sample.has "stock" "tapestry"
#guard !sample.has "nothing" "delve"

/-- A lexicon with a clitic, a compound and the register of a name with an apostrophe. -/
def keyed : Lexicon :=
  { classes := [("hype", ["cutting-edge", "'s"])], register := [("o'brien", .proper)] }

-- A form is compared by its key: each apostrophe and each hyphen is the one of the lexicon.
#guard keyed.has "hype" "’S" && keyed.has "hype" "'s"
#guard keyed.has "hype" ("Cutting" ++ String.singleton (Char.ofNat 0x2011) ++ "Edge")
#guard keyed.registerOf "O’Brien" = some .proper && keyed.registerOf "O'BRIEN" = some .proper

-- A check that reads each word compares the number of the key of a word with the numbers
-- of the members of a class. The answer is that of the comparison of the strings.
#guard sample.formCodes "stock" = ["delve", "robust"].map Source.codeOfKey
#guard sample.formCodes "nothing" = [] && sample.phraseCodes "stock" = []
#guard ({ classes := [("throat", [.phrase ["it", "is"], .form "so"])] } : Lexicon).phraseCodes
  "throat" = [["it", "is"].map Source.codeOfKey]
#guard (Source.words (Source.tokenize "They DELVE in robust tapestry".toList)).map
  (fun word => (sample.formCodes "stock").contains word.code) = [false, true, false, true, false]
#guard (Source.words (Source.tokenize "They DELVE in robust tapestry".toList)).map
  (fun word => sample.has "stock" word.form) = [false, true, false, true, false]

-- The numbers of the declared terms are those of the words with the register `technical`.
#guard keyed.termCodes = []
#guard ({ classes := [], register := [("monad", .technical), ("o'brien", .proper)] } : Lexicon
  ).termCodes = [Source.codeOfKey "monad"]

/-! ## Kinds of members -/

/-- A lexicon with the three kinds of members in one class. -/
def kinds : Lexicon :=
  { classes := [("throat", [.form "notably", .phrase ["it", "is", "worth", "noting"],
                             .tagged "leverage" "VERB", .phrase ["importantly", ","]]),
                ("stock", [.tagged "harness" "VERB"])] }

#guard kinds.members "throat" = ["notably"]
#guard kinds.phrases "throat" = [["it", "is", "worth", "noting"], ["importantly", ","]]
#guard kinds.has "throat" "Notably" && !kinds.has "throat" "leverage" && !kinds.has "throat" "it"
-- An entry with a part of speech does not apply without a syntax annotation; it is counted.
#guard kinds.taggedCount = 2 && sample.taggedCount = 0

/-! ## Merge: a later lexicon adds classes and members -/

#guard (sample.merge { classes := [("stock", ["harness", "delve"]), ("hype", ["vibrant"])] }) =
  { classes := [("stock", ["delve", "robust", "harness"]), ("grand-noun", ["tapestry"]),
                ("hype", ["vibrant"])] }
#guard sample.merge Lexicon.empty = sample
#guard Lexicon.empty.merge sample = sample

/-! ## Registers -/

/-- A lexicon with registers. -/
def registered : Lexicon :=
  { classes := [], register := [("supervenience", .technical), ("hume", .proper)] }

#guard registered.registerOf "Supervenience" = some .technical
#guard registered.registerOf "hume" = some .proper && registered.registerOf "cause" = none
-- A declared term is a word with the register `technical`.
#guard registered.isTerm "Supervenience" && !registered.isTerm "hume" && !registered.isTerm "cause"
-- A later lexicon replaces the register of a word.
#guard (registered.merge { classes := [], register := [("hume", .plain), ("qualia", .rare)] }).register =
  [("hume", .plain), ("qualia", .rare), ("supervenience", .technical)]
#guard (Register.all.map (·.toString)) = ["technical", "proper", "rare", "plain"]

/-- A lexicon where a reader decided the register of one word. -/
def decided : Lexicon :=
  { classes := [], register := [("supervenience", .technical), ("hume", .proper)]
    decided := [("supervenience", "b1")] }

#guard decided.deciderOf "Supervenience" = some "b1" && decided.deciderOf "hume" = none
-- A later lexicon that gives a register to a word also says who decided it, or nobody.
#guard (decided.merge { classes := [], register := [("hume", .plain)], decided := [("hume", "b2")]
    }).decided = [("hume", "b2"), ("supervenience", "b1")]
#guard (decided.merge { classes := [], register := [("supervenience", .rare)] }).decided = []
#guard (decided.merge { classes := [("stock", ["delve"])] }).decided = [("supervenience", "b1")]
#guard Register.parse "rare" = some .rare && Register.parse "common" = none

/-! ## Drops: a later lexicon removes a member only with an explicit drop -/

/-- A later lexicon that drops `robust` from the class `stock`. -/
def dropping : Lexicon := { classes := [], drops := [("stock", .form "robust")] }

#guard (sample.merge dropping).members "stock" = ["delve"]
#guard (sample.merge dropping).members "grand-noun" = ["tapestry"]
#guard (sample.merge dropping).drops = [("stock", .form "robust")]
-- A dropped member stays out when a later lexicon adds it again, and a drop is listed once.
#guard ((sample.merge dropping).merge
    { classes := [("stock", ["robust", "harness"])],
      drops := [("stock", .form "robust")] }).members "stock" = ["delve", "harness"]
#guard ((sample.merge dropping).merge dropping).drops = [("stock", .form "robust")]
-- A drop names a class: the same form stays in another class.
#guard (({ classes := [("stock", ["robust"]), ("hype", ["robust"])] } : Lexicon).merge
    dropping).members "hype" = ["robust"]

/-! ## Decoding -/

#guard decode (request (document "\"stock\": [\"delve\", \"robust\"]") "null" "null") =
  .ok { classes := [("stock", ["delve", "robust"])] }

-- The three documents merge in the order base, house, local.
#guard decode (request
    (document "\"stock\": [\"delve\"]")
    (document "\"stock\": [\"robust\"], \"hype\": [\"vibrant\"]")
    (document "\"hype\": [\"stunning\"], \"stock\": [\"delve\"]")) =
  .ok { classes := [("stock", ["delve", "robust"]), ("hype", ["vibrant", "stunning"])] }

-- The house document and the local document are optional. The base document is not.
#guard decode "{\"lexicon\": {\"base\": {\"schema\": \"baroco/0.1\", \"cls\": {}}}}" =
  .ok Lexicon.empty
#guard decode "{\"lexicon\": {}}" = .error "The value at \"lexicon\" has no field \"base\"."
#guard decode "{}" = .error "The request has no field \"lexicon\"."

-- The three kinds of members.
#guard decode (request (document
    "\"throat\": [\"notably\", [\"it\", \"is\", \"worth\", \"noting\"], \"leverage/VERB\"]")
    "null" "null") =
  .ok { classes := [("throat", [.form "notably", .phrase ["it", "is", "worth", "noting"],
                                 .tagged "leverage" "VERB"])] }

-- Registers and drops.
#guard decode (request
    (document "\"stock\": [\"delve\", \"robust\", [\"in\", \"fact\"]]")
    "null"
    ("{\"schema\": \"baroco/0.1\", \"cls\": {}, \"register\": {\"supervenience\": \"technical\"}, " ++
     "\"drop\": {\"stock\": [\"robust\", [\"in\", \"fact\"]]}}")) =
  .ok { classes := [("stock", ["delve"])]
        register := [("supervenience", .technical)]
        drops := [("stock", .form "robust"), ("stock", .phrase ["in", "fact"])] }

/-! ## Documents that do not have the form -/

/-- What a form is, in the text of a rejection. -/
def formRule : String :=
  "a form in lower case with no space and no \"/\", and with \"'\" for each apostrophe and " ++
  "\"-\" for each hyphen in a word"

/-- The rejection of a member of a class that is a string. -/
def memberRule (path : String) : String :=
  "The field \"" ++ path ++ "\" must be " ++ formRule ++
  ", or a lemma and a part of speech such as \"leverage/VERB\"."

#guard decode (request ("{\"schema\": \"baroco/0.1\", \"cls\": {}, " ++
    "\"register\": {\"hume\": \"name\"}}") "null" "null") =
  .error ("The field \"lexicon.base.register.hume\" must be \"technical\", \"proper\", " ++
          "\"rare\" or \"plain\".")
#guard decode (request ("{\"schema\": \"baroco/0.1\", \"cls\": {}, " ++
    "\"register\": {\"Hume\": \"proper\"}}") "null" "null") =
  .error ("The field \"lexicon.base.register\" has the word \"Hume\". A word must be " ++
          formRule ++ ".")
#guard decode (request ("{\"schema\": \"baroco/0.1\", \"cls\": {}, \"drop\": [\"robust\"]}")
    "null" "null") = .error "The field \"lexicon.base.drop\" must be an object."

#guard decode (request "{\"cls\": {}}" "null" "null") =
  .error "The value at \"lexicon.base\" has no field \"schema\"."
#guard decode (request "{\"schema\": \"baroco/0.0\", \"cls\": {}}" "null" "null") =
  .error "The field \"lexicon.base.schema\" must be \"baroco/0.1\"."
#guard decode (request (document "\"Stock\": []") "null" "null") =
  .error ("The field \"lexicon.base.cls\" has the class name \"Stock\". A class name must " ++
          "be lower-case words with hyphens between them, such as \"grand-noun\".")
#guard decode (request (document "\"stock\": [\"Delve\"]") "null" "null") =
  .error (memberRule "lexicon.base.cls.stock[0]")
#guard decode (request (document "\"stock\": [\"\"]") "null" "null") =
  .error (memberRule "lexicon.base.cls.stock[0]")
#guard decode (request (document "\"stock\": [\"in fact\"]") "null" "null") =
  .error (memberRule "lexicon.base.cls.stock[0]")
#guard decode (request (document "\"stock\": [\"leverage/verb\"]") "null" "null") =
  .error (memberRule "lexicon.base.cls.stock[0]")
#guard decode (request (document "\"stock\": [\"a/b/c\"]") "null" "null") =
  .error (memberRule "lexicon.base.cls.stock[0]")
#guard decode (request (document "\"stock\": [[\"alone\"]]") "null" "null") =
  .error "The field \"lexicon.base.cls.stock[0]\" must be a list of two forms or more."
#guard decode (request (document "\"stock\": [[\"it\", \"Is\"]]") "null" "null") =
  .error ("The field \"lexicon.base.cls.stock[0][1]\" must be " ++ formRule ++ ".")
-- A form with the right single quotation mark or with another hyphen is not a key.
#guard decode (request (document "\"stock\": [\"o’clock\"]") "null" "null") =
  .error (memberRule "lexicon.base.cls.stock[0]")
#guard decode (request (document "\"stock\": [[\"here\", \"’s\"]]") "null" "null") =
  .error ("The field \"lexicon.base.cls.stock[0][1]\" must be " ++ formRule ++ ".")
-- A mark of one character is a key: the right single quotation mark can be a member.
#guard (decode (request (document "\"decor\": [\"’\", \"—\"]") "null" "null")).isOk
-- A no-break space is a space.
#guard decode (request (document ("\"stock\": [\"in" ++ String.singleton (Char.ofNat 0xA0) ++
    "fact\"]")) "null" "null") = .error (memberRule "lexicon.base.cls.stock[0]")
#guard decode (request (document ("\"stock\": [\"well" ++ String.singleton (Char.ofNat 0x2010) ++
    "known\"]")) "null" "null") = .error (memberRule "lexicon.base.cls.stock[0]")
#guard decode (request (document "\"stock\": \"delve\"") "null" "null") =
  .error "The field \"lexicon.base.cls.stock\" must be a list."
#guard decode (request (document "") (document "\"hype\": [3]") "null") =
  .error "The field \"lexicon.house.cls.hype[0]\" must be a string."
#guard decode (request "{\"schema\": \"baroco/0.1\", \"cls\": {}, \"classes\": {}}" "null" "null") =
  .error ("The value at \"lexicon.base\" has the unknown field \"classes\". " ++
          "Its fields are: \"schema\", \"cls\", \"added\", \"register\", \"decided\", " ++
          "\"sense\", \"drop\", \"rules\", \"trigger\".")

/-! ## Settings of the owner for style rules -/

/-- The settings of the request in `text`, for the rules `STY-W02` and `STY-W08`, or the
message of its rejection. -/
def settings (text : String) : Except String Style.Settings :=
  let decoded : Decoded Style.Settings := do
    (← (Cursor.top (json text)).object ["lexicon"]).settings ["STY-W02", "STY-W08"]
  decoded.mapError (·.message)

/-- A lexicon document with the field `rules`, as JSON text. -/
def withRules (rules : String) : String :=
  "{\"schema\": \"baroco/0.1\", \"cls\": {}, \"rules\": " ++ rules ++ "}"

#guard settings (request (document "") "null" "null") = .ok []
#guard settings (request (document "")
    (withRules "{\"STY-W02\": {\"severity\": \"note\"}, \"STY-W08\": {\"budget\": {\"limit\": 3}}}")
    (withRules "{\"STY-W08\": {\"budget\": {\"limit\": 1, \"per\": 100}, \"off\": true}}")) =
  .ok [("STY-W02", { severity := some .note }),
       ("STY-W08", { budget := some (.rate 1 100), off := some true })]
-- The documents with settings are also lexicon documents.
#guard (decode (request (withRules "{\"STY-W02\": {\"off\": true}}") "null" "null")).isOk

#guard settings (request (withRules "{\"STY-X99\": {\"off\": true}}") "null" "null") =
  .error "The field \"lexicon.base.rules\" has the rule id \"STY-X99\". No rule has this id."
-- An unknown rule id has the right form, so the rejection has a code of its own.
#guard (do (← (Cursor.top (json (request (withRules "{\"STY-X99\": {}}") "null" "null"))).object
      ["lexicon"]).settings ["STY-W02"] : Decoded Style.Settings).mapError (·.code) =
  .error "unknown-rule"
#guard settings (request (withRules "{\"STY-W02\": {\"severity\": \"error\"}}") "null" "null") =
  .error "The field \"lexicon.base.rules.STY-W02.severity\" must be \"ban\", \"warn\" or \"note\"."
#guard settings (request (withRules "{\"STY-W02\": {\"budget\": {\"limit\": 1, \"per\": 0}}}")
    "null" "null") =
  .error ("The field \"lexicon.base.rules.STY-W02.budget.per\" must be a whole number of words " ++
          "that is 1 or more.")
-- A budget for each number of clauses has the unit `clauses`.
#guard settings (request (withRules
    "{\"STY-W02\": {\"budget\": {\"limit\": 1, \"per\": 5, \"unit\": \"clauses\"}}}") "null"
    "null") = .ok [("STY-W02", { budget := some (.share 1 5) })]
#guard settings (request (withRules
    "{\"STY-W02\": {\"budget\": {\"limit\": 1, \"per\": 0, \"unit\": \"clauses\"}}}") "null"
    "null") =
  .error ("The field \"lexicon.base.rules.STY-W02.budget.per\" must be a whole number of " ++
          "clauses that is 1 or more.")
#guard settings (request (withRules
    "{\"STY-W08\": {\"budget\": {\"limit\": 1, \"per\": 5, \"unit\": \"words\"}}}") "null"
    "null") = .ok [("STY-W08", { budget := some (.rate 1 5) })]
#guard settings (request (withRules
    "{\"STY-W08\": {\"budget\": {\"limit\": 1, \"per\": 5, \"unit\": \"lines\"}}}") "null"
    "null") =
  .error ("The field \"lexicon.base.rules.STY-W08.budget.unit\" must be \"words\" or " ++
          "\"clauses\".")
#guard settings (request (withRules
    "{\"STY-W08\": {\"budget\": {\"limit\": 1, \"unit\": \"clauses\"}}}") "null" "null") =
  .error ("The field \"lexicon.base.rules.STY-W08.budget.unit\" needs the field \"per\": a " ++
          "budget for each document has no unit.")
#guard (budgetJson (.share 1 10)).compress = "{\"limit\":1,\"per\":10,\"unit\":\"clauses\"}"
#guard (budgetJson (.rate 1 200)).compress = "{\"limit\":1,\"per\":200}"
#guard settings (request (withRules "{\"STY-W02\": {\"budget\": {\"per\": 100}}}") "null" "null") =
  .error "The value at \"lexicon.base.rules.STY-W02.budget\" has no field \"limit\"."
#guard settings (request (withRules "[]") "null" "null") =
  .error "The field \"lexicon.base.rules\" must be an object."
#guard settings (request (withRules "{\"STY-W02\": {\"on\": true}}") "null" "null") =
  .error ("The value at \"lexicon.base.rules.STY-W02\" has the unknown field \"on\". " ++
          "Its fields are: \"severity\", \"budget\", \"off\".")

/-! ## The senses of a term -/

/-- A lexicon where the text uses one word in two senses. -/
def sensed : Lexicon :=
  { classes := [], register := [("cause", .technical)]
    senses := [("cause", ["efficient", "final"])] }

-- The senses of a word are compared by its key, and a word with one sense has none.
#guard sensed.sensesOf "Cause" = ["efficient", "final"] && sensed.sensesOf "effect" = []
-- A later lexicon replaces the senses of a word, and adds the senses of other words.
#guard (sensed.merge { classes := [], senses := [("cause", ["first", "second", "third"]),
                                                 ("law", ["rule", "statute"])] }).senses =
  [("cause", ["first", "second", "third"]), ("law", ["rule", "statute"])]
#guard (sensed.merge { classes := [("stock", ["delve"])] }).senses = sensed.senses
-- A document gives the senses of a word in the field `sense`: two ids or more, each one time.
#guard (decode (request (document "" ++ "") "null"
    "{\"schema\": \"baroco/0.1\", \"cls\": {}, \"sense\": {\"cause\": [\"efficient\", \"final\"]}}")).map
    (·.senses) = .ok [("cause", ["efficient", "final"])]
#guard decode (request (document "") "null"
    "{\"schema\": \"baroco/0.1\", \"cls\": {}, \"sense\": {\"cause\": [\"efficient\"]}}") =
  .error ("The field \"lexicon.local.sense.cause\" must name two senses or more, each one " ++
          "time: a word with one sense has no senses in the lexicon.")
#guard (decode (request (document "") "null"
    "{\"schema\": \"baroco/0.1\", \"cls\": {}, \"sense\": {\"cause\": [\"a\", \"a\"]}}")).isOk
  = false
#guard decode (request (document "") "null"
    "{\"schema\": \"baroco/0.1\", \"cls\": {}, \"sense\": {\"cause\": [\"a\", \"Final\"]}}") =
  .error ("The field \"lexicon.local.sense.cause[1]\" must be the id of a sense: lower-case " ++
          "letters, digits and hyphens, with a letter first, such as \"sense-1\".")
#guard (decode (request (document "") "null"
    "{\"schema\": \"baroco/0.1\", \"cls\": {}, \"sense\": {\"Cause\": [\"a\", \"b\"]}}")).isOk
  = false
#guard (decode (request (document "") "null"
    "{\"schema\": \"baroco/0.1\", \"cls\": {}, \"sense\": []}")).isOk = false

/-! ## Who decided a register -/

/-- A lexicon document with the register `proper` for the word `hume`, and with the field
`decided` that has the JSON text `decided`. -/
def withDecided (decided : String) : String :=
  "{\"schema\": \"baroco/0.1\", \"cls\": {}, \"register\": {\"hume\": \"proper\"}, " ++
  "\"decided\": " ++ decided ++ "}"

#guard decode (request (document "") "null" (withDecided "{\"hume\": \"b1\"}")) =
  .ok { classes := [], register := [("hume", .proper)], decided := [("hume", "b1")] }
#guard (decode (request (document "") "null" (withDecided "{}"))).map (·.decided) = .ok []
-- The field names a word that has a register in the same document.
#guard decode (request (document "") "null" (withDecided "{\"kant\": \"b1\"}")) =
  .error ("The field \"lexicon.local.decided\" has the word \"kant\", and the document " ++
          "gives no register to this word.")
-- The name of a reader has lower-case letters, digits and hyphens, with a letter first.
#guard decode (request (document "") "null" (withDecided "{\"hume\": \"Reader 1\"}")) =
  .error ("The field \"lexicon.local.decided.hume\" must be the name of a reader: lower-case " ++
          "letters, digits and hyphens, with a letter first, such as \"b1\", and not the word \"intent\".")
#guard (decode (request (document "") "null" (withDecided "{\"hume\": 1}"))).isOk = false
#guard (decode (request (document "") "null" (withDecided "[]"))).isOk = false

/-! ## Who added a member to a class -/

/-- A lexicon document with two members of the class `animate`, and with the field `added`
that has the JSON text `added`. -/
def withAdded (added : String) : String :=
  "{\"schema\": \"baroco/0.1\", \"cls\": {\"animate\": [\"argue\", \"lead/VERB\"]}, " ++
  "\"added\": " ++ added ++ "}"

#guard (decode (request (document "") "null"
    (withAdded "{\"animate\": {\"argue\": \"b1\", \"lead/VERB\": \"b2\"}}"))).map (·.added) =
  .ok [("animate", .form "argue", "b1"), ("animate", .tagged "lead" "VERB", "b2")]
#guard (decode (request (document "") "null" (withAdded "{}"))).map (·.added) = .ok []
-- The field names a member of a class of the same document.
#guard decode (request (document "") "null" (withAdded "{\"animate\": {\"rise\": \"b1\"}}")) =
  .error ("The field \"lexicon.local.added.animate\" has the member \"rise\", and the document " ++
          "does not have this member in the class \"animate\".")
#guard decode (request (document "") "null" (withAdded "{\"nominal\": {\"argue\": \"b1\"}}")) =
  .error ("The field \"lexicon.local.added.nominal\" has the member \"argue\", and the " ++
          "document does not have this member in the class \"nominal\".")
-- A member is a form, or a lemma with a part of speech. The name of a reader has its form.
#guard (decode (request (document "") "null"
    (withAdded "{\"animate\": {\"Argue\": \"b1\"}}"))).isOk = false
#guard decode (request (document "") "null" (withAdded "{\"animate\": {\"argue\": \"B 1\"}}")) =
  .error ("The field \"lexicon.local.added.animate.argue\" must be the name of a reader: " ++
          "lower-case letters, digits and hyphens, with a letter first, such as \"b1\", and not the word \"intent\".")
#guard (decode (request (document "") "null" (withAdded "[]"))).isOk = false
-- The merged lexicon has the readers of each document, those of the later document first.
#guard (({ classes := [("animate", ["argue"])], added := [("animate", .form "argue", "b1")] }
    : Lexicon).merge { classes := [("animate", ["lead"])],
                       added := [("animate", .form "lead", "b2")] }).added =
  [("animate", .form "lead", "b2"), ("animate", .form "argue", "b1")]

/-! ## Triggers -/

/-- A lexicon document with the field `trigger` that has the JSON text `trigger`. -/
def withTriggers (trigger : String) : String :=
  "{\"schema\": \"baroco/0.1\", \"cls\": {}, \"trigger\": " ++ trigger ++ "}"

/-- The texts of the weak forms of the lexicon of a request. -/
def weakOf (text : String) : Except String (List String) :=
  (decode text).map fun lexicon => (lexicon.triggers.filter (·.weak)).map (·.text)

/-- The kind, the text, the relations and the parts of speech of each trigger of the lexicon
of a request. -/
def triggersOf (text : String) :
    Except String (List (String × String × List String × List String)) :=
  (decode text).map fun lexicon => lexicon.triggers.map fun trigger =>
    (trigger.kind.name, trigger.text, trigger.types.map (·.name), trigger.narrow.map (·.name))

-- A trigger is a form, or forms with a space between each two of them. A connective names
-- the relations that it can signal, and a narrow trigger names its parts of speech.
#guard triggersOf (request (withTriggers
    ("{\"CONN\": {\"it follows that\": {\"types\": [\"inference\"]}, " ++
     "\"for\": {\"types\": [\"inference\", \"explanation\"], \"narrow\": [\"SCONJ\", \"CCONJ\"]}}, " ++
     "\"REF\": {\"it\": {}, \"that\": {\"narrow\": [\"PRON\"]}}, " ++
     "\"ATTR\": {\"on * 's account\": {}}}")) "null" "null") =
  .ok [("ATTR", "on * 's account", [], []),
       ("CONN", "for", ["inference", "explanation"], ["SCONJ", "CCONJ"]),
       ("CONN", "it follows that", ["inference"], []),
       ("REF", "it", [], []), ("REF", "that", [], ["PRON"])]
#guard triggersOf (request (document "") "null" "null") = .ok []
-- A later document replaces a trigger and adds triggers.
#guard triggersOf (request (withTriggers "{\"REF\": {\"it\": {}, \"one\": {}}}")
    (withTriggers "{\"REF\": {\"one\": {\"narrow\": [\"PRON\"]}, \"she\": {}}}") "null") =
  .ok [("REF", "it", [], []), ("REF", "one", [], ["PRON"]), ("REF", "she", [], [])]
-- The kind is a kind that has trigger forms.
#guard triggersOf (request (withTriggers "{\"UNIT\": {\"it\": {}}}") "null" "null") =
  .error ("The field \"lexicon.base.trigger\" has the kind \"UNIT\". The kinds with " ++
          "triggers are: REF, CONN, ATTR, STANCE, PROM, BACK, SCOPE, MODAL, QUANT, NEGC, " ++
          "CMP, EX, RANGE.")
#guard (triggersOf (request (withTriggers "{\"DEF\": {}}") "null" "null")).isOk = false
-- A form of a trigger is a key, and the form `*` is not the first form.
#guard triggersOf (request (withTriggers "{\"REF\": {\"It\": {}}}") "null" "null") =
  .error ("The field \"lexicon.base.trigger.REF\" has the trigger \"It\". A trigger is " ++
          "forms in lower case with one space between each two of them. The form \"*\" is " ++
          "any one word, and it is not the first form.")
#guard (triggersOf (request (withTriggers "{\"REF\": {\"* former\": {}}}") "null" "null")).isOk
  = false
#guard (triggersOf (request (withTriggers "{\"REF\": {\"the  former\": {}}}") "null" "null")).isOk
  = false
#guard (triggersOf (request (withTriggers "{\"REF\": {\"\": {}}}") "null" "null")).isOk = false
-- Only a connective has relations, and each is a relation of the closed list.
#guard triggersOf (request (withTriggers "{\"REF\": {\"it\": {\"types\": [\"inference\"]}}}")
    "null" "null") =
  .error ("The field \"lexicon.base.trigger.REF.it.types\" is for a trigger of the kind CONN " ++
          "only.")
#guard triggersOf (request (withTriggers "{\"CONN\": {\"so\": {\"types\": [\"reason\"]}}}")
    "null" "null") =
  .error ("The field \"lexicon.base.trigger.CONN.so.types[0]\" must be a relation: " ++
          "\"inference\", \"explanation\", \"condition\", \"concession\", \"contrast\", " ++
          "\"temporal\", \"purpose\", \"elaboration\", \"instance\", \"restatement\", " ++
          "\"alternative\", \"addition\" or \"none\".")
-- The parts of speech of a narrow trigger are tags of Universal Dependencies: one or more.
#guard triggersOf (request (withTriggers "{\"REF\": {\"that\": {\"narrow\": [\"PRN\"]}}}")
    "null" "null") =
  .error ("The field \"lexicon.base.trigger.REF.that.narrow[0]\" must be a part of speech of " ++
          "Universal Dependencies, such as \"PRON\".")
#guard (triggersOf (request (withTriggers "{\"REF\": {\"that\": {\"narrow\": []}}}") "null"
    "null")).isOk = false
-- A scope-bearing form can be weak. Only a form of the kind `SCOPE` has this property, and
-- a form that is not weak does not have the field.
#guard weakOf (request (withTriggers
    "{\"SCOPE\": {\"a\": {\"weak\": true}, \"not\": {}, \"no one\": {}}}") "null" "null") =
  .ok ["a"]
#guard triggersOf (request (withTriggers "{\"REF\": {\"that\": {\"weak\": true}}}") "null"
    "null") =
  .error "The field \"lexicon.base.trigger.REF.that.weak\" is for a form of the kind SCOPE only."
#guard triggersOf (request (withTriggers "{\"SCOPE\": {\"a\": {\"weak\": false}}}") "null"
    "null") =
  .error ("The field \"lexicon.base.trigger.SCOPE.a.weak\" must be true: a form that is not " ++
          "weak has no such field.")
#guard (triggersOf (request (withTriggers "{\"SCOPE\": {\"a\": {\"weak\": 1}}}") "null"
    "null")).isOk = false
-- A form of the kind `NEGC` is a negation, or it is a correction form. Only a form of this
-- kind has the property, and a negation does not have the field.
#guard (decode (request (withTriggers
    "{\"NEGC\": {\"but\": {\"correction\": true}, \"not\": {}, \";\": {\"correction\": true}}}")
    "null" "null")).map (fun lexicon =>
      (lexicon.triggers.filter (·.correction)).map (·.text)) = .ok [";", "but"]
#guard triggersOf (request (withTriggers "{\"CONN\": {\"but\": {\"correction\": true}}}")
    "null" "null") =
  .error ("The field \"lexicon.base.trigger.CONN.but.correction\" is for a form of the kind " ++
          "NEGC only.")
#guard triggersOf (request (withTriggers "{\"NEGC\": {\"not\": {\"correction\": false}}}")
    "null" "null") =
  .error ("The field \"lexicon.base.trigger.NEGC.not.correction\" must be true: a negation " ++
          "has no such field.")
-- A form of the kind `RANGE` is a start form, or it is an end form. Only a form of this
-- kind has the property, and a start form does not have the field.
#guard (decode (request (withTriggers "{\"RANGE\": {\"from\": {}, \"to\": {\"end\": true}}}")
    "null" "null")).map (fun lexicon =>
      (lexicon.triggers.filter (·.closing)).map (·.text)) = .ok ["to"]
#guard triggersOf (request (withTriggers "{\"NEGC\": {\"but\": {\"end\": true}}}")
    "null" "null") =
  .error ("The field \"lexicon.base.trigger.NEGC.but.end\" is for a form of the kinds CMP " ++
          "and RANGE only.")
-- A form of the kind `CMP` is a comparative, or it is an end form.
#guard (decode (request (withTriggers "{\"CMP\": {\"more\": {}, \"than\": {\"end\": true}}}")
    "null" "null")).map (fun lexicon =>
      (lexicon.triggers.filter (·.closing)).map (·.text)) = .ok ["than"]
#guard triggersOf (request (withTriggers "{\"CMP\": {\"more\": {\"end\": false}}}")
    "null" "null") =
  .error ("The field \"lexicon.base.trigger.CMP.more.end\" must be true: a comparative has " ++
          "no such field.")
#guard triggersOf (request (withTriggers "{\"RANGE\": {\"from\": {\"end\": false}}}")
    "null" "null") =
  .error ("The field \"lexicon.base.trigger.RANGE.from.end\" must be true: a start form " ++
          "has no such field.")
-- The JSON form of the triggers has each property of a form again.
#guard (decode (request (withTriggers ("{\"RANGE\": {\"from\": {}, \"to\": {\"end\": true}}, " ++
    "\"NEGC\": {\"but\": {\"correction\": true}}}")) "null" "null")).map
    (fun lexicon => (triggersJson lexicon.triggers).compress) =
  .ok "{\"NEGC\":{\"but\":{\"correction\":true}},\"RANGE\":{\"from\":{},\"to\":{\"end\":true}}}"
-- A request can have the document `triggers`, after the base document.
#guard (decode ("{\"lexicon\": {\"base\": " ++ withTriggers "{\"REF\": {\"it\": {}}}" ++
    ", \"triggers\": " ++ withTriggers "{\"REF\": {\"it\": {\"narrow\": [\"PRON\"]}}}" ++
    ", \"house\": " ++ withTriggers "{\"REF\": {\"she\": {}}}" ++ "}}")).map
    (·.triggers.map fun trigger => (trigger.text, trigger.isNarrow)) =
  .ok [("it", true), ("she", false)]

end BarocoTest.Lexicon.Lex
