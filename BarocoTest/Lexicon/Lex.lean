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

/-! ## Documents that do not have the form -/

#guard decode (request "{\"cls\": {}}" "null" "null") =
  .error "The value at \"lexicon.base\" has no field \"schema\"."
#guard decode (request "{\"schema\": \"baroco/0.0\", \"cls\": {}}" "null" "null") =
  .error "The field \"lexicon.base.schema\" must be \"baroco/0.1\"."
#guard decode (request (document "\"Stock\": []") "null" "null") =
  .error ("The field \"lexicon.base.cls\" has the class name \"Stock\". A class name must " ++
          "be lower-case words with hyphens between them, such as \"grand-noun\".")
#guard decode (request (document "\"stock\": [\"Delve\"]") "null" "null") =
  .error ("The field \"lexicon.base.cls.stock[0]\" must be a form in lower case with no space, " ++
          "or a lemma and a part of speech such as \"leverage/VERB\".")
#guard decode (request (document "\"stock\": [\"\"]") "null" "null") =
  .error ("The field \"lexicon.base.cls.stock[0]\" must be a form in lower case with no space, " ++
          "or a lemma and a part of speech such as \"leverage/VERB\".")
#guard decode (request (document "\"stock\": [\"in fact\"]") "null" "null") =
  .error ("The field \"lexicon.base.cls.stock[0]\" must be a form in lower case with no space, " ++
          "or a lemma and a part of speech such as \"leverage/VERB\".")
#guard decode (request (document "\"stock\": [\"leverage/verb\"]") "null" "null") =
  .error ("The field \"lexicon.base.cls.stock[0]\" must be a form in lower case with no space, " ++
          "or a lemma and a part of speech such as \"leverage/VERB\".")
#guard decode (request (document "\"stock\": [\"a/b/c\"]") "null" "null") =
  .error ("The field \"lexicon.base.cls.stock[0]\" must be a form in lower case with no space, " ++
          "or a lemma and a part of speech such as \"leverage/VERB\".")
#guard decode (request (document "\"stock\": [[\"alone\"]]") "null" "null") =
  .error "The field \"lexicon.base.cls.stock[0]\" must be a list of two forms or more."
#guard decode (request (document "\"stock\": [[\"it\", \"Is\"]]") "null" "null") =
  .error ("The field \"lexicon.base.cls.stock[0][1]\" must be a form in lower case with no " ++
          "space and no \"/\".")
#guard decode (request (document "\"stock\": \"delve\"") "null" "null") =
  .error "The field \"lexicon.base.cls.stock\" must be a list."
#guard decode (request (document "") (document "\"hype\": [3]") "null") =
  .error "The field \"lexicon.house.cls.hype[0]\" must be a string."
#guard decode (request "{\"schema\": \"baroco/0.1\", \"cls\": {}, \"classes\": {}}" "null" "null") =
  .error ("The value at \"lexicon.base\" has the unknown field \"classes\". " ++
          "Its fields are: \"schema\", \"cls\".")

end BarocoTest.Lexicon.Lex
