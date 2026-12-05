import Baroco.Command.SyntaxParse
import BarocoTest.Command.SyntaxPut

/-!
# Tests for the subcommand `syntax_parse`

The golden tests in `fixtures/golden/syntax_parse` compare whole responses.
These tests look at single fields.
-/

namespace BarocoTest.Command.SyntaxParse

open Lean (Json)
open Baroco
open Baroco.Source
open BarocoTest.Command.SyntaxPut (essay line fin first lexicon field lines found)

/-- The response to a request of `syntax_parse` for the paragraph `para` of the text `text`
and the reader `reader`. `parsed` is the output of a parser, for the second call. -/
def parse (para : String) (parsed : Option String := none) (reader : String := "parser")
    (text : String := essay) : Json :=
  let parts := layout text.toList
  let common : List (String × Json) :=
    [("schema", "baroco/0.1"), ("para", para), ("reader", reader), ("source", text),
     ("blocks", Wire.encodeBlocks text.toList parts (Wire.lastId parts)),
     ("log", Json.arr #[]), ("lexicon", lexicon), ("syntax", Json.mkObj [])]
  let request := Json.mkObj <|
    common ++ (parsed.map fun output => ("parsed", (output : Json))).toList
  (Json.parse (Wire.respond Command.syntaxParse request.compress).stdout).toOption.getD .null

/-- The code of the rejection of a response. -/
def code (response : Json) : Option String :=
  ((response.getObjVal? "error").toOption.bind fun error =>
    (error.getObjValAs? String "code").toOption)

/-- A text field of a response. -/
def text (response : Json) (name : String) : Option String :=
  (response.getObjValAs? String name).toOption

/-- A text field of the annotation of a response. -/
def stored (response : Json) (name : String) : Option String :=
  (response.getObjVal? "annotation" >>= (·.getObjValAs? String name)).toOption

/-- The message of the rejection of a response. -/
def message (response : Json) : Option String :=
  ((response.getObjVal? "error").toOption.bind fun error =>
    (error.getObjValAs? String "message").toOption)

/-- A row with an id and a form only, as a parser gets it. -/
def blank (id form : String) : String := s!"{id}\t{form}\t_\t_\t_\t_\t_\t_\t_\t_\n"

/-! ## The first call: the words for a parser -/

-- The response has a row for each word of each provisional sentence, and a blank line
-- between two sentences.
#guard text (parse "p01") "parse" = some
  (blank "1" "It" ++ blank "2" "follows" ++ blank "3" "." ++ "\n" ++
   blank "1" "So" ++ blank "2" "what" ++ blank "3" "?")
#guard field (parse "p01") "sentences" = some "2" && field (parse "p01") "rows" = some "6"
#guard lines (parse "p01") =
  ["The words of p01 for a parser: 2 sentences, 6 rows. Run the parser on the text of the " ++
   "field \"parse\", and give its output in the field \"parsed\"."]
#guard field (parse "p02" none "ud-1") "reader" = some "\"ud-1\""
-- A paragraph with no word has no annotation, and the name of a reader has its form.
#guard code (parse "p02" none "parser" "It follows.\n\n`x`") = some "no-words"
#guard code (parse "p01" none "The Parser") = some "bad-request"
#guard code (parse "p09") = some "unknown-paragraph"

/-! ## The second call: the rows of the parser -/

/-- The output of a parser for the first paragraph: the rows of a correct annotation, with
a comment, a value in the column XPOS, a value in the column MISC, and forms in lower
case. -/
def output : String :=
  "\n".intercalate
    ["# sent_id = 1",
     "1\tit\tit\tPRON\tPRP\t_\t2\tnsubj\t_\tSpaceAfter=No",
     line "2" "follows" "VERB" "0" "root" fin, line "3" "." "PUNCT" "2" "punct", "",
     line "1" "so" "ADV" "2" "advmod", line "2" "what" "PRON" "0" "root",
     line "3" "?" "PUNCT" "2" "punct", ""]

-- The rows of the parser are an annotation of the paragraph by the reader: the response is
-- that of `syntax_put`.
#guard field (parse "p01" (some output)) "accepted" = some "true"
#guard (lines (parse "p01" (some output))).head? =
  some "Accepted the annotation of p01 by the reader parser: 2 sentences, 6 rows."
-- The annotation for the workspace has the forms of the words, and no column of the parser
-- that the checks do not read.
#guard stored (parse "p01" (some output)) "conllu" = some
  ("1\tIt\tit\tPRON\t_\t_\t2\tnsubj\t_\t_\n" ++ line "2" "follows" "VERB" "0" "root" fin ++ "\n" ++
   line "3" "." "PUNCT" "2" "punct" ++ "\n\n" ++
   "1\tSo\tso\tADV\t_\t_\t2\tadvmod\t_\t_\n" ++ line "2" "what" "PRON" "0" "root" ++ "\n" ++
   line "3" "?" "PUNCT" "2" "punct" ++ "\n")
#guard stored (parse "p01" (some output)) "reader" = some "parser"
-- The checks of an annotation read the rows of the parser: a finite verb with no feature
-- has a warning, and a row with a head that is no row is an error.
#guard (found (parse "p01" (some (first "_")))).map (·.2.1) = [some "SYN-FEAT"]
#guard field (parse "p01" (some ((first).replace "\t2\tnsubj" "\t9\tnsubj"))) "accepted" =
  some "false"

-- An output with other sentences or other rows than the paragraph is rejected.
#guard code (parse "p01" (some (first.replace "\n\n" "\n"))) = some "bad-conllu"
#guard message (parse "p01" (some ("\n".intercalate
    [line "1" "It" "PRON" "2" "nsubj", line "2" "follows" "VERB" "0" "root" fin,
     line "3" "." "PUNCT" "2" "punct", ""]))) =
  some ("The output of the parser has 1 sentence, with the numbers of rows 3. The paragraph " ++
        "has 2 sentences, with the numbers of words 3, 3. A parser must keep the sentences " ++
        "and the words that it gets.")
#guard code (parse "p01" (some "")) = some "parser-output"
-- An output that is not CoNLL-U text is rejected, and the message names the field.
#guard ((message (parse "p01" (some "It follows."))).map fun text =>
    text.startsWith "The field \"parsed\" is not correct CoNLL-U text.") = some true

end BarocoTest.Command.SyntaxParse
