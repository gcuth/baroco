import Baroco.Command.SyntaxPut
import Baroco.Wire.Cli

/-!
# Tests for the subcommand `syntax_put`

The golden tests in `fixtures/golden/syntax_put` compare whole responses. These
tests look at single fields.
-/

namespace BarocoTest.Command.SyntaxPut

open Lean (Json)
open Baroco
open Baroco.Source

/-- The text of the document of the tests: two paragraphs. -/
def essay : String := "It follows. So what?\n\nIt does not follow."

/-- A row of a file with the columns ID, FORM, UPOS, HEAD, DEPREL and FEATS. The lemma is the
form. -/
def line (id form upos head deprel : String) (feats : String := "_") : String :=
  "\t".intercalate [id, form, form, upos, "_", feats, head, deprel, "_", "_"]

/-- The features of a finite verb in the present tense. -/
def fin : String := "Mood=Ind|Tense=Pres|VerbForm=Fin"

/-- The annotation of the first paragraph, where the verb has the features `feats`. -/
def first (feats : String := fin) : String :=
  "\n".intercalate
    [line "1" "It" "PRON" "2" "nsubj", line "2" "follows" "VERB" "0" "root" feats,
     line "3" "." "PUNCT" "2" "punct", "",
     line "1" "So" "ADV" "2" "advmod", line "2" "what" "PRON" "0" "root",
     line "3" "?" "PUNCT" "2" "punct", ""]

/-- The lexicon of the tests: a base document with three triggers, of which `that` is
narrow. -/
def lexicon : Json :=
  (Json.parse <|
    "{\"base\": {\"schema\": \"baroco/0.1\", \"cls\": {}, \"trigger\": {" ++
    "\"REF\": {\"it\": {}, \"that\": {\"narrow\": [\"PRON\", \"DET\"]}}, " ++
    "\"CONN\": {\"so\": {\"types\": [\"inference\"]}}}}}").toOption.getD .null

/-- The response to the request for the annotation `conllu` of the paragraph `para` of the
text `text` by the reader `reader`, with the findings log `log`. `stored` are the annotations
that the workspace has: the name of a reader, a paragraph and a text. -/
def put (para reader conllu : String) (log : List Json := []) (text : String := essay)
    (stored : List (String × String × String) := []) : Json :=
  let parts := layout text.toList
  let request := Json.mkObj
    [("schema", "baroco/0.1"), ("para", para), ("reader", reader), ("conllu", conllu),
     ("source", text), ("blocks", Wire.encodeBlocks text.toList parts (Wire.lastId parts)),
     ("log", Json.arr log.toArray), ("lexicon", lexicon),
     ("syntax", Json.mkObj <| stored.map fun (name, place, rows) =>
        (name, Json.mkObj [(place, (rows : Json))]))]
  (Json.parse (Wire.respond Command.syntaxPut request.compress).stdout).toOption.getD .null

/-- A field of a response, as compact JSON. -/
def field (response : Json) (name : String) : Option String :=
  (response.getObjVal? name).toOption.map (·.compress)

/-- The lines of the text of a response. -/
def lines (response : Json) : List String :=
  ((response.getObjValAs? String "text").toOption.getD "").splitOn "\n"

/-- The items of a field of a response that is a list. -/
def items (response : Json) (name : String) : List Json :=
  ((response.getObjVal? name >>= (·.getArr?)).toOption.getD #[]).toList

/-- The id, the check and the status of each finding of a response. -/
def found (response : Json) : List (Option String × Option String × Option String) :=
  (items response "findings").map fun item =>
    ((item.getObjValAs? String "id").toOption, (item.getObjValAs? String "check").toOption,
     (item.getObjValAs? String "status").toOption)

/-- The code and the message of a rejection. -/
def rejection (response : Json) : Option (String × String) :=
  (response.getObjVal? "error").toOption.bind fun error =>
    match error.getObjValAs? String "code", error.getObjValAs? String "message" with
    | .ok code, .ok message => some (code, message)
    | _, _ => none

/-! ## An accepted annotation -/

#guard field (put "p01" "s1" (first)) "accepted" = some "true"
#guard field (put "p01" "s1" (first)) "para" = some "\"p01\""
#guard field (put "p01" "s1" (first)) "reader" = some "\"s1\""
#guard field (put "p01" "s1" (first)) "sentences" = some "2"
#guard field (put "p01" "s1" (first)) "rows" = some "6"
#guard field (put "p01" "s1" (first)) "findings" = some "[]"
#guard field (put "p01" "s1" (first)) "findings_total" = some "0"
#guard field (put "p01" "s1" (first)) "append" = some "[]"
#guard lines (put "p01" "s1" (first)) =
  ["Accepted the annotation of p01 by the reader s1: 2 sentences, 6 rows.", "Syntax: 0 findings.",
   "Obligations that the annotation adds: 1 (UNIT 1).",
   "O:p01:UNIT:1 [1, 2) What does the clause with the head \"follows\" say, with what " ++
   "force, and who says it?"]

-- The response has the text of the annotation for the file of the workspace: each line ends
-- with a line feed, and the text has no blank line at its end.
#guard ((put "p01" "s1" (first)).getObjVal? "annotation").toOption ==
  some (Json.mkObj [("reader", "s1"), ("para", "p01"), ("conllu", first)])
#guard ((put "p01" "s1" ("# a comment\r\n" ++ (first).replace "\n" "\r\n" ++ "\r\n\r\n")).getObjVal?
    "annotation" >>= (·.getObjValAs? String "conllu")).toOption = some ("# a comment\n" ++ first)

-- A paragraph of one sentence.
#guard lines (put "p02" "parser" ("\n".intercalate
    [line "1" "It" "PRON" "4" "nsubj", line "2" "does" "AUX" "4" "aux" fin,
     line "3" "not" "PART" "4" "advmod", line "4" "follow" "VERB" "0" "root" "VerbForm=Inf",
     line "5" "." "PUNCT" "4" "punct"])) =
  ["Accepted the annotation of p02 by the reader parser: 1 sentence, 5 rows.",
   "Syntax: 0 findings.",
   "Obligations that the annotation adds: 1 (UNIT 1).",
   "O:p02:UNIT:3 [3, 4) What does the clause with the head \"follow\" say, with what " ++
   "force, and who says it?"]

/-! ## The warnings and the notes of an accepted annotation -/

/-- The response for the annotation of the first paragraph where the verb has no feature. -/
def warned (log : List Json := []) : Json := put "p01" "s1" (first "_") log

-- A warning is a finding of the log: it has an id, and its record goes to the log.
#guard field (warned) "accepted" = some "true"
#guard found (warned) = [(some "F-0001", some "SYN-FEAT", some "open")]
#guard field (warned) "findings_total" = some "1"
#guard (items (warned) "append").map (·.compress) = (items (warned) "findings").map (·.compress)
#guard ((items (warned) "findings").map fun item => (item.getObjVal? "readers").toOption.map
    (·.compress)) = [some "[\"s1\"]"]
#guard (lines (warned)).take 3 =
  ["Accepted the annotation of p01 by the reader s1: 2 sentences, 6 rows.", "Syntax: 1 finding.",
   "F-0001 SYN-FEAT warn p01 [1, 2) \"follows\": The row of this verb has no feature " ++
   "VerbForm. The values of this feature are Fin, Inf, Part and Ger. Readers: s1."]
#guard (field (warned) "annotation").isSome

-- The same annotation again: the finding keeps its id, and the log gets no record.
#guard found (warned (items (warned) "append")) = [(some "F-0001", some "SYN-FEAT", some "open")]
#guard field (warned (items (warned) "append")) "append" = some "[]"

/-- A decision of the owner about the first finding. -/
def waived : Json :=
  Json.mkObj [("finding", "F-0001"), ("status", "waived"), ("blame", "text"), ("reason", "r")]

-- A finding has the status of its last decision.
#guard found (warned (items (warned) "append" ++ [waived])) =
  [(some "F-0001", some "SYN-FEAT", some "waived")]
#guard ((lines (warned (items (warned) "append" ++ [waived]))).drop 1).take 2 =
  ["Syntax: 1 finding; 0 open.",
   "F-0001 SYN-FEAT warn p01 [1, 2) \"follows\": The row of this verb has no feature " ++
   "VerbForm. The values of this feature are Fin, Inf, Part and Ger. Readers: s1. [waived]"]

-- A new finding gets the next id of the log.
#guard found (warned [Json.mkObj [("id", "F-0007"), ("key", "0123456789abcdef")]]) =
  [(some "F-0008", some "SYN-FEAT", some "open")]

-- The annotation of another reader gives another finding.
#guard (found (put "p01" "s2" (first "_") (items (warned) "append"))).map (·.1) = [some "F-0002"]

/-! ## The obligations that an accepted annotation adds -/

/-- The ids of the obligations of a response. -/
def added (response : Json) : List String :=
  (items response "obligations").filterMap fun item => (item.getObjValAs? String "id").toOption

-- The head of a clause raises a unit. The response has the record of each obligation that
-- the paragraph has with the annotation and does not have with no annotation.
#guard added (put "p01" "s1" (first)) = ["O:p01:UNIT:1"]
#guard field (put "p01" "s1" (first)) "in_force" = some "[{\"para\":\"p01\",\"reader\":\"s1\"}]"
#guard ((items (put "p01" "s1" (first)) "obligations").map (·.compress)) =
  ["{\"answer_type\":\"units\",\"id\":\"O:p01:UNIT:1\",\"kind\":\"UNIT\",\"para\":\"p01\"," ++
   "\"question\":\"What does the clause with the head \\\"follows\\\" say, with what force, " ++
   "and who says it?\",\"source\":\"clause\",\"span\":[1,2]}"]

/-- The annotation of `We know that it holds.` where `that` has the part of speech `upos`. -/
def known (upos : String) : String :=
  "\n".intercalate
    [line "1" "We" "PRON" "2" "nsubj", line "2" "know" "VERB" "0" "root" fin,
     line "3" "that" upos "5" "mark", line "4" "it" "PRON" "5" "nsubj",
     line "5" "holds" "VERB" "2" "ccomp" fin, line "6" "." "PUNCT" "2" "punct", ""]

-- A narrow form raises an obligation with one of its parts of speech.
#guard added (put "p01" "s1" (known "SCONJ") [] "We know that it holds.") =
  ["O:p01:UNIT:1", "O:p01:UNIT:4"]
#guard added (put "p01" "s1" (known "PRON") [] "We know that it holds.") =
  ["O:p01:UNIT:1", "O:p01:REF:2", "O:p01:UNIT:4"]
#guard (lines (put "p01" "s1" (known "PRON") [] "We know that it holds.")).drop 2 =
  ["Obligations that the annotation adds: 3 (UNIT 2, REF 1).",
   "O:p01:UNIT:1 [1, 2) What does the clause with the head \"know\" say, with what force, " ++
   "and who says it?",
   "O:p01:REF:2 [2, 3) What does \"that\" refer to?",
   "O:p01:UNIT:4 [4, 5) What does the clause with the head \"holds\" say, with what force, " ++
   "and who says it?"]

-- A sentence with no clause adds no obligation.
#guard (fun response : Json => (added response, (lines response).drop 2))
    (put "p01" "s1" ("\n".intercalate
      [line "1" "A" "DET" "3" "det", line "2" "fine" "ADJ" "3" "amod",
       line "3" "point" "NOUN" "0" "root", line "4" "." "PUNCT" "3" "punct", ""])
      [] "A fine point.") =
  ([], ["The annotation adds no obligation."])

-- The annotation in force for a paragraph is that of the first reader in the order of the
-- names. An annotation that is not in force adds no obligation.
#guard (fun response : Json => (field response "in_force", added response, (lines response).drop 2))
    (put "p01" "s1" (first) [] essay [("parser", "p01", first)]) =
  (some "[{\"para\":\"p01\",\"reader\":\"parser\"}]", [],
   ["The annotation of the reader parser is in force for p01, so this annotation adds no " ++
    "obligation."])
-- The annotation of a reader with a later name, a stale annotation, an annotation of another
-- paragraph and the earlier annotation of the same reader do not change this.
#guard [[("t1", "p01", first)], [("parser", "p01", known "SCONJ")], [("parser", "p02", first)],
        [("s1", "p01", first "_")]].map (fun stored =>
      added (put "p01" "s1" (first) [] essay stored)) =
  List.replicate 4 ["O:p01:UNIT:1"]

-- A rejected annotation has no obligations.
#guard field (put "p01" "s1" ((first).replace "0\troot" "1\tdep")) "obligations" = none
#guard field (put "p01" "s1" ((first).replace "0\troot" "1\tdep")) "in_force" = none

/-! ## A rejected annotation -/

/-- The response for an annotation of the first paragraph with a form that is not the word,
and with no row for the last word. -/
def refused (log : List Json := []) : Json :=
  put "p01" "s1" ("\n".intercalate
    [line "1" "It" "PRON" "2" "nsubj", line "2" "follow" "VERB" "0" "root" fin,
     line "3" "." "PUNCT" "2" "punct", "",
     line "1" "So" "ADV" "2" "advmod", line "2" "what" "PRON" "0" "root"]) log

#guard field (refused) "accepted" = some "false"
#guard field (refused) "sentences" = some "2" && field (refused) "rows" = some "5"
-- The findings of a rejected annotation have no id, and the log gets no record.
#guard found (refused) =
  [(none, some "SYN-ECHO", some "open"), (none, some "SYN-COVER", some "open")]
#guard field (refused) "findings_total" = some "2"
#guard field (refused) "append" = some "[]"
#guard found (refused (items (warned) "append")) = found (refused)
-- The response has no text for a file.
#guard field (refused) "annotation" = none
#guard lines (refused) =
  ["Rejected the annotation of p01 by the reader s1: 2 errors. Correct the rows and send the " ++
   "annotation again.",
   "SYN-ECHO error p01 [1, 2) \"follows\": The row of this word has the form \"follow\", and " ++
   "the word is \"follows\". A row has the form of its word, character for character.",
   "SYN-COVER error p01 [5, 6) \"?\": This word has no row. The rows cover each word of the " ++
   "paragraph, in order, once."]
-- A finding has its place and its quote.
#guard ((items (refused) "findings").map fun item =>
    ((item.getObjVal? "para").toOption.map (·.compress),
     (item.getObjVal? "span").toOption.map (·.compress),
     (item.getObjVal? "quote").toOption.map (·.compress))) =
  [(some "\"p01\"", some "[1,2]", some "\"follows\""),
   (some "\"p01\"", some "[5,6]", some "\"?\"")]

-- Two sentences with no root: each has a cycle too.
#guard (found (put "p01" "s1" ((first).replace "0\troot" "1\tdep"))).map (·.2.1) =
  [some "SYN-ROOT", some "SYN-ROOT", some "SYN-CYCLE", some "SYN-CYCLE"]
-- An annotation with no row.
#guard (lines (put "p02" "s1" "")).take 1 =
  ["Rejected the annotation of p02 by the reader s1: 5 errors. Correct the rows and send the " ++
   "annotation again."]
-- One error: a tag that is not a part of speech of Universal Dependencies.
#guard (lines (put "p01" "s1" ((first).replace "PRON\t_\t_\t2" "NN\t_\t_\t2"))).take 1 =
  ["Rejected the annotation of p01 by the reader s1: 1 error. Correct the rows and send the " ++
   "annotation again."]

/-- A paragraph of 40 words. -/
def long : String := " ".intercalate (List.replicate 40 "w")

-- A response lists 30 findings at most, and counts all of them.
#guard (items (put "p01" "s1" "" [] long) "findings").length = 30
#guard field (put "p01" "s1" "" [] long) "findings_total" = some "40"
#guard (lines (put "p01" "s1" "" [] long)).length = 32
#guard (lines (put "p01" "s1" "" [] long)).getLast? = some "... and 10 more errors."

/-! ## A text that is not CoNLL-U text -/

#guard rejection (put "p01" "s1" ("1\tIt\tit\n" ++ line "2" "follows" "VERB" "x" "root")) =
  some ("bad-conllu",
    "The field \"conllu\" is not correct CoNLL-U text. Lines with a fault: 2.\n" ++
    "Line 1: The row has 3 columns. A row has 10 columns with a tab between each two of " ++
    "them, and no spaces in their place.\n" ++
    "Line 2: The head \"x\" must be the id of a row of the sentence, or 0 for the root.")

/-- The lines of the message of the rejection of a text of `count` rows with spaces in the
place of tabs. -/
def spaced (count : Nat) : List String :=
  ((rejection (put "p01" "s1" ("\n".intercalate (List.replicate count "1 It it PRON")))).map
    (·.2.splitOn "\n")).getD []

-- A rejection names 10 lines at most, and counts all of them.
#guard (spaced 10).length = 11 && (spaced 11).length = 12 && (spaced 12).length = 12
#guard (spaced 12).head? =
  some "The field \"conllu\" is not correct CoNLL-U text. Lines with a fault: 12."
#guard (spaced 11).getLast? = some "... and 1 more line with a fault."
#guard (spaced 12).getLast? = some "... and 2 more lines with a fault."

/-! ## Other rejections -/

#guard rejection (put "p09" "s1" (first)) =
  some ("unknown-paragraph", "There is no paragraph \"p09\". The paragraphs are: p01, p02.")
#guard rejection (put "one" "s1" (first)) =
  some ("bad-request", "The field \"para\" must be a paragraph id such as \"p01\".")
#guard rejection (put "p01" "Reader 1" (first)) =
  some ("bad-request", "The field \"reader\" must be the name of a reader: lower-case " ++
    "letters, digits and hyphens, with a letter first, such as \"b1\", and not the word \"intent\".")

-- A paragraph with no word has no annotation.
#guard rejection (put "p02" "s1" "" [] "It follows.\n\n`x`") =
  some ("no-words", "The paragraph \"p02\" has no word, so it has no syntax annotation.")

/-- The response to a request with the fields `fields`. -/
def respond (fields : List (String × Json)) : Json :=
  (Json.parse (Wire.respond Command.syntaxPut (Json.mkObj fields).compress).stdout).toOption.getD
    .null

#guard (rejection (respond [("schema", "baroco/0.1"), ("para", "p01"), ("reader", "s1")])).map
    (·.1) = some "bad-request"
#guard rejection (respond [("schema", "baroco/0.1"), ("doc", "essay-0a1b@v001")]) =
  some ("bad-request", "The request has the unknown field \"doc\". The fields of this " ++
    "subcommand are: \"para\", \"reader\", \"conllu\", \"log\", \"lexicon\", \"syntax\", " ++
    "\"source\", \"blocks\".")
-- The request must have the lexicon: its triggers raise the obligations.
#guard (fun response : Json => rejection response)
    (respond [("schema", "baroco/0.1"), ("para", "p01"), ("reader", "s1"), ("conllu", first),
              ("source", essay),
              ("blocks", Wire.encodeBlocks essay.toList (layout essay.toList)
                (Wire.lastId (layout essay.toList)))]) =
  some ("bad-request", "The request has no field \"lexicon\".")

end BarocoTest.Command.SyntaxPut
