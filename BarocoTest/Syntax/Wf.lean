import Baroco.Syntax.Wf
import Baroco.Wire.Conllu

/-!
# Tests for `Baroco.Syntax.Wf`
-/

namespace BarocoTest.Syntax.Wf

open Baroco.Source
open Baroco.Report
open Baroco.Syntax
open Baroco.Wire

/-- A row of a file with the columns ID, FORM, UPOS, HEAD, DEPREL and MISC. The lemma is the
form, and the word has no feature. -/
def line (id form upos head deprel : String) (misc : String := "_") : String :=
  "\t".intercalate [id, form, form, upos, "_", "_", head, deprel, "_", misc]

/-- The lines of a file, with a line end after each. An empty line ends a sentence. -/
def file (lines : List String) : String := "\n".intercalate lines

/-- The validation of the annotation `rows` for the first block of the text `text`, by the
reader `b1`. -/
def check (text rows : String) : Validation :=
  match (segment text.toList).head?, readConllu rows with
  | some block, .ok sentences => validate block "b1" sentences
  | _, _ => { findings := [], rows := none }

/-- The check, the first word and the word after the last word of each finding. -/
def places (result : Validation) : List (String × Option (Nat × Nat)) :=
  result.findings.map fun finding =>
    (finding.check, finding.place.map fun place => (place.span.start, place.span.stop))

/-- The messages of the findings. -/
def messages (result : Validation) : List String := result.findings.map (·.message)

/-- A correct annotation of `It follows. So what?` -/
def good : String :=
  file [line "1" "It" "PRON" "2" "nsubj", line "2" "follows" "VERB" "0" "root",
        line "3" "." "PUNCT" "2" "punct", "",
        line "1" "So" "ADV" "2" "advmod", line "2" "what" "PRON" "0" "root",
        line "3" "?" "PUNCT" "2" "punct"]

/-! ## An annotation with no error -/

#guard (check "It follows. So what?" good).findings = []
#guard ((check "It follows. So what?" good).rows.map fun rows =>
    rows.map fun row => (row.word, row.sentence, row.head)) =
  some [(0, 0, some 1), (1, 0, none), (2, 0, some 1), (3, 1, some 4), (4, 1, none),
        (5, 1, some 4)]
-- A block with no word has an annotation with no row.
#guard (check "`code`" "").findings = [] && (check "`code`" "").rows = some []

/-! ## SYN-ECHO and SYN-COVER: the rows are the words of the paragraph -/

-- A form that is not the form of its word.
#guard places (check "It follows." (file [line "1" "It" "PRON" "2" "nsubj",
    line "2" "follow" "VERB" "0" "root", line "3" "." "PUNCT" "2" "punct"])) =
  [("SYN-ECHO", some (1, 2))]
#guard messages (check "It follows." (file [line "1" "It" "PRON" "2" "nsubj",
    line "2" "follow" "VERB" "0" "root", line "3" "." "PUNCT" "2" "punct"])) =
  ["The row of this word has the form \"follow\", and the word is \"follows\". A row has the " ++
   "form of its word, character for character."]
-- A word with no row, and a row of no word.
#guard places (check "It follows." (file [line "1" "It" "PRON" "2" "nsubj",
    line "2" "follows" "VERB" "0" "root"])) = [("SYN-COVER", some (2, 3))]
#guard messages (check "It follows." (file [line "1" "It" "PRON" "2" "nsubj",
    line "2" "follows" "VERB" "0" "root"])) =
  ["This word has no row. The rows cover each word of the paragraph, in order, once."]
#guard places (check "It follows." (file [line "1" "It" "PRON" "3" "nsubj",
    line "2" "really" "ADV" "3" "advmod", line "3" "follows" "VERB" "0" "root",
    line "4" "." "PUNCT" "3" "punct"])) = [("SYN-COVER", some (1, 2))]
#guard messages (check "It follows." (file [line "1" "It" "PRON" "3" "nsubj",
    line "2" "really" "ADV" "3" "advmod", line "3" "follows" "VERB" "0" "root",
    line "4" "." "PUNCT" "3" "punct"])) =
  ["A row with the form \"really\" is before this word, and the paragraph has no such word " ++
   "there. The rows cover each word of the paragraph, in order, once."]
-- A row after the last word: the finding is at the last word.
#guard places (check "It follows" (file [line "1" "It" "PRON" "2" "nsubj",
    line "2" "follows" "VERB" "0" "root", line "3" "." "PUNCT" "2" "punct"])) =
  [("SYN-COVER", some (1, 2))]
#guard messages (check "It follows" (file [line "1" "It" "PRON" "2" "nsubj",
    line "2" "follows" "VERB" "0" "root", line "3" "." "PUNCT" "2" "punct"])) =
  ["A row with the form \".\" is after the last word of the paragraph. The rows cover each " ++
   "word of the paragraph, in order, once."]
-- An annotation with no row.
#guard places (check "It follows." "") =
  [("SYN-COVER", some (0, 1)), ("SYN-COVER", some (1, 2)), ("SYN-COVER", some (2, 3))]
-- With such a fault, the annotation has no typed rows, and the later checks do not run: the
-- rows have no sure place.
#guard (check "It follows." (file [line "1" "It" "NN" "1" "subject"])).rows = none
#guard (places (check "It follows." (file [line "1" "It" "NN" "1" "subject"]))).map (·.1) =
  ["SYN-COVER", "SYN-COVER"]

/-- A finding of these checks is an error of the reader, with a repair. -/
def first (result : Validation) : Option Finding := result.findings.head?

#guard (first (check "It follows." "")).map (fun finding =>
    (finding.severity, finding.readers, finding.place.map (·.para.toString))) =
  some (.error, ["b1"], some "p01")
#guard ((first (check "It follows." "")).map (·.repairs.length)) = some 1

/-! ## SYN-ROOT: each sentence has one root -/

-- No root: the finding is at the words of the sentence.
#guard places (check "It follows. So what?" (file [line "1" "It" "PRON" "2" "nsubj",
    line "2" "follows" "VERB" "1" "dep", line "3" "." "PUNCT" "2" "punct", "",
    line "1" "So" "ADV" "2" "advmod", line "2" "what" "PRON" "0" "root",
    line "3" "?" "PUNCT" "2" "punct"])) = [("SYN-ROOT", some (0, 3)), ("SYN-CYCLE", some (0, 1))]
-- More than one root: the finding is at each root after the first.
#guard places (check "It follows." (file [line "1" "It" "PRON" "0" "root",
    line "2" "follows" "VERB" "0" "root", line "3" "." "PUNCT" "0" "root"])) =
  [("SYN-ROOT", some (1, 2)), ("SYN-ROOT", some (2, 3))]
#guard (messages (check "It follows." (file [line "1" "It" "PRON" "0" "root",
    line "2" "follows" "VERB" "0" "root", line "3" "." "PUNCT" "2" "punct"]))) =
  ["This word and the word \"It\" before it have the head 0. A sentence has one root."]
#guard (messages (check "It follows." (file [line "1" "It" "PRON" "2" "nsubj",
    line "2" "follows" "VERB" "3" "dep", line "3" "." "PUNCT" "2" "punct"]))).take 1 =
  ["This sentence has no root. One row of a sentence has the head 0."]

/-! ## SYN-CYCLE: the heads of a sentence make a tree -/

-- A head that is no row of the sentence, in the first sentence and in a later sentence.
#guard places (check "It follows." (file [line "1" "It" "PRON" "7" "nsubj",
    line "2" "follows" "VERB" "0" "root", line "3" "." "PUNCT" "2" "punct"])) =
  [("SYN-CYCLE", some (0, 1))]
#guard messages (check "It follows." (file [line "1" "It" "PRON" "7" "nsubj",
    line "2" "follows" "VERB" "0" "root", line "3" "." "PUNCT" "2" "punct"])) =
  ["The head of this word is the id 7, and its sentence has the ids 1 to 3."]
#guard places (check "It follows. So what?" (file [line "1" "It" "PRON" "2" "nsubj",
    line "2" "follows" "VERB" "0" "root", line "3" "." "PUNCT" "2" "punct", "",
    line "1" "So" "ADV" "4" "advmod", line "2" "what" "PRON" "0" "root",
    line "3" "?" "PUNCT" "2" "punct"])) = [("SYN-CYCLE", some (3, 4))]
-- A word that is its own head.
#guard messages (check "It follows." (file [line "1" "It" "PRON" "1" "nsubj",
    line "2" "follows" "VERB" "0" "root", line "3" "." "PUNCT" "2" "punct"])) =
  ["The head of this word is the word itself."]
-- A cycle of two words and a cycle of three words: one finding for each cycle, at its first
-- word. A word that leads to a cycle is not in the cycle.
#guard places (check "a b c d e f" (file [line "1" "a" "X" "2" "dep", line "2" "b" "X" "1" "dep",
    line "3" "c" "X" "0" "root", line "4" "d" "X" "5" "dep", line "5" "e" "X" "6" "dep",
    line "6" "f" "X" "4" "dep"])) = [("SYN-CYCLE", some (0, 1)), ("SYN-CYCLE", some (3, 4))]
#guard messages (check "a b c d" (file [line "1" "a" "X" "2" "dep", line "2" "b" "X" "1" "dep",
    line "3" "c" "X" "0" "root", line "4" "d" "X" "1" "dep"])) =
  ["This word is in a cycle of heads: \"a\", \"b\". The heads of a sentence make a tree " ++
   "with one root."]
-- The head of an alternative is a row of the sentence too, and not the word itself.
#guard messages (check "It follows." (file [line "1" "It" "PRON" "2" "nsubj" "Alt=9:obj:live",
    line "2" "follows" "VERB" "0" "root" "Alt=2:dep:remote", line "3" "." "PUNCT" "2" "punct"])) =
  ["The head of an alternative of this word is the id 9, and its sentence has the ids 1 to 3.",
   "The head of an alternative of this word is the word itself."]
#guard (check "It follows." (file [line "1" "It" "PRON" "2" "nsubj" "Alt=0:root:remote",
    line "2" "follows" "VERB" "0" "root" "Alt=1:dep:live", line "3" "." "PUNCT" "2" "punct"])).findings =
  []

/-! ## SYN-LABEL: the labels are in the closed lists -/

#guard places (check "It follows." (file [line "1" "It" "NN" "2" "nsubj",
    line "2" "follows" "VERB" "0" "predicate", line "3" "." "PUNCT" "2" "punct" "Alt=1:x:live"])) =
  [("SYN-LABEL", some (0, 1)), ("SYN-LABEL", some (1, 2)), ("SYN-LABEL", some (2, 3))]
#guard messages (check "It follows." (file [line "1" "It" "NN" "2" "nsubj",
    line "2" "follows" "VERB" "0" "predicate", line "3" "." "PUNCT" "2" "punct" "Alt=1:x:live"])) =
  ["The part of speech \"NN\" is not one of the 17 tags of Universal Dependencies: ADJ, ADP, " ++
   "ADV, AUX, CCONJ, DET, INTJ, NOUN, NUM, PART, PRON, PROPN, PUNCT, SCONJ, SYM, VERB, X.",
   "The relation \"predicate\" is not a relation of Universal Dependencies. Use a universal " ++
   "relation such as nsubj, obj or obl, or a subtype of English such as nsubj:pass.",
   "The relation \"x\" of an alternative is not a relation of Universal Dependencies. Use a " ++
   "universal relation such as nsubj, obj or obl, or a subtype of English such as nsubj:pass."]
#guard (check "It follows." (file [line "1" "It" "NN" "2" "nsubj",
    line "2" "follows" "VERB" "0" "root", line "3" "." "PUNCT" "2" "punct"])).rows = none

-- A subtype that is not in the list is a note, and the annotation has its typed rows.
#guard ((check "It follows." (file [line "1" "It" "PRON" "2" "nsubj:outer",
    line "2" "follows" "VERB" "0" "root", line "3" "." "PUNCT" "2" "punct:end"])).findings.map
    fun finding => (finding.check, finding.severity, finding.message)) =
  [("SYN-LABEL", .note, "The subtype \"end\" of the relation \"punct\" is not in the list of " ++
    "subtypes. The checks read the relation as \"punct\".")]
#guard ((check "It follows." (file [line "1" "It" "PRON" "2" "nsubj",
    line "2" "follows" "VERB" "0" "root", line "3" "." "PUNCT" "2" "punct:end"])).rows.map
    fun rows => rows.map (·.relation)) = some [.nsubj, .root, .punct]

/-! ## The order of the findings -/

-- The findings are in the order of the checks, and then in the order of the words.
#guard (places (check "a b c d" (file [line "1" "a" "NN" "9" "dep", line "2" "b" "X" "0" "root",
    line "3" "c" "X" "0" "root", line "4" "d" "X" "3" "relation"]))).map (·.1) =
  ["SYN-ROOT", "SYN-CYCLE", "SYN-LABEL", "SYN-LABEL"]

/-! ## The kernel evaluates the validation -/

example : ((validate { id := ⟨1⟩, start := 0, stop := 2, text := "It".toList } "b1"
    [{ rows := [{ line := 1, id := 1, form := "It", lemma := "it", upos := "PRON", features := [],
                  head := 0, deprel := "root", alts := [] }], ranges := [] }]).rows.map
    fun rows => rows.map (·.upos)) = some [.pron] := by
  decide +kernel

end BarocoTest.Syntax.Wf
