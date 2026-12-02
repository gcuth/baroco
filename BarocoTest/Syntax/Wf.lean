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

/-- A row of a file with the columns ID, FORM, UPOS, HEAD, DEPREL, MISC and FEATS. The lemma
is the form. -/
def line (id form upos head deprel : String) (misc : String := "_") (feats : String := "_") :
    String :=
  "\t".intercalate [id, form, form, upos, "_", feats, head, deprel, "_", misc]

/-- The features of a finite verb in the present tense. -/
def fin : String := "Mood=Ind|Tense=Pres|VerbForm=Fin"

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
  file [line "1" "It" "PRON" "2" "nsubj", line "2" "follows" "VERB" "0" "root" (feats := fin),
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
-- A row for a block with no word is a row of no word. The finding has no word to point at:
-- its span is empty.
#guard places (check "`code`" (file [line "1" "x" "X" "0" "root"])) = [("SYN-COVER", some (0, 0))]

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

-- The head 0 and the relation root go together.
#guard places (check "It follows." (file [line "1" "It" "PRON" "2" "nsubj",
    line "2" "follows" "NOUN" "0" "ccomp", line "3" "." "PUNCT" "2" "punct"])) =
  [("SYN-ROOT", some (1, 2))]
#guard messages (check "It follows." (file [line "1" "It" "PRON" "2" "nsubj",
    line "2" "follows" "NOUN" "0" "ccomp", line "3" "." "PUNCT" "2" "punct"])) =
  ["This word has the head 0, and its relation is \"ccomp\". The root of a sentence has the " ++
   "relation root."]
#guard places (check "It follows." (file [line "1" "It" "PRON" "2" "root",
    line "2" "follows" "NOUN" "0" "root", line "3" "." "PUNCT" "2" "punct"])) =
  [("SYN-ROOT", some (0, 1))]
#guard messages (check "It follows." (file [line "1" "It" "PRON" "2" "root",
    line "2" "follows" "NOUN" "0" "root", line "3" "." "PUNCT" "2" "punct"])) =
  ["This word has the relation root, and its head is the id 2. Only the root of a sentence " ++
   "has the relation root, and its head is 0."]
-- The same holds for an alternative.
#guard messages (check "It follows." (file [line "1" "It" "PRON" "2" "nsubj" "Alt=2:root:remote",
    line "2" "follows" "NOUN" "0" "root" "Alt=0:obj:live", line "3" "." "PUNCT" "2" "punct"])) =
  ["An alternative of this word has the relation root, and its head is the id 2. Only the " ++
   "root of a sentence has the relation root, and its head is 0.",
   "An alternative of this word has the head 0, and its relation is \"obj\". The root of a " ++
   "sentence has the relation root."]
-- A sentence with no root, where a row has the relation root: the two findings.
#guard places (check "It follows." (file [line "1" "It" "PRON" "2" "nsubj",
    line "2" "follows" "NOUN" "3" "root", line "3" "." "PUNCT" "2" "punct"])) =
  [("SYN-ROOT", some (0, 3)), ("SYN-ROOT", some (1, 2)), ("SYN-CYCLE", some (1, 2))]
-- A label that is no relation gives its finding of the check of the labels only.
#guard places (check "It follows." (file [line "1" "It" "PRON" "2" "nsubj",
    line "2" "follows" "NOUN" "0" "predicate", line "3" "." "PUNCT" "2" "punct"])) =
  [("SYN-LABEL", some (1, 2))]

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
-- An alternative is one other head for one word: with it in the place of the head of the
-- word, the heads still make a tree with one root.
#guard (check "It follows now." (file [line "1" "It" "PRON" "2" "nsubj",
    line "2" "follows" "VERB" "0" "root" "Alt=0:root:remote" (feats := fin),
    line "3" "now" "ADV" "2" "advmod" "Alt=1:advmod:live", line "4" "." "PUNCT" "2" "punct"])).findings
  = []
-- An alternative that makes a second root, and an alternative that gives the root a head.
#guard (fun result => (places result, messages result))
    (check "It follows." (file [line "1" "It" "PRON" "2" "nsubj" "Alt=0:root:remote",
      line "2" "follows" "VERB" "0" "root" "Alt=1:dep:live" (feats := fin),
      line "3" "." "PUNCT" "2" "punct"])) =
  ([("SYN-ROOT", some (0, 1)), ("SYN-ROOT", some (1, 2))],
   ["With an alternative of this word in the place of its head, the sentence has two roots. " ++
      "An alternative gives one other head to one word.",
    "With an alternative of this word in the place of its head, the sentence has no root. " ++
      "An alternative gives one other head to one word."])
-- An alternative whose head is below the word makes a cycle.
#guard (fun result => (places result, messages result, result.rows.isNone))
    (check "We know it works." (file [line "1" "We" "PRON" "2" "nsubj",
      line "2" "know" "VERB" "0" "root" (feats := fin), line "3" "it" "PRON" "4" "nsubj",
      line "4" "works" "VERB" "2" "ccomp" "Alt=3:dep:live" (feats := fin),
      line "5" "." "PUNCT" "2" "punct"])) =
  ([("SYN-CYCLE", some (3, 4))],
   ["With an alternative of this word in the place of its head, the word is in a cycle of " ++
      "heads: the word with the id 3 is below this word."], true)
-- A head two steps below the word makes a cycle too.
#guard places (check "A b c d." (file [line "1" "A" "X" "0" "root" , line "2" "b" "X" "1" "dep" "Alt=4:dep:live",
    line "3" "c" "X" "2" "dep", line "4" "d" "X" "3" "dep", line "5" "." "PUNCT" "1" "punct"])) =
  [("SYN-CYCLE", some (1, 2))]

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
    line "2" "follows" "VERB" "0" "root" (feats := fin),
    line "3" "." "PUNCT" "2" "punct:end"])).findings.map
    fun finding => (finding.check, finding.severity, finding.message)) =
  [("SYN-LABEL", .note, "The subtype \"end\" of the relation \"punct\" is not in the list of " ++
    "subtypes. The checks read the relation as \"punct\".")]
#guard ((check "It follows." (file [line "1" "It" "PRON" "2" "nsubj",
    line "2" "follows" "VERB" "0" "root", line "3" "." "PUNCT" "2" "punct:end"])).rows.map
    fun rows => rows.map (·.relation)) = some [.nsubj, .root, .punct]

/-! ## SYN-FEAT: the features of a verb -/

/-- The annotation of `It follows.` where the second word has the tag `upos` and the features
`feats`. -/
def verb (feats : String) (upos : String := "VERB") : String :=
  file [line "1" "It" "PRON" "2" "nsubj", line "2" "follows" upos "0" "root" (feats := feats),
        line "3" "." "PUNCT" "2" "punct"]

/-- The check, the severity and the first word of each finding. -/
def kinds (result : Validation) : List (String × Severity × Option Nat) :=
  result.findings.map fun finding =>
    (finding.check, finding.severity, finding.place.map (·.span.start))

#guard (check "It follows." (verb fin)).findings = []
-- A verb with no feature VerbForm, and a finite verb with no tense: a warning for each.
#guard kinds (check "It follows." (verb "_")) = [("SYN-FEAT", .warn, some 1)]
#guard messages (check "It follows." (verb "_")) =
  ["The row of this verb has no feature VerbForm. The values of this feature are Fin, Inf, " ++
   "Part and Ger."]
#guard kinds (check "It follows." (verb "VerbForm=Fin")) = [("SYN-FEAT", .warn, some 1)]
#guard messages (check "It follows." (verb "VerbForm=Fin")) =
  ["The row of this finite verb has no feature Tense. The values of this feature are Past " ++
   "and Pres."]
-- The evidence names the feature.
#guard (check "It follows." (verb "VerbForm=Fin")).findings.map (·.evidence) =
  [[("feature", .text "Tense")]]
-- A verb that is not finite needs no tense, and an imperative has none.
#guard (check "It follows." (verb "VerbForm=Inf")).findings = []
#guard (check "It follows." (verb "Tense=Pres|VerbForm=Part")).findings = []
#guard (check "It follows." (verb "Mood=Imp|VerbForm=Fin")).findings = []
-- An auxiliary has the feature VerbForm too. The check asks no auxiliary for a tense: a
-- modal auxiliary has none.
#guard messages (check "It follows." (verb "_" "AUX")) =
  ["The row of this auxiliary has no feature VerbForm. The values of this feature are Fin, " ++
   "Inf, Part and Ger."]
#guard (check "It follows." (verb "VerbForm=Fin" "AUX")).findings = []
-- The check reads no other part of speech.
#guard (check "It follows." (verb "_" "NOUN")).findings = []
-- A warning is no error: the annotation has its typed rows.
#guard (check "It follows." (verb "_")).rows.isSome

/-! ## SYN-PUNCT: a punctuation mark is the head of no word -/

#guard kinds (check "It follows." (file [line "1" "It" "PRON" "2" "nmod",
    line "2" "follows" "NOUN" "3" "nmod", line "3" "." "PUNCT" "0" "root"])) =
  [("SYN-PUNCT", .warn, some 2)]
#guard messages (check "It follows." (file [line "1" "It" "PRON" "2" "nmod",
    line "2" "follows" "NOUN" "3" "nmod", line "3" "." "PUNCT" "0" "root"])) =
  ["This punctuation mark is the head of the word \"follows\". Only a punctuation mark can " ++
   "have a punctuation mark as its head."]
-- A punctuation mark can be the head of a punctuation mark.
#guard (check "What ? !" (file [line "1" "What" "PRON" "0" "root",
    line "2" "?" "PUNCT" "1" "punct", line "3" "!" "PUNCT" "2" "punct"])).findings = []
#guard (check "? !" (file [line "1" "?" "PUNCT" "0" "root",
    line "2" "!" "PUNCT" "1" "punct"])).findings = []

/-! ## SYN-ESCAPE: the tag X and the relation dep -/

/-- A paragraph of `count` words `w`, and its annotation: each word has the tag `NOUN`, and
the word before it is its head with the relation `nmod`. But the words with the numbers
`tagged` have the tag `X`, and the words with the numbers `attached` have the relation
`dep`. -/
def chain (count : Nat) (tagged attached : List Nat) : String × String :=
  (" ".intercalate (List.replicate count "w"),
   file ((List.range count).map fun number =>
     line (toString (number + 1)) "w" (if tagged.contains number then "X" else "NOUN")
       (toString number)
       (if number == 0 then "root" else if attached.contains number then "dep" else "nmod")))

/-- The message and the first word of each finding of the check `SYN-ESCAPE` for a chain. -/
def escapes (count : Nat) (tagged attached : List Nat) : List (String × Option Nat) :=
  let (text, rows) := chain count tagged attached
  ((check text rows).findings.filter (·.check == "SYN-ESCAPE")).map fun finding =>
    (finding.message, finding.place.map (·.span.start))

-- More than 2 words in 100: 1 word of 50 is not more, and 2 words of 50 are more. The
-- finding is at the first of the words.
#guard escapes 50 [7] [] = []
#guard escapes 50 [7] [9] =
  [("Words of this paragraph with the tag X or the relation dep: 2 of 50. That is more than " ++
    "2 in 100. Such a label gives no analysis of its word.", some 7)]
#guard (escapes 49 [3] []).length = 1
#guard (escapes 100 [1, 2] []).length = 0 && (escapes 100 [1, 2, 3] []).length = 1
-- A word with the tag and the relation is one word.
#guard escapes 50 [7] [7] = []
-- The finding is a warning. The relation dep with a subtype counts too.
#guard kinds (check "a b" (file [line "1" "a" "NOUN" "0" "root",
    line "2" "b" "NOUN" "1" "dep:alt"])) =
  [("SYN-LABEL", .note, some 1), ("SYN-ESCAPE", .warn, some 1)]

/-! ## SYN-NONPROJ: an arc that crosses a different arc -/

-- The word "c" is between "b" and its head "d", and "c" is not below "d".
#guard kinds (check "a b c d" (file [line "1" "a" "NOUN" "0" "root",
    line "2" "b" "NOUN" "4" "nmod", line "3" "c" "NOUN" "1" "nmod",
    line "4" "d" "NOUN" "1" "nmod"])) = [("SYN-NONPROJ", .note, some 1)]
#guard messages (check "a b c d" (file [line "1" "a" "NOUN" "0" "root",
    line "2" "b" "NOUN" "4" "nmod", line "3" "c" "NOUN" "1" "nmod",
    line "4" "d" "NOUN" "1" "nmod"])) =
  ["The word \"c\" is between this word and its head, but it is not below that head in the " ++
   "tree. Such a crossing arc is rare in English."]
-- An arc across the root of the sentence. The numbers are those of the paragraph: this
-- sentence is the second one.
#guard kinds (check "It follows. a b c" (file [line "1" "It" "PRON" "2" "nsubj",
    line "2" "follows" "VERB" "0" "root" (feats := fin), line "3" "." "PUNCT" "2" "punct", "",
    line "1" "a" "NOUN" "2" "nmod", line "2" "b" "NOUN" "0" "root",
    line "3" "c" "NOUN" "1" "nmod"])) = [("SYN-NONPROJ", .note, some 5)]
-- Arcs with a common word, and an arc below a different arc, do not cross.
#guard (check "a b c d" (file [line "1" "a" "NOUN" "0" "root", line "2" "b" "NOUN" "1" "nmod",
    line "3" "c" "NOUN" "4" "nmod", line "4" "d" "NOUN" "1" "nmod"])).findings = []
#guard (check "a b c d" (file [line "1" "a" "NOUN" "0" "root", line "2" "b" "NOUN" "3" "nmod",
    line "3" "c" "NOUN" "1" "nmod", line "4" "d" "NOUN" "3" "nmod"])).findings = []

/-! ## SYN-LONG: a sentence of more than 60 words -/

/-- The findings of the check `SYN-LONG` for a paragraph of two sentences: `It follows.`, and
then `count` words `w` and a full stop. -/
def longs (count : Nat) : List (Severity × String × Option (Nat × Nat)) :=
  let text := "It follows. " ++ " ".intercalate (List.replicate count "w") ++ " ."
  let rows := file ([line "1" "It" "PRON" "2" "nsubj",
      line "2" "follows" "VERB" "0" "root" (feats := fin), line "3" "." "PUNCT" "2" "punct", ""] ++
    ((List.range count).map fun number =>
      line (toString (number + 1)) "w" "NOUN" (toString number)
        (if number == 0 then "root" else "nmod")) ++
    [line (toString (count + 1)) "." "PUNCT" "1" "punct"])
  ((check text rows).findings.filter (·.check == "SYN-LONG")).map fun finding =>
    (finding.severity, finding.message,
     finding.place.map fun place => (place.span.start, place.span.stop))

-- A punctuation mark is no word in this count: 60 words and a full stop are not too long.
#guard longs 60 = []
-- The finding is at the words of the sentence.
#guard longs 61 =
  [(.note, "This sentence has 61 words. The annotation of a sentence of more than 60 words " ++
    "is less reliable.", some (3, 65))]

/-! ## The order of the findings -/

-- The findings are in the order of the checks, and then in the order of the words.
#guard (places (check "a b c d" (file [line "1" "a" "NN" "9" "dep", line "2" "b" "X" "0" "root",
    line "3" "c" "X" "0" "root", line "4" "d" "X" "3" "relation"]))).map (·.1) =
  ["SYN-ROOT", "SYN-CYCLE", "SYN-LABEL", "SYN-LABEL"]
-- With no error: the notes about labels, then the warnings and the notes of the other checks.
#guard (places (check "a b c ." (file [line "1" "a" "VERB" "0" "root",
    line "2" "b" "X" "4" "obl:tmod", line "3" "c" "NOUN" "1" "obj",
    line "4" "." "PUNCT" "1" "punct"]))).map (·.1) =
  ["SYN-LABEL", "SYN-FEAT", "SYN-PUNCT", "SYN-ESCAPE", "SYN-NONPROJ"]

/-! ## The kernel evaluates the validation -/

/-- The validation of an annotation of one word: a verb with no feature. -/
def small : Validation :=
  validate { id := ⟨1⟩, start := 0, stop := 2, text := "Go".toList } "b1"
    [{ rows := [{ line := 1, id := 1, form := "Go", lemma := "go", upos := "VERB", features := [],
                  head := 0, deprel := "root", alts := [] }], ranges := [] }]

example : (small.findings.map (·.check), small.rows.map fun rows => rows.map (·.upos)) =
    (["SYN-FEAT"], some [.verb]) := by
  decide +kernel

end BarocoTest.Syntax.Wf
