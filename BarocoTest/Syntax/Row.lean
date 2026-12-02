import Baroco.Syntax.Row
import Baroco.Wire.Conllu

/-!
# Tests for `Baroco.Syntax.Row`
-/

namespace BarocoTest.Syntax.Row

open Baroco.Syntax
open Baroco.Wire

deriving instance DecidableEq for Except

/-- A row of a file with the columns ID, FORM, UPOS, HEAD, DEPREL and MISC `columns`. The
lemma is the form, and the word has no feature. -/
def line (id form upos head deprel : String) (misc : String := "_") : String :=
  "\t".intercalate [id, form, form, upos, "_", "_", head, deprel, "_", misc]

/-- A paragraph of two sentences: `It doesn't follow. So what?` The first sentence has a
range line for its contraction. -/
def text : String :=
  "\n".intercalate [
    line "1" "It" "PRON" "4" "nsubj",
    "2-3\tdoesn't\t_\t_\t_\t_\t_\t_\t_\t_",
    line "2" "does" "AUX" "4" "aux",
    line "3" "n't" "PART" "4" "advmod",
    line "4" "follow" "VERB" "0" "root",
    line "5" "." "PUNCT" "4" "punct",
    "",
    line "1" "So" "ADV" "2" "advmod" "Alt=0:root:remote|Alt=2:discourse:live",
    line "2" "what" "PRON" "0" "root",
    line "3" "?" "PUNCT" "2" "punct"]

/-- The rows of a text with their places, or no row for a text with a fault of its form. -/
def placed (text : String) : List Placed := ((readConllu text).toOption.map place).getD []

/-- The typed rows of a text: for each row, its typed form or its fault. -/
def typed (text : String) : List (Except LabelFault Row) := (placed text).map (·.typed)

/-! ## The place of a row in the paragraph -/

-- The words of the sentences follow each other: the second sentence starts at the word 5.
#guard (placed text).map (fun row => (row.sentence, row.first, row.row.id, row.word)) =
  [(0, 0, 1, 0), (0, 0, 2, 1), (0, 0, 3, 2), (0, 0, 4, 3), (0, 0, 5, 4),
   (1, 5, 1, 5), (1, 5, 2, 6), (1, 5, 3, 7)]
#guard place [] = []
#guard wordNumber 5 0 = none && wordNumber 5 1 = some 5 && wordNumber 0 3 = some 2

/-! ## Typed rows -/

-- The head of a row is the number of a word of the paragraph, and a root has no head.
#guard (typed text).map (fun row => row.toOption.map fun typed =>
    (typed.word, typed.sentence, typed.form)) =
  [some (0, 0, "It"), some (1, 0, "does"), some (2, 0, "n't"), some (3, 0, "follow"),
   some (4, 0, "."), some (5, 1, "So"), some (6, 1, "what"), some (7, 1, "?")]
#guard (typed text).map (fun row => row.toOption.map fun typed => (typed.head, typed.relation)) =
  [some (some 3, .nsubj), some (some 3, .aux), some (some 3, .advmod), some (none, .root),
   some (some 3, .punct), some (some 6, .advmod), some (none, .root), some (some 6, .punct)]
#guard (typed text).map (fun row => row.toOption.map (·.upos)) =
  [some .pron, some .aux, some .part, some .verb, some .punct, some .adv, some .pron,
   some .punct]
-- The head of an alternative is the number of a word too.
#guard ((typed text)[5]?.bind (·.toOption)).map (·.alts) =
  some [{ head := none, relation := .root, live := false },
        { head := some 6, relation := .discourse, live := true }]
-- A row keeps its lemma and its features.
#guard ((typed "1\tran\trun\tVERB\t_\tTense=Past|VerbForm=Fin\t0\troot\t_\t_").map fun row =>
    row.toOption.map fun typed => (typed.lemma, typed.features)) =
  [some ("run", [("Tense", "Past"), ("VerbForm", "Fin")])]

-- A label with a subtype that is not in the list: the row has the universal relation, and it
-- keeps the subtype for a note.
#guard ((typed (line "1" "today" "NOUN" "0" "obl:tmod")).map fun row =>
    row.toOption.map fun typed => (typed.relation, typed.unknownSubtype)) =
  [some (.obl, some "tmod")]
#guard ((typed (line "1" "it" "PRON" "0" "nsubj:pass")).map fun row =>
    row.toOption.map fun typed => (typed.relation, typed.unknownSubtype)) =
  [some (.nsubjPass, none)]

/-! ## Labels that are in no list -/

/-- The fault of the typed form of the one row of a text. -/
def fault (text : String) : Option LabelFault :=
  match typed text with
  | [.error found] => some found
  | _ => none

#guard fault (line "1" "It" "NN" "0" "root") = some (.tag "NN")
#guard fault (line "1" "It" "noun" "0" "root") = some (.tag "noun")
#guard fault (line "1" "It" "PRON" "0" "subject") = some (.relation "subject")
#guard fault (line "1" "It" "PRON" "0" "root" "Alt=0:head:live") = some (.altRelation "head")
-- The part of speech comes first.
#guard fault (line "1" "It" "NN" "0" "subject" "Alt=0:head:live") = some (.tag "NN")
#guard fault (line "1" "It" "PRON" "0" "root") = none

/-! ## The kernel evaluates the typed form of a row -/

example : (Placed.typed { sentence := 1, first := 5, row :=
    { line := 9, id := 2, form := "what", lemma := "what", upos := "PRON", features := [],
      head := 1, deprel := "obj", alts := [] } }).map (fun row => (row.word, row.head)) =
    .ok (6, some 5) := by
  decide +kernel

end BarocoTest.Syntax.Row
