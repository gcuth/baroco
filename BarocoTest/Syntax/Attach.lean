import Baroco.Syntax.Attach
import Baroco.Syntax.Wf
import Baroco.Wire.Annotations

/-!
# Tests for `Baroco.Syntax.Attach` and for the findings of `DIFF-ATTACH`
-/

namespace BarocoTest.Syntax.Attach

open Baroco
open Baroco.Source
open Baroco.Syntax
open Baroco.Wire

/-- The text of the tests: one sentence with a prepositional phrase that can attach to the
verb or to the noun. -/
def text : String := "We saw the man with the telescope."

/-- The block of the text. -/
def block : Block := ((segment text.toList).head?).getD { id := ⟨1⟩, start := 0, stop := 0, text := [] }

/-- The CoNLL-U text of an annotation of the sentence. `attach` is the id of the head of
the word `telescope`: 2 for the verb, and 4 for the noun. -/
def conllu (attach : Nat) (comma : Nat := 2) : String :=
  "\n".intercalate
    ["1\tWe\twe\tPRON\t_\t_\t2\tnsubj\t_\t_",
     "2\tsaw\tsee\tVERB\t_\tTense=Past|VerbForm=Fin\t0\troot\t_\t_",
     "3\tthe\tthe\tDET\t_\t_\t4\tdet\t_\t_",
     "4\tman\tman\tNOUN\t_\t_\t2\tobj\t_\t_",
     "5\twith\twith\tADP\t_\t_\t7\tcase\t_\t_",
     "6\tthe\tthe\tDET\t_\t_\t7\tdet\t_\t_",
     s!"7\ttelescope\ttelescope\tNOUN\t_\t_\t{attach}\t{if attach == 2 then "obl" else "nmod"}\t_\t_",
     s!"8\t.\t.\tPUNCT\t_\t_\t{comma}\tpunct\t_\t_"] ++ "\n"

/-- The current annotation of the reader `reader` with the text `annotation`. -/
def current (reader annotation : String) : List Current :=
  (({ reader, para := block.id, text := annotation } : Annotation).current block).toList

/-- The typed rows of an annotation. -/
def rows (annotation : String) : List Row := (current "s1" annotation).flatMap (·.rows)

-- The test annotations are correct annotations of the block.
#guard (rows (conllu 2)).length = 8 && (rows (conllu 4)).length = 8

-- Two annotations with the same heads have no word with two heads.
#guard attachedApart (rows (conllu 2)) (rows (conllu 2)) = []
-- A word with two heads is in the result, with its two rows.
#guard (attachedApart (rows (conllu 2)) (rows (conllu 4))).map
    (fun (one, other) => (one.word, one.head, other.head)) = [(6, some 1, some 3)]
-- A punctuation mark with two heads is not in the result.
#guard attachedApart (rows (conllu 2)) (rows (conllu 2 4)) = []

-- The finding is a note at the word. It names the two readers and the two heads.
#guard (attachFindings block "s1" (rows (conllu 2)) "parser" (rows (conllu 4))).all
  (·.severity == .note)
#guard (attachFindings block "s1" (rows (conllu 2)) "parser" (rows (conllu 4))).map
    (fun finding => (finding.check, finding.readers,
      finding.place.map fun place => (place.para.toString, place.span.start, place.span.stop))) =
  [("DIFF-ATTACH", ["s1", "parser"], some ("p01", 6, 7))]
#guard (attachFindings block "s1" (rows (conllu 2)) "parser" (rows (conllu 4))).map
    (fun finding => (finding.evidence, finding.message)) =
  [([("heads", .texts ["\"saw\" (1)", "\"man\" (3)"])],
    "The readers s1 and parser give the word \"telescope\" two heads: \"saw\" (1) and " ++
    "\"man\" (3). The structure of the sentence is possibly ambiguous.")]
-- A word that is the root for one reader has no head for this reader.
#guard ((attachFindings block "s1" (rows (conllu 2)) "s2"
    ((rows (conllu 2)).map fun row => if row.word == 3 then { row with head := none } else row)).map
    (·.evidence)) = [[("heads", .texts ["\"saw\" (1)", "no head (the root of its sentence)"])]]

-- The findings of a layer compare the annotation in force of a block with each other
-- current annotation of the block. The annotation in force is that of the first reader in
-- the order of the names.
#guard (attachments (current "parser" (conllu 4) ++ current "s1" (conllu 2))).map
    (fun finding => (finding.readers, finding.place.map (·.span.start))) =
  [(["parser", "s1"], some 6)]
#guard attachments (current "s1" (conllu 2)) = []
#guard attachments (current "parser" (conllu 2) ++ current "s1" (conllu 2)) = []
#guard ((attachments (current "a1" (conllu 2) ++ current "b1" (conllu 4) ++
    current "c1" (conllu 4))).map (·.readers)) = [["a1", "b1"], ["a1", "c1"]]

end BarocoTest.Syntax.Attach
