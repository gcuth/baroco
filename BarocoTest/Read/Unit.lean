import Baroco.Read.Unit

/-!
# Tests for `Baroco.Read.Unit`
-/

namespace BarocoTest.Read.Unit

open Baroco
open Baroco.Source
open Baroco.Syntax
open Baroco.Read
open Baroco.Report

/-! ## Spans -/

-- Two spans overlap if they share a word, and a span has another if it has each of its words.
#guard (Span.mk 0 5).overlaps ⟨4, 8⟩ && !(Span.mk 0 5).overlaps ⟨5, 8⟩ && (Span.mk 3 4).overlaps ⟨0, 9⟩
#guard (Span.mk 0 5).contains ⟨0, 5⟩ && (Span.mk 0 5).contains ⟨2, 3⟩ && !(Span.mk 0 5).contains ⟨4, 6⟩

/-! ## The units of a reading and the sentences of a document -/

/-- The paragraph of the worked example of the specification, appendix C, and a second
paragraph. -/
def text : String :=
  "Every event has a cause. So there is something that caused every event. " ++
  "If something caused every event, it existed before anything else. " ++
  "Therefore something existed before anything else.\n\nIt follows."

/-- The document of the tests, with no syntax annotation. -/
def doc : Doc := Doc.of (segment text.toList) { classes := [] }

/-- A unit that the author asserts in the root context. -/
def unit (id : String) (start stop : Nat) (para : Nat := 1) : TextUnit :=
  { id, place := ⟨⟨para⟩, ⟨start, stop⟩⟩, force := .assert, holder := .author, ctx := .root }

/-- A reading of the reader `b1` with some units, as the server stores it: the units are in
the order of their words. -/
def reading (units : List TextUnit) : Reading :=
  Reading.merge none
    { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text] }, units }

/-- The place, the readers and the message of each finding of the coverage of a document by
some units. -/
def found (document : Doc) (units : List TextUnit) :
    List ((Nat × Nat × Nat) × List String × String) :=
  (overlapFindings (reading units) ++ gapFindings document (reading units)).filterMap fun finding =>
    finding.place.map fun place =>
      ((place.para.number, place.span.start, place.span.stop), finding.readers, finding.message)

/-- The units of the reader `b1` for the worked example, and a unit of the second paragraph. -/
def units : List TextUnit :=
  [unit "u1" 0 5, unit "u2" 7 14, unit "u3" 15 26, unit "u4" 28 33, unit "u5" 0 2 2]

-- Each sentence has a unit: the reading covers the document.
#guard found doc units = []
-- A sentence with no unit is a finding at the words of the sentence.
#guard found doc (units.filter (·.id != "u2")) =
  [((1, 6, 15), ["b1"], "No unit has a word of this sentence. Each sentence has one unit at least.")]
-- Each finding is an error of the check `READ-COVER`.
#guard (gapFindings doc (reading [unit "u1" 0 5])).all fun finding =>
  finding.check == "READ-COVER" && finding.severity == .error
-- A unit with one word of a sentence is a unit of the sentence. The check asks for the
-- paragraphs that the reading reads only: this reading has no unit in the second paragraph.
#guard (found doc [unit "u1" 4 8]).map (·.1) = [(1, 15, 27), (1, 27, 34)]
#guard (found doc [unit "u1" 4 8, unit "u2" 28 33, unit "u3" 0 1 2]).map (·.1) = [(1, 15, 27)]
-- A reading with no unit and no answer reads no paragraph, so it has no gap.
#guard found doc [] = []
-- An answer in a paragraph is enough for the reading to read it: each sentence then needs a
-- unit.
#guard (gapFindings doc { reading [] with
    answers := [(⟨⟨2⟩, .ref, 0⟩, .given (.reference .generic))] }).map
    (fun finding => finding.place.map (·.para.number)) = [some 2]

/-! ## Clauses -/

/-- The document of a text of one sentence where the reader `s1` gave each word a part of
speech, a head and a relation. -/
def parsed (source : String) (rows : List (Upos × Option Nat × Relation)) : Doc :=
  let blocks := segment source.toList
  Doc.of blocks { classes := [] } <| blocks.map fun block =>
    let typed : List Row := (block.words.zip rows).map fun (word, upos, head, relation) =>
      { word := word.index, sentence := 0, form := word.form, lemma := word.form, upos
        features := [], head, relation }
    (block.id, { reader := "s1", rows := typed })

/-- The third sentence of the worked example, with its tree: the clause of `caused` is a part
of the clause of `existed`. -/
def conditional : Doc :=
  parsed "If something caused every event, it existed before anything else."
    [(.sconj, some 2, .mark), (.pron, some 2, .nsubj), (.verb, some 7, .advcl),
     (.det, some 4, .det), (.noun, some 2, .obj), (.punct, some 2, .punct),
     (.pron, some 7, .nsubj), (.verb, none, .root), (.adp, some 9, Relation.case),
     (.pron, some 7, .obl), (.adv, some 9, .advmod), (.punct, some 7, .punct)]

-- A unit of the sentence has the heads of the two clauses.
#guard found conditional [unit "u1" 0 11] = []
-- The head of a clause is in the unit of its clause, or in the unit of a clause that the
-- clause is a part of. The finding rests on the reading and on the syntax annotation.
#guard found conditional [unit "u1" 6 11] =
  [((1, 2, 3), ["b1", "s1"],
    "The head \"caused\" of a clause is in no unit. The head of each clause is in the unit " ++
    "of its clause, or in the unit of a clause that this clause is a part of.")]
#guard (found conditional [unit "u1" 1 5]).map (·.1) = [(1, 7, 8)]
#guard found conditional [unit "u1" 1 5, unit "u2" 6 11] = []
-- A sentence with no unit is one finding: the report does not name its clauses too. The
-- document has the same finding without the annotation, so it rests on the reading only.
#guard (gapFindings conditional { reading [] with
    answers := [(⟨⟨1⟩, .ref, 6⟩, .given (.reference .generic))] }).map
    (fun finding => (finding.place.map (·.span), finding.readers, finding.message)) =
  [(some ⟨0, 12⟩, ["b1"], "No unit has a word of this sentence. Each sentence has one unit at least.")]
-- A reader who gave the annotation and the reading is named once.
#guard (gapFindings conditional { reading [unit "u1" 6 11] with
    reader := { id := "s1", role := .author, independence := .shared, saw := [] } }).map
    (·.readers) = [["s1"]]

/-! ## Units that overlap -/

-- Two units share words only if one of them is inside the other.
#guard found doc (units ++ [unit "u6" 3 9]) =
  [((1, 3, 5), ["b1"],
    "The units \"u1\" and \"u6\" share these words, and neither has each word of the other. " ++
    "Two units share words only if one of them is inside the other."),
   ((1, 7, 9), ["b1"],
    "The units \"u6\" and \"u2\" share these words, and neither has each word of the other. " ++
    "Two units share words only if one of them is inside the other.")]
-- A unit inside another unit, two units with the same words, and units of two paragraphs
-- are no fault.
#guard found doc (units ++ [unit "u6" 16 20, unit "u7" 15 26, unit "u8" 0 2]) = []
#guard (overlapFindings (reading [unit "u1" 0 5, unit "u2" 4 6, unit "u3" 0 5 2])).length = 1
#guard ((overlapFindings (reading [unit "u1" 0 5, unit "u2" 4 6])).map fun finding =>
    (finding.evidence, finding.repairs)) =
  [([("fault", .text "overlap"), ("units", .texts ["u1", "u2"])],
    ["Correct the span of one of the two units."])]

/-! ## The kernel evaluates the coverage -/

example : (found doc (units.filter (·.id != "u2"))).map (·.1) = [(1, 6, 15)] := by
  decide +kernel

end BarocoTest.Read.Unit
