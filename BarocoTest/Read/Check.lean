import Baroco.Read.Check

/-!
# Tests for `Baroco.Read.Check`
-/

namespace BarocoTest.Read.Check

open Baroco
open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report

/-- The lexicon of the tests: the triggers that the worked example needs. -/
def lexicon : Lexicon :=
  { classes := []
    triggers := [{ kind := .ref, forms := ["it"] }, { kind := .conn, forms := ["so"] },
                 { kind := .conn, forms := ["if"] }, { kind := .conn, forms := ["therefore"] }] }

/-- The document of the tests: the paragraph of the worked example of the specification,
appendix C, and a second paragraph. -/
def doc : Doc :=
  Doc.of (segment ("Every event has a cause. So there is something that caused every event. " ++
    "If something caused every event, it existed before anything else. " ++
    "Therefore something existed before anything else.\n\nSo it follows.").toList) lexicon

/-- A place of a paragraph. -/
def place (start stop : Nat) (para : Nat := 1) : Place := ⟨⟨para⟩, ⟨start, stop⟩⟩

/-- A unit that the author asserts in the root context. -/
def unit (id : String) (start stop : Nat) (para : Nat := 1) : TextUnit :=
  { id, place := place start stop para, force := .assert, holder := .author, ctx := .root }

/-- The reading of the first paragraph by the reader `b1`. -/
def reading : Reading :=
  { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text, .words] }
    units := [unit "u1" 0 5, unit "u2" 7 14, unit "u3" 15 26, unit "u4" 28 33]
    answers :=
      [(⟨⟨1⟩, .conn, 6⟩, .given (.inference ["u1"] "u2" .deductive)),
       (⟨⟨1⟩, .conn, 15⟩,
        .given (.relation .condition [.words (place 16 20)] (.words (place 21 26)))),
       (⟨⟨1⟩, .ref, 21⟩, .given (.reference (.bound (place 16 17)))),
       (⟨⟨1⟩, .conn, 27⟩, .given (.inference ["u2", "u3"] "u4" .deductive))] }

/-- The check and the first word of each finding of a reading of the document. -/
def found (subject : Reading) : List (String × Option (Nat × Nat)) :=
  (readingFindings doc (asked doc) subject).map fun finding =>
    (finding.check, finding.place.map fun at_ => (at_.para.number, at_.span.start))

/-! ## The findings of a reading -/

-- The reading answers each obligation of the paragraph that it reads. The second paragraph
-- is not its matter.
#guard found reading = []
-- A reading with no unit and no answer has no finding.
#guard found { reader := reading.reader } = []
-- A sentence with no unit, an obligation with no answer and an answer to no obligation are
-- findings of the reading, each from its check.
#guard found { reading with
    units := reading.units.take 3
    answers := reading.answers.take 3 ++ [(⟨⟨1⟩, .ref, 3⟩, .given (.reference .generic))] } =
  [("READ-COVER", some (1, 27)), ("OBL-OPEN", some (1, 27)), ("OBL-UNKNOWN", some (1, 3))]
-- A unit in the second paragraph makes the reading read it: its obligations are then open.
#guard found { reading with units := reading.units ++ [unit "u5" 0 3 2] } =
  [("OBL-OPEN", some (2, 0)), ("OBL-OPEN", some (2, 1))]

-- A stored reading can have a fault that `reading_put` does not accept, if a person changed
-- its file: units that overlap, or an antecedent after its word. The checks report them.
#guard found { reading with units := reading.units ++ [unit "u5" 3 9] } =
  [("READ-COVER", some (1, 3)), ("READ-COVER", some (1, 7))]
#guard (found { reading with
    answers := reading.answers.map fun (key, answer) =>
      if key.kind == .ref then (key, .given (.reference (.bound (place 30 31)))) else (key, answer)
    }) = [("OBL-ANTE", some (1, 21))]

-- A reading that is not well-formed has the findings of its form only: the other checks
-- read a well-formed reading.
#guard found { reading with units := reading.units.take 3 } =
  [("READ-WF-RESOLVE", some (1, 27))]
#guard (found { reading with units := [unit "u1" 0 5, unit "u1" 30 40] }).map (·.1) =
  ["READ-WF-ID", "READ-WF-RESOLVE", "READ-WF-RESOLVE", "READ-WF-RESOLVE", "READ-WF-RESOLVE",
   "READ-WF-SPAN"]

/-! ## The readings of a version and their comparisons -/

/-- A second reader of the first paragraph: the word `it` is the first sentence, or as a live
alternative the thing that caused each event; and the first connective gives an explanation. -/
def other : Reading :=
  { reading with
    reader := { id := "b2", role := .blind, independence := .fresh, saw := [.text, .words] }
    answers :=
      [(⟨⟨1⟩, .conn, 6⟩, .given (.relation .explanation [.unit "u1"] (.unit "u2"))),
       (⟨⟨1⟩, .conn, 15⟩,
        .given (.relation .condition [.words (place 16 20)] (.words (place 21 26)))),
       (⟨⟨1⟩, .ref, 21⟩, .given (.reference (.discourse (place 0 5)))
          [{ body := .reference (.bound (place 16 17)), status := .live }]),
       (⟨⟨1⟩, .conn, 27⟩, .given (.inference ["u2", "u3"] "u4" .deductive))] }

/-- The sheet of the author: the word `it` is the thing that caused each event. -/
def sheet : Intent := { referents := [(⟨⟨1⟩, .ref, 21⟩, place 16 17)] }

/-- The check, the readers and the first word of each finding of the readings of a version
and of their comparisons. -/
def all (intent : Option Intent) (readings : List Reading) :
    List (String × List String × Option (Nat × Nat)) :=
  (uptake doc (asked doc) intent readings).findings.map fun finding =>
    (finding.check, finding.readers,
     finding.place.map fun at_ => (at_.para.number, at_.span.start))

-- One reading with no fault and no live alternative has no finding, and a version with one
-- reading and no sheet has no comparison.
#guard all none [reading] = []
#guard (uptake doc (asked doc) none [reading]).comparisons = []
-- The findings: those of each reading, then the live alternatives of each reading, and then
-- those of each comparison. A live alternative rests on its reading alone.
#guard all none [reading, other] =
  [("DIFF-REF", ["b2"], some (1, 21)),
   ("DIFF-CONN", ["b1", "b2"], some (1, 6)), ("DIFF-REF", ["b1", "b2"], some (1, 21))]
#guard ((uptake doc (asked doc) none [reading, other]).comparisons.map fun item =>
    (item.first, item.second)) = [("b1", "b2")]
-- With an intent sheet, each reading has a comparison with the sheet too.
#guard all (some sheet) [reading, other] =
  [("DIFF-REF", ["b2"], some (1, 21)),
   ("DIFF-REF", ["b2"], some (1, 21)),
   ("DIFF-CONN", ["b1", "b2"], some (1, 6)), ("DIFF-REF", ["b1", "b2"], some (1, 21))]
#guard ((uptake doc (asked doc) (some sheet) [reading, other]).comparisons.map fun item =>
    (item.first, item.second)) = [("intent", "b1"), ("intent", "b2"), ("b1", "b2")]
-- A reading that is not well-formed has the findings of its form only: it has no live
-- alternative and no comparison.
#guard all (some sheet) [reading, { other with units := other.units.take 3 }] =
  [("READ-WF-RESOLVE", ["b2"], some (1, 27))]

/-! ## The kernel evaluates the checks -/

example : found { reading with units := reading.units ++ [unit "u5" 0 3 2] } =
    [("OBL-OPEN", some (2, 0)), ("OBL-OPEN", some (2, 1))] := by
  decide +kernel

example : (all none [reading, other]).map (·.1) = ["DIFF-REF", "DIFF-CONN", "DIFF-REF"] := by
  decide +kernel

end BarocoTest.Read.Check
