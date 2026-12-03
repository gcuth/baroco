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

/-! ## The inferences of a reading with a map -/

/-- The reading with a map that has a step for the first inference only. -/
def mapped : Reading :=
  { reading with
    map := { props := [{ id := "P1", gloss := "first" }, { id := "C1", gloss := "second" }]
             steps := [{ id := "s1", prems := ["P1"], concl := "C1", mode := .deductive
                         marker := some ⟨⟨1⟩, .conn, 6⟩, ctx := .root }] } }

-- In a reading with a map, each inference has a step. The second inference has none.
#guard found mapped = [("READ-INFER-NOSTEP", some (1, 27))]
#guard ((readingFindings doc (asked doc) mapped).map fun finding =>
    (toString finding.severity, finding.readers, finding.message, finding.repairs)) =
  [("error", ["b1"],
    "The answer to O:p01:CONN:27 is an inference, and no step of the map has this obligation " ++
    "as its marker. Each inference of a reading with a map has a step.",
    ["Give a step with this marker in the field map.steps."])]
-- A step for each inference discharges the two, and a relation that is no inference needs no
-- step.
#guard found { mapped with map := { mapped.map with steps := mapped.map.steps ++
    [{ id := "s2", prems := ["C1"], concl := "P1", mode := .deductive
       marker := some ⟨⟨1⟩, .conn, 27⟩, ctx := .root }] } } = []
-- A reading with no map has no layer L5: its inferences need no step.
#guard found reading = [] && stepFindings reading (asked doc).obligations = []
-- A map with a thesis only is a map.
#guard (found { reading with map := { props := [{ id := "C2", gloss := "x" }], thesis := some "C2" } }).map
    (·.1) = ["READ-INFER-NOSTEP", "READ-INFER-NOSTEP"]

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

/-! ## The independence of the readers of a finding -/

/-- A reader with a name and an independence. -/
def reader (id : String) (independence : Independence) : Reader :=
  { id, role := .blind, independence, saw := [.text, .words] }

/-- The reading of `other` by a reader with a name and an independence. -/
def by_ (id : String) (independence : Independence := .fresh) : Reading :=
  { other with reader := reader id independence }

/-- The check, the readers and the flags of each finding of the readings of a version and of
their comparisons. -/
def flags (intent : Option Intent) (readings : List Reading) :
    List (String × List String × List String) :=
  (uptake doc (asked doc) intent readings).findings.map fun finding =>
    (finding.check, finding.readers, finding.flags)

-- Two fresh readers give the same finding: the same check at the same words, and no reader
-- of the one is a reader of the other. Each of the two findings is corroborated. The finding
-- of the comparison of the two readers rests on the two, so it has no such partner.
#guard flags (some sheet) [by_ "b2", by_ "b3"] =
  [("DIFF-REF", ["b2"], ["corroborated"]), ("DIFF-REF", ["b3"], ["corroborated"]),
   ("DIFF-REF", ["b2"], ["corroborated"]), ("DIFF-REF", ["b3"], ["corroborated"])]
-- A finding that rests only on a reading of the drafting session is not independent, and it
-- corroborates nothing.
#guard flags (some sheet) [by_ "a1" .shared, by_ "b2"] =
  [("DIFF-REF", ["a1"], ["not-independent"]), ("DIFF-REF", ["b2"], []),
   ("DIFF-REF", ["a1"], ["not-independent"]), ("DIFF-REF", ["b2"], [])]
#guard flags none [by_ "a1" .shared, { reading with reader := reader "a2" .shared }] =
  [("DIFF-REF", ["a1"], ["not-independent"]),
   ("DIFF-CONN", ["a1", "a2"], ["not-independent"]),
   ("DIFF-REF", ["a1", "a2"], ["not-independent"])]
-- A finding that rests on a fresh reading and on a shared reading has no flag.
#guard flags none [by_ "a1" .shared, reading] =
  [("DIFF-REF", ["a1"], ["not-independent"]),
   ("DIFF-CONN", ["a1", "b1"], []), ("DIFF-REF", ["a1", "b1"], [])]
-- The reading of a tool is no reading of the drafting session and no fresh reading.
#guard flags (some sheet) [by_ "p1" .tool, by_ "p2" .tool] =
  [("DIFF-REF", ["p1"], []), ("DIFF-REF", ["p2"], []),
   ("DIFF-REF", ["p1"], []), ("DIFF-REF", ["p2"], [])]
-- A finding keeps the flags that it has.
#guard (flagged [by_ "a1" .shared]
    [{ check := "DIFF-REF", severity := .warn, place := none, message := "", readers := ["a1"],
       flags := ["analysis-dependent"] }]).map (·.flags) =
  [["analysis-dependent", "not-independent"]]
-- A finding with no words has no partner, and a finding of no reading has no flag.
#guard (flagged [by_ "b2", by_ "b3"]
    [{ check := "READ-WF-SPAN", severity := .error, place := none, message := "",
       readers := ["b2"] },
     { check := "READ-WF-SPAN", severity := .error, place := none, message := "",
       readers := ["b3"] },
     { check := "STY-W02", severity := .error, place := some (place 0 1), message := "" }]).map
    (·.flags) = [[], [], []]
-- Two findings that rest on the same syntax annotation do not corroborate each other.
#guard (flagged [by_ "b2", by_ "b3"]
    [{ check := "OBL-OPEN", severity := .error, place := some (place 0 1), message := "",
       readers := ["b2", "s1"] },
     { check := "OBL-OPEN", severity := .error, place := some (place 0 1), message := "",
       readers := ["b3", "s1"] }]).map (·.flags) = [[], []]

/-! ## The kernel evaluates the checks -/

example : found { reading with units := reading.units ++ [unit "u5" 0 3 2] } =
    [("OBL-OPEN", some (2, 0)), ("OBL-OPEN", some (2, 1))] := by
  decide +kernel

example : (all none [reading, other]).map (·.1) = ["DIFF-REF", "DIFF-CONN", "DIFF-REF"] := by
  decide +kernel
example : (flags (some sheet) [by_ "b2", by_ "b3"]).map (·.2.2) =
    [["corroborated"], ["corroborated"], ["corroborated"], ["corroborated"]] := by
  decide +kernel

end BarocoTest.Read.Check
