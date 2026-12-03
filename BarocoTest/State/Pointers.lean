import Baroco.State.Check
import BarocoTest.State.Step

/-!
# Tests for `Baroco.State.Pointers`
-/

namespace BarocoTest.State.Pointers

open Baroco
open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report
open Baroco.State
open BarocoTest.State.Step (unit reader place obligation asking asked)

/-- The text of the tests: a pronoun, a promise, a back reference and a question. -/
def text : String :=
  "The view has critics. They say more below. As noted above, it is old. Is it true?"

/-- The document of the tests. The checks read the obligations of a frame, so the lexicon
has no trigger. -/
def doc : Doc := Doc.of (segment text.toList) { classes := [] }

/-- The obligations of the tests: the references of `They` and of `it`, the promise of
`below`, the back reference of `As noted`, and the question of the last sentence. -/
def obligations : List Obligation :=
  [obligation .ref 5 6 (.trigger "they"), obligation .prom 8 9 (.trigger "below"),
   obligation .back 10 12 (.trigger "as noted"), obligation .ref 14 15 (.trigger "it"),
   obligation .quest 18 22]

/-- A reading of the text with the chains `chains` and the answers `answers`. -/
def reading (chains : List Chain) (answers : List (Key × Answer)) : Reading :=
  { reader, chains, answers
    units := [unit "u1" 0 4, unit "u2" 5 9, unit "u3" 10 17, { unit "q4" 18 21 with force := .question }] }

/-- The walk of a reader through a reading. -/
def walk (subject : Reading) : Walk :=
  Walk.of doc
    { profile := { name := "sceptic", grounds := [] }, reading := subject, obligations
      order := doc.blocks.map (·.id) }

/-- A finding as its check, its severity, its words and its evidence. -/
def shown (finding : Finding) : String × String × String × List (String × Datum) :=
  (finding.check, finding.severity.toString,
   ((finding.place.map fun found => s!"{found.span.start}-{found.span.stop}").getD ""),
   finding.evidence)

/-- A chain with the mentions `mentions`. -/
def chain (id : String) (mentions : List Place) : Chain :=
  { id, label := s!"the {id}", kind := .group, mentions }

/-! ## A reference to a chain with no earlier mention -/

/-- The answer that the word `They` refers to the chain `k1`. -/
def they (cataphoric : Bool := false) : Key × Answer :=
  (⟨⟨1⟩, .ref, 5⟩, .given (.reference (.chain "k1") cataphoric))

-- A chain with a mention before the word has no finding. The word itself is a mention of
-- its chain, and this mention is not before the word.
#guard pointerFindings (walk (reading [chain "k1" [place 3 4, place 5 6]] [they])) = []
#guard (pointerFindings (walk (reading [chain "k1" [place 5 6]] [they]))).map shown =
  [("READ-REF-NONE", "error", "5-6", [("obligation", .text "O:p01:REF:5"), ("chain", .text "k1")])]
#guard (pointerFindings (walk (reading [chain "k1" [place 5 6, place 14 15]] [they]))).map
    (·.message) =
  ["The answer to O:p01:REF:5 says that this word refers to the chain k1 \"the k1\", and the " ++
   "chain has no mention before the word."]
-- A chain with no mention is no thing that a word can refer to.
#guard ((pointerFindings (walk (reading [chain "k1" []] [they]))).map (·.check)) = ["READ-REF-NONE"]
-- A cataphoric reference has its mention after the word.
#guard pointerFindings (walk (reading [chain "k1" [place 5 6, place 14 15]] [they true])) = []
#guard (pointerFindings (walk (reading [chain "k1" [place 3 4, place 5 6]] [they true]))).map
    (·.message) =
  ["The answer to O:p01:REF:5 says that this word refers to the chain k1 \"the k1\", and the " ++
   "chain has no mention after the word."]
-- An earlier paragraph is before the word. Each other form of answer names no chain, and an
-- alternative of an answer is no part of this check.
#guard (pointerFindings (walk (reading [chain "k1" [place 0 2 2]] [they]))).map (·.check) =
  ["READ-REF-NONE"]
#guard pointerFindings (walk (reading [] [(⟨⟨1⟩, .ref, 5⟩, .given (.reference .generic))])) = []
#guard pointerFindings (walk (reading [chain "k1" [place 5 6], chain "k2" [place 0 2]]
    [(⟨⟨1⟩, .ref, 5⟩, .given (.reference (.chain "k2"))
        [{ body := .reference (.chain "k1"), status := .live }])])) = []

/-! ## A promise that the text does not keep, and a question with no answer -/

-- A promise with no delivery is open at the end of the text: a warning at its words, with
-- what the text promises. A promise that a unit delivers, and a promise that the text keeps
-- in another place, have no finding.
#guard (pointerFindings (walk (reading []
    [(⟨⟨1⟩, .prom, 8⟩, .given (.promise "more about the critics" .missing))]))).map shown =
  [("READ-PROM-UNPAID", "warn", "8-9", [("obligation", .text "O:p01:PROM:8")])]
#guard (pointerFindings (walk (reading []
    [(⟨⟨1⟩, .prom, 8⟩, .given (.promise "more about the critics" .missing))]))).map (·.message) =
  ["No unit delivers what the text promises here: more about the critics."]
#guard (pointerFindings (walk (reading []
    [(⟨⟨1⟩, .prom, 8⟩, .given (.promise "" .missing))]))).map (·.message) =
  ["No unit delivers what the text promises here."]
#guard pointerFindings (walk (reading []
    [(⟨⟨1⟩, .prom, 8⟩, .given (.promise "more" (.unit "u3")))])) = []
#guard pointerFindings (walk (reading [] [(⟨⟨1⟩, .prom, 8⟩, .given (.promise "more" .outside))])) = []
-- A real question with no answering unit is open at the end of the text. A question with an
-- answer and a rhetorical question have no finding.
#guard (pointerFindings (walk (reading [] [(⟨⟨1⟩, .quest, 18⟩, .given (.question none))]))).map
    shown =
  [("READ-QUEST-OPEN", "warn", "18-22", [("obligation", .text "O:p01:QUEST:18")])]
#guard (pointerFindings (walk (reading [] [(⟨⟨1⟩, .quest, 18⟩, .given (.question none))]))).map
    (·.message) =
  ["The text asks a question here, and no unit answers it."]
#guard pointerFindings (walk (reading []
    [(⟨⟨1⟩, .quest, 18⟩, .given (.question (some "u1")))])) = []
#guard pointerFindings (walk (reading [] [(⟨⟨1⟩, .quest, 18⟩, .given (.rhetorical "u1"))])) = []
-- The reading of the tests of the steps has a question with no answer and a promise with
-- no delivery: the findings are in the order of the obligations.
#guard ((pointerFindings (Walk.of doc
    { profile := { name := "sceptic", grounds := [] }, reading := asking, obligations := asked
      order := doc.blocks.map (·.id) })).map fun finding => (finding.check, finding.evidence)) =
  [("READ-QUEST-OPEN", [("obligation", .text "O:p01:QUEST:4")]),
   ("READ-PROM-UNPAID", [("obligation", .text "O:p01:PROM:17")])]

/-! ## A back reference with no target -/

#guard (pointerFindings (walk (reading [] [(⟨⟨1⟩, .back, 10⟩, .given (.pointer none))]))).map shown =
  [("READ-BACK-MISSING", "error", "10-12", [("obligation", .text "O:p01:BACK:10")])]
#guard (pointerFindings (walk (reading [] [(⟨⟨1⟩, .back, 10⟩, .given (.pointer none))]))).map
    (·.message) =
  ["The words point back, and the reader found nothing before them that they point at."]
#guard pointerFindings (walk (reading []
    [(⟨⟨1⟩, .back, 10⟩, .given (.pointer (some (.unit "u1"))))])) = []
#guard pointerFindings (walk (reading []
    [(⟨⟨1⟩, .back, 10⟩, .given (.pointer (some (.words (place 0 4)))))])) = []

/-! ## Each finding -/

-- A reason for no answer and an obligation with no answer give no finding of these checks.
#guard pointerFindings (walk (reading [] [(⟨⟨1⟩, .back, 10⟩, .na .quoted)])) = []
#guard pointerFindings (walk (reading [] [])) = []
-- A finding rests on the reading and has the repairs of its check.
#guard (pointerFindings (walk (reading [chain "k1" []]
    [they, (⟨⟨1⟩, .back, 10⟩, .given (.pointer none)),
     (⟨⟨1⟩, .prom, 8⟩, .given (.promise "more" .missing)),
     (⟨⟨1⟩, .quest, 18⟩, .given (.question none))]))).all fun finding =>
  finding.readers == ["b1"] && !finding.repairs.isEmpty &&
    finding.repairs == repairsOf finding.check
#guard ["READ-REF-NONE", "READ-PROM-UNPAID", "READ-BACK-MISSING", "READ-QUEST-OPEN"].all
  fun check => checks.contains check

/-! ## The kernel evaluates the checks -/

example : (pointerFindings (walk (reading [chain "k1" [place 5 6]]
    [they, (⟨⟨1⟩, .quest, 18⟩, .given (.question none))]))).map (·.check) =
    ["READ-REF-NONE", "READ-QUEST-OPEN"] := by decide +kernel

end BarocoTest.State.Pointers
