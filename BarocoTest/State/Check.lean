import Baroco.State.Check
import BarocoTest.Oblig.Gen
import BarocoTest.State.Step

/-!
# Tests for `Baroco.State.Check`
-/

namespace BarocoTest.State.Check

open Baroco
open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report
open Baroco.State
open BarocoTest.State.Step (unit reader)

/-- A lexicon with two technical terms and one pronoun that raises a reference. -/
def lexicon : Lexicon :=
  { classes := [], register := [("machine", .technical), ("device", .technical)]
    triggers := [{ kind := .ref, forms := ["it"] }] }

/-- A document of two paragraphs. Each has the first use of a term, and the second one has a
pronoun. -/
def doc : Doc := Doc.of (segment "The machine works.\n\nIt has a device.".toList) lexicon

/-- A profile that knows no term. -/
def profile : Profile := { name := "sceptic", grounds := ["defined", "argued"] }

/-- A reading of the document: a unit for each sentence, and the two terms as background.
With `pronoun`, the reading answers the reference of the second paragraph. -/
def reading (pronoun : Bool) (name : String := "b1") (independence : Independence := .fresh) :
    Reading :=
  { reader := { reader with id := name, independence }
    units := [unit "u1" 0 3, unit "u2" 0 4 2]
    answers := [(⟨⟨1⟩, .term, 1⟩, .given .background), (⟨⟨2⟩, .term, 3⟩, .given .background)] ++
               (if pronoun then [(⟨⟨2⟩, .ref, 0⟩, .given (.reference .generic))] else []) }

/-- What tier T3 knows of some readings of the document. -/
def known (readings : List Reading) : List Coherence :=
  coherence doc (asked doc) profile readings

/-- The checks and the paragraphs of the findings of a result. -/
def places (result : Coherence) : List (String × Option ParaId) :=
  result.findings.map fun finding => (finding.check, finding.place.map (·.para))

-- The checks of the tier are those of the table of repairs.
#guard checks =
  ["READ-TERM-UNDEF", "READ-TERM-LATE", "READ-TERM-CIRC", "READ-TERM-REDEF", "READ-REF-NONE",
   "READ-PROM-UNPAID", "READ-BACK-MISSING", "READ-QUEST-OPEN", "READ-CLAIM-BARE",
   "READ-THESIS-NONE", "READ-ORPHAN", "READ-INFER-UNMARKED", "READ-MARK-NOINFER",
   "READ-PREM-LATE", "READ-SUPP-OPEN", "READ-SUPP-LEAK", "READ-OBJ-OPEN", "READ-ATTR-UNCLEAR",
   "READ-COMMIT-CLASH", "READ-BACKGROUND", "ARG-SHAPE", "ARG-SLOT-OPEN"]

/-! ## A paragraph with an open obligation -/

-- A reading with an answer to each obligation has the findings of each paragraph.
#guard (known [reading true]).map (·.reader) = ["b1"]
#guard (known [reading true]).map places =
  [[("READ-TERM-UNDEF", some ⟨1⟩), ("READ-TERM-UNDEF", some ⟨2⟩)]]
#guard (known [reading true]).map (·.blocked) = [[]]
-- An obligation with no answer blocks its paragraph: the tier gives no finding at its
-- words, and the result names the paragraph with the number of its open obligations.
#guard (known [reading false]).map places = [[("READ-TERM-UNDEF", some ⟨1⟩)]]
#guard (known [reading false]).map (·.blocked) = [[(⟨2⟩, 1)]]
#guard blockedParas doc (asked doc) (reading false) = [(⟨2⟩, 1)]
-- A sentence with no unit is an open obligation too. A paragraph that the reading does not
-- read is not blocked: the reading has nothing there.
#guard blockedParas doc (asked doc) { reading true with units := [unit "u1" 0 3] } = [(⟨2⟩, 1)]
#guard blockedParas doc (asked doc)
    { reading true with units := [unit "u1" 0 3]
                        answers := [(⟨⟨1⟩, .term, 1⟩, .given .background)] } = []
#guard blockedParas doc (asked doc) { reading true with units := [], answers := [] } = []
#guard blockedParas doc (asked doc) { reading false with units := [unit "u2" 0 4 2] } =
  [(⟨1⟩, 1), (⟨2⟩, 1)]

/-! ## The readings of a version -/

-- A reading with a fault of its form has no part in the tier.
#guard known [{ reading true with units := [unit "u1" 0 99] }] = []
#guard (known [{ reading true with units := [unit "u1" 0 99] }, reading true "b2"]).map (·.reader) =
  ["b2"]
-- A finding that rests on a reading of the drafting session is not independent, and two
-- fresh readers with one finding at the same words corroborate each other.
#guard (known [reading true "a1" .shared]).map (·.findings.map (·.flags)) =
  [[["not-independent"], ["not-independent"]]]
#guard (known [reading true]).map (·.findings.map (·.flags)) = [[[], []]]
#guard (known [reading true, reading false "b2"]).map (·.findings.map (·.flags)) =
  [[["corroborated"], []], [["corroborated"]]]
#guard (known [reading true, reading true "a1" .shared]).map (·.findings.map (·.flags)) =
  [[[], []], [["not-independent"], ["not-independent"]]]
-- The findings of each reader stay with their reader.
#guard (known [reading true, reading false "b2"]).map (·.findings.map (·.readers)) =
  [[["b1"], ["b1"]], [["b2"]]]

/-! ## A finding that rests on a syntax annotation -/

/-- A document where only the lemma of a syntax annotation of the reader `s1` names the term
`premise`. -/
def lemmatized : Doc :=
  BarocoTest.Oblig.Gen.lemmatized "The premises hold." [["the", "premise", "hold", "."]]

-- The obligation of the use rests on the annotation, and so does the finding at its words.
#guard ((coherenceOf lemmatized (asked lemmatized) profile
    { reader, units := [unit "u1" 0 3]
      answers := [(⟨⟨1⟩, .term, 1⟩, .given .background)] }).findings.map
    fun finding => (finding.check, finding.readers)) = [("READ-TERM-UNDEF", ["b1", "s1"])]

/-! ## The kernel evaluates the tier -/

example : (known [reading false]).map (·.blocked) = [[(⟨2⟩, 1)]] := by decide +kernel
example : (known [reading true]).map (·.findings.length) = [2] := by decide +kernel

end BarocoTest.State.Check
