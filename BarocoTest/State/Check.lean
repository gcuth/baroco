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

/-- What tier T3 knows of some readings of the document, with no verdict of the logic. -/
def known (readings : List Reading) : List Coherence :=
  coherence doc (asked doc) profile readings fun _ => {}

/-- The checks and the paragraphs of the findings of a result. -/
def places (result : Coherence) : List (String × Option ParaId) :=
  result.findings.map fun finding => (finding.check, finding.place.map (·.para))

-- The checks of the tier are those of the table of repairs.
#guard checks =
  ["READ-TERM-UNDEF", "READ-TERM-LATE", "READ-TERM-CIRC", "READ-TERM-REDEF", "READ-REF-NONE",
   "READ-PROM-UNPAID", "READ-BACK-MISSING", "READ-QUEST-OPEN", "READ-CLAIM-BARE",
   "READ-THESIS-NONE", "READ-ORPHAN", "READ-INFER-UNMARKED", "READ-MARK-NOINFER",
   "READ-PREM-LATE", "READ-SUPP-OPEN", "READ-SUPP-LEAK", "READ-OBJ-OPEN", "READ-ATTR-UNCLEAR",
   "READ-COMMIT-CLASH", "READ-BACKGROUND", "ARG-SHAPE", "ARG-SLOT-OPEN", "ARG-CQ", "ARG-THIN",
   "ARG-BARE", "ARG-STRICT-UNPROVED", "ARG-THESIS-OUT"]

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

/-! ## The labels of the steps -/

/-- The reading with a map: a step from an example to a general claim, with a question of
the reader, and a position that attacks it. -/
def argued : Reading :=
  { reading true with
    map := { props := ["E", "C", "N"].map fun id => { id, gloss := id }
             steps := [{ id := "s1", prems := ["E"], concl := "C", mode := .defeasible
                         marker := none, ctx := .root, scheme := some .example
                         slots := [("E", .case)], raised := [3] },
                       { id := "s2", prems := [], concl := "N", mode := .defeasible
                         marker := none, ctx := .root }]
             attacks := [{ id := "a1", src := "s2", tgt := "s1", how := .rebut }] } }

-- The result has the label of each step under the attacks of the map, and its label with
-- the critical questions that the reader raises. A reading with no map has no step.
#guard (known [reading true]).map (·.steps) = [[]]
#guard (known [argued]).map (·.steps) =
  [[("s1", .out, .out), ("s2", .accepted, .accepted)]]
#guard (known [{ argued with map := { argued.map with attacks := [] } }]).map (·.steps) =
  [[("s1", .accepted, .out), ("s2", .accepted, .accepted)]]
-- The checks of the support of the steps are checks of the tier.
#guard ((known [{ argued with map := { argued.map with attacks := [] } }]).map places).map
    (·.filter (·.1.startsWith "ARG-")) =
  [[("ARG-CQ", none), ("ARG-THIN", none), ("ARG-BARE", none)]]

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

/-! ## The verdicts of the logic -/

/-- A reading with a step from the first sentence to the second one. -/
def inferred (name : String := "b1") : Reading :=
  { reading true name with
    units := [{ unit "u1" 0 3 with props := ["P"] }, { unit "u2" 0 4 2 with props := ["C"] }]
    map := { props := ["P", "C"].map fun id => { id, gloss := id }
             steps := [{ id := "s1", prems := ["P"], concl := "C", mode := .deductive
                         marker := none, ctx := .root }]
             thesis := some "C" } }

/-- The labels of the steps of each result. -/
def labels (results : List Coherence) : List (List (String × String × String)) :=
  results.map fun result => result.steps.map fun (step, first, second) =>
    (step, first.name, second.name)

-- With no verdict, the step is in. A step that the logic refutes is out, and the text does
-- not establish its thesis.
#guard labels (known [inferred]) = [[("s1", "in", "in")]]
#guard labels [coherenceOf doc (asked doc) profile inferred { verdicts := { invalid := ["s1"] } }] =
  [[("s1", "out", "out")]]
#guard ((coherenceOf doc (asked doc) profile inferred { verdicts := { invalid := ["s1"] } }).findings.filter
    (·.check == "ARG-THESIS-OUT")).map (·.message) =
  ["The thesis C \"C\" is not established: the only step that concludes it, s1, is out: the " ++
   "step is not valid."]
-- With a certificate of its validity, the step is in: the thesis then rests on its premise.
#guard ((coherenceOf doc (asked doc) profile inferred { verdicts := { valid := ["s1"] } }).findings.filter
    (·.check == "ARG-THESIS-OUT")).map (·.message) =
  ["The thesis C \"C\" is not established: it rests on P \"P\", and the profile sceptic does " ++
   "not accept the ground of P: the word of the author."]
-- Each reading has the verdicts of its own steps.
#guard labels (coherence doc (asked doc) profile [inferred, inferred "b2"] fun subject =>
    if subject.reader.id == "b2" then { verdicts := { invalid := ["s1"] } } else {}) =
  [[("s1", "in", "in")], [("s1", "out", "out")]]

-- The check of the commitments reads what the logic knows of them.
#guard ((coherenceOf doc (asked doc) profile inferred
    { clash := some { claims := [("P", true), ("C", true)], how := "table" } }).findings.filter
    (·.check == "READ-COMMIT-CLASH")).map (·.evidence) =
  [[("props", .texts ["P", "C"]), ("denied", .texts []), ("by", .text "table")]]

/-! ## The kernel evaluates the tier -/

example : (known [reading false]).map (·.blocked) = [[(⟨2⟩, 1)]] := by decide +kernel
example : (known [reading true]).map (·.findings.length) = [2] := by decide +kernel

end BarocoTest.State.Check
