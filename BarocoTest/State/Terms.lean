import Baroco.State.Terms
import BarocoTest.State.Step

/-!
# Tests for `Baroco.State.Walk`, `Baroco.State.Repairs` and `Baroco.State.Terms`
-/

namespace BarocoTest.State.Terms

open Baroco
open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report
open Baroco.State
open BarocoTest.State.Step (unit reader place)

/-- A lexicon in which the words `words` are technical terms. `senses` has the senses of the
terms that have them. -/
def lexicon (words : List String) (senses : List (String × List String) := []) : Lexicon :=
  { classes := [], register := words.map (·, .technical), senses }

/-- A profile with the background terms `background`. -/
def profile (background : List String := []) : Profile :=
  { name := "sceptic", background, grounds := ["defined", "argued"] }

/-- The walk of a reader through a reading of the text `text`. -/
def walk (text : String) (terms : Lexicon) (reading : Reading)
    (background : List String := []) : Walk :=
  let doc := Doc.of (segment text.toList) terms
  Walk.of doc
    { profile := profile background, reading, obligations := (gen doc).obligations
      order := doc.blocks.map (·.id) }

/-- A finding as its check, its severity, its words and its evidence. The words are the
numbers of the first word and of the word after the last one, such as `1-2`. -/
def shown (finding : Finding) : String × String × String × List (String × Datum) :=
  (finding.check, finding.severity.toString,
   ((finding.place.map fun found => s!"{found.span.start}-{found.span.stop}").getD ""),
   finding.evidence)

/-! ## The state at some words -/

/-- A text with two technical terms: the first one has its definition after its first use,
and the second one has no definition. -/
def late : String := "The machine works. A machine is a device. Each device has rules."

/-- A reading of that text. The reader finds the definition of the term `machine` in the
second sentence, and takes the term `device` as known. -/
def lateReading : Reading :=
  { reader
    units := [unit "u1" 0 3, { unit "d2" 4 9 with force := .define }, unit "u3" 10 14]
    answers := [(⟨⟨1⟩, .term, 1⟩, .given (.defined "d2")),
                (⟨⟨1⟩, .term, 8⟩, .given .background)] }

/-- The walk through that reading, for a profile with the background `background`. -/
def lateWalk (background : List String := []) : Walk :=
  walk late (lexicon ["machine", "device"]) lateReading background

-- The steps of a walk are the units in the order of the text, each with the state after it.
#guard (lateWalk.steps.map fun (unit, state) => (unit.id, state.defined)) =
  [("u1", []), ("d2", ["machine"]), ("u3", ["machine"])]
#guard lateWalk.last.defined = ["machine"]
#guard (walk late (lexicon []) { reader }).last = {}
-- The state at some words is the state after the last unit that starts at these words or
-- before them. A unit that starts at the words has them, so the state has what it does.
#guard (lateWalk.stateAt (place 1 2)).defined = []
#guard (lateWalk.stateAt (place 4 5)).defined = ["machine"]
#guard (lateWalk.stateAt (place 3 4)).defined = []
#guard (lateWalk.stateAt (place 14 15)).defined = ["machine"]
-- Words before each unit have the empty state, and words of a later paragraph have the last
-- state of the paragraphs before it.
#guard ((walk late (lexicon ["machine"]) { lateReading with units := lateReading.units.drop 1 }).stateAt
    (place 1 2)) = {}
#guard (lateWalk.stateAt (place 0 1 2)).defined = ["machine"]

/-! ## A term with no definition, and a definition after the first use -/

-- The first use of the term `machine` is before its definition: a warning at the use. The
-- term `device` has no definition, and the profile does not know it: an error at its first
-- use.
#guard (termFindings lateWalk).map shown =
  [("READ-TERM-LATE", "warn", "1-2", [("term", .text "machine"), ("unit", .text "d2")]),
   ("READ-TERM-UNDEF", "error", "8-9", [("term", .text "device")])]
#guard (termFindings lateWalk).map (·.message) =
  ["The text uses the term \"machine\" here, and it defines the term later, in the unit d2: " ++
     "p01 [4, 9) \"A machine is a device\".",
   "The text uses the term \"device\" and does not define it, and the term is not in the " ++
     "background of the profile sceptic."]
-- A finding rests on the reading, and it has the repairs of its check.
#guard (termFindings lateWalk).map (·.readers) = [["b1"], ["b1"]]
#guard (termFindings lateWalk).all fun finding => finding.repairs == repairsOf finding.check
#guard (termFindings lateWalk).all (!·.repairs.isEmpty)
-- A reader who knows a term needs no definition of it, before its first use or at all.
#guard ((termFindings (lateWalk ["machine"])).map (·.check)) = ["READ-TERM-UNDEF"]
#guard ((termFindings (lateWalk ["device"])).map (·.check)) = ["READ-TERM-LATE"]
#guard termFindings (lateWalk ["device", "machine"]) = []
-- A definition in the unit of the first use, or in a unit before it, is in time.
#guard ((termFindings (walk late (lexicon ["machine"])
    { lateReading with answers := [(⟨⟨1⟩, .term, 1⟩, .given (.defined "u1"))] })).map (·.check)) = []
#guard ((termFindings (walk "A machine is a device. The machine works." (lexicon ["machine"])
    { reader, units := [{ unit "d1" 0 5 with force := .define }, unit "u2" 6 9]
      answers := [(⟨⟨1⟩, .term, 1⟩, .given (.defined "d1"))] })).map (·.check)) = []
-- A use that the reading gives a sense to has no definition from this answer.
#guard ((termFindings (walk late (lexicon ["device"] [("device", ["tool", "plan"])])
    { lateReading with answers := [(⟨⟨1⟩, .term, 8⟩, .given (.sense "tool")),
                                   (⟨⟨1⟩, .term, 11⟩, .given (.sense "plan"))] })).map shown) =
  [("READ-TERM-UNDEF", "error", "8-9", [("term", .text "device")])]
-- A word that is not the term there is no use, and a use with no answer has no finding of
-- these checks: the open obligation is a finding of its own.
#guard termFindings (walk late (lexicon ["device"])
    { lateReading with answers := [(⟨⟨1⟩, .term, 8⟩, .na .otherSense)] }) = []
#guard termFindings (walk late (lexicon ["device"]) { lateReading with answers := [] }) = []
-- A term with senses has a question at each use. The first use with an answer is the use
-- that the check reads.
#guard ((termFindings (walk late (lexicon ["device"] [("device", ["tool", "plan"])])
    { lateReading with answers := [(⟨⟨1⟩, .term, 8⟩, .na .otherSense),
                                   (⟨⟨1⟩, .term, 11⟩, .given .background)] })).map shown) =
  [("READ-TERM-UNDEF", "error", "11-12", [("term", .text "device")])]

/-! ## Definitions that form a circle -/

/-- A text with two definitions: each uses the term of the other one. -/
def circular : String := "A cause is what produces an effect. An effect is what a cause produces."

/-- A reading of that text: each sentence defines its first term. -/
def circularReading : Reading :=
  { reader
    units := [{ unit "d1" 0 7 with force := .define }, { unit "d2" 8 15 with force := .define }]
    answers := [(⟨⟨1⟩, .term, 1⟩, .given (.defined "d1")),
                (⟨⟨1⟩, .term, 6⟩, .given (.defined "d2"))] }

-- The two definitions form a circle: one error, at the first of them. The term `effect` is
-- also in use before its definition.
#guard (termFindings (walk circular (lexicon ["cause", "effect"]) circularReading)).map shown =
  [("READ-TERM-LATE", "warn", "6-7", [("term", .text "effect"), ("unit", .text "d2")]),
   ("READ-TERM-CIRC", "error", "0-7", [("terms", .texts ["cause", "effect"])])]
#guard ((termFindings (walk circular (lexicon ["cause", "effect"]) circularReading)).map
    (·.message)).getLast? =
  some ("The definitions of the terms \"cause\" and \"effect\" form a circle: the definition " ++
        "of each term uses another term of the circle.")
-- A circle is a fault for each reader: the profile does not change it.
#guard ((termFindings (walk circular (lexicon ["cause", "effect"]) circularReading
    ["cause", "effect"])).map (·.check)) = ["READ-TERM-CIRC"]
-- A definition that uses a term with no definition in the text, or a term whose definition
-- does not lead back, is in no circle.
#guard !((termFindings (walk circular (lexicon ["cause", "effect"])
    { circularReading with answers := [(⟨⟨1⟩, .term, 1⟩, .given (.defined "d1")),
                                       (⟨⟨1⟩, .term, 6⟩, .given .background)] })).map
    (·.check)).contains "READ-TERM-CIRC"
#guard !((termFindings (walk "A cause is what produces an effect. An effect is a change."
    (lexicon ["cause", "effect"]) circularReading)).map (·.check)).contains "READ-TERM-CIRC"
-- A circle of three definitions is one finding, at the first definition, with its terms in
-- the order of their definitions.
#guard ((termFindings (walk "An x is one y. One y is one z. One z is one x."
    (lexicon ["x", "y", "z"])
    { reader
      units := [{ unit "d1" 0 5 with force := .define }, { unit "d2" 6 11 with force := .define },
                { unit "d3" 12 17 with force := .define }]
      answers := [(⟨⟨1⟩, .term, 1⟩, .given (.defined "d1")),
                  (⟨⟨1⟩, .term, 4⟩, .given (.defined "d2")),
                  (⟨⟨1⟩, .term, 10⟩, .given (.defined "d3"))] })).filter
    (·.check == "READ-TERM-CIRC")).map shown =
  [("READ-TERM-CIRC", "error", "0-5", [("terms", .texts ["x", "y", "z"])])]

/-! ## Two definitions of one term -/

/-- A text that defines one term two times. -/
def twice : String := "A cause is a maker. A cause is a goal."

/-- A reading of that text: each use of the term has its sense from the sentence of the
use. With `props`, each definition expresses a proposition of the map. -/
def twiceReading (first second : List String) : Reading :=
  { reader
    units := [{ unit "d1" 0 5 with force := .define, props := first },
              { unit "d2" 6 11 with force := .define, props := second }]
    answers := [(⟨⟨1⟩, .term, 1⟩, .given (.defined "d1")),
                (⟨⟨1⟩, .term, 7⟩, .given (.defined "d2"))]
    map := { props := [{ id := "D1", gloss := "A cause makes a thing." },
                       { id := "D2", gloss := "A cause is the goal of a thing." },
                       { id := "D3", gloss := "A cause makes a thing." }] } }

/-- The lexicon of that text: the term has two senses, so each use has a question. -/
def senses : Lexicon := lexicon ["cause"] [("cause", ["efficient", "final"])]

-- Two definitions of one term with two glosses: a warning at the second definition.
#guard (termFindings (walk twice senses (twiceReading ["D1"] ["D2"]))).map shown =
  [("READ-TERM-REDEF", "warn", "6-11",
    [("term", .text "cause"), ("first", .text "d1"), ("second", .text "d2")])]
#guard (termFindings (walk twice senses (twiceReading ["D1"] ["D2"]))).map (·.message) =
  ["The unit d2 defines the term \"cause\" again, and its definition is not that of the " ++
   "unit d1: p01 [0, 5) \"A cause is a maker\"."]
-- Two definitions with one proposition, or with two propositions that have one gloss, are
-- one definition that the text gives two times.
#guard termFindings (walk twice senses (twiceReading ["D1"] ["D1"])) = []
#guard termFindings (walk twice senses (twiceReading ["D1"] ["D3"])) = []
-- A definition with no proposition has its words as its gloss.
#guard ((termFindings (walk twice senses (twiceReading [] []))).map (·.check)) = ["READ-TERM-REDEF"]
#guard termFindings (walk "A cause is a maker. A cause is a maker." senses (twiceReading [] [])) = []
#guard ((termFindings (walk twice senses (twiceReading ["D1"] []))).map (·.check)) =
  ["READ-TERM-REDEF"]
-- A term with one definition has no such finding.
#guard termFindings (walk twice senses
    { twiceReading ["D1"] ["D2"] with
      answers := [(⟨⟨1⟩, .term, 1⟩, .given (.defined "d1")),
                  (⟨⟨1⟩, .term, 7⟩, .given (.sense "final"))] }) = []

/-! ## The repairs -/

-- Each check of this module has repairs, and no check is in the table two times.
#guard ["READ-TERM-UNDEF", "READ-TERM-LATE", "READ-TERM-CIRC", "READ-TERM-REDEF"].all fun check =>
  !(repairsOf check).isEmpty
#guard repairsOf "READ-NO-SUCH-CHECK" = []
#guard (repairs.map (·.1)).eraseDups.length = repairs.length
#guard repairs.all fun (_, texts) => texts.all (·.endsWith ".")

/-! ## The kernel evaluates the checks -/

example : (termFindings lateWalk).map (·.check) = ["READ-TERM-LATE", "READ-TERM-UNDEF"] := by
  decide +kernel
example : ((termFindings (walk circular (lexicon ["cause", "effect"]) circularReading)).map
    (·.check)) = ["READ-TERM-LATE", "READ-TERM-CIRC"] := by
  decide +kernel

end BarocoTest.State.Terms
