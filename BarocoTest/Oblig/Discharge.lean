import Baroco.Oblig.Discharge
import Baroco.Read.Unit

/-!
# Tests for `Baroco.Oblig.Discharge`
-/

namespace BarocoTest.Oblig.Discharge

open Baroco
open Baroco.Source
open Baroco.Syntax
open Baroco.Oblig
open Baroco.Read
open Baroco.Report

/-- The lexicon of the tests: the triggers that the worked example needs. -/
def lexicon : Lexicon :=
  { classes := []
    triggers := [{ kind := .ref, forms := ["it"] },
                 { kind := .ref, forms := ["that"], narrow := [.pron, .det] },
                 { kind := .conn, forms := ["so"] }, { kind := .conn, forms := ["if"] },
                 { kind := .conn, forms := ["therefore"] },
                 { kind := .conn, forms := ["before"], narrow := [.sconj, .cconj] },
                 { kind := .stance, forms := ["surely"] }] }

/-- The paragraph of the worked example of the specification, appendix C, and a second
paragraph. -/
def text : String :=
  "Every event has a cause. So there is something that caused every event. " ++
  "If something caused every event, it existed before anything else. " ++
  "Therefore something existed before anything else.\n\nSurely it follows."

/-- The document of the tests, with no syntax annotation. -/
def doc : Doc := Doc.of (segment text.toList) lexicon

/-- A place of a paragraph. -/
def place (start stop : Nat) (para : Nat := 1) : Place := ⟨⟨para⟩, ⟨start, stop⟩⟩

/-- A unit that the author asserts in the root context. -/
def unit (id : String) (start stop : Nat) (para : Nat := 1) : TextUnit :=
  { id, place := place start stop para, force := .assert, holder := .author, ctx := .root }

/-- The reading of the document by the reader `b1`: the reading of the worked example, and
the answers for the second paragraph. -/
def reading : Reading :=
  { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text, .words] }
    units := [unit "u1" 0 5, unit "u2" 7 14, unit "u3" 15 26, unit "u4" 28 33, unit "u5" 1 3 2]
    answers :=
      [(⟨⟨1⟩, .conn, 6⟩, .given (.inference ["u1"] "u2" .deductive)),
       (⟨⟨1⟩, .conn, 15⟩,
        .given (.relation .condition [.words (place 16 20)] (.words (place 21 26)))),
       (⟨⟨1⟩, .ref, 21⟩, .given (.reference (.bound (place 16 17)))),
       (⟨⟨1⟩, .conn, 27⟩, .given (.inference ["u2", "u3"] "u4" .deductive)),
       (⟨⟨2⟩, .stance, 0⟩, .given (.support [])),
       (⟨⟨2⟩, .ref, 1⟩, .given (.reference (.discourse (place 27 34))))] }

/-- The reading with another answer to the obligation with the key `key`, or with no answer
to it. -/
def answering (key : Key) (answer : Option Answer) : Reading :=
  { reading with answers := (reading.answers.filter (·.1 != key)) ++ (answer.map (key, ·)).toList }

/-- The check, the severity, the place and the message of each finding of the discharge. -/
def found (document : Doc) (subject : Reading) :
    List (String × String × Option (Nat × Nat × Nat) × String) :=
  (dischargeFindings document subject).map fun finding =>
    (finding.check, toString finding.severity,
     finding.place.map (fun at_ => (at_.para.number, at_.span.start, at_.span.stop)),
     finding.message)

/-- The ids of the obligations of a document that a reading leaves open. -/
def left (document : Doc) (subject : Reading) : List String :=
  ((gen document).obligations.filter fun obligation =>
    stateOf subject obligation == .unanswered).map (·.id)

/-! ## A reading that answers each obligation -/

#guard (gen doc).obligations.length = 11
#guard dischargeFindings doc reading = [] && left doc reading = []
#guard ((gen doc).obligations.map (stateOf reading)).all (· == .answered)

/-! ## An obligation with no answer -/

#guard found doc (answering ⟨⟨1⟩, .ref, 21⟩ none) ==
  [("OBL-OPEN", "error", some (1, 21, 22),
    "This obligation of the kind REF has no answer: What does \"it\" refer to?")]
#guard ((dischargeFindings doc (answering ⟨⟨1⟩, .ref, 21⟩ none)).map fun finding =>
    (finding.evidence, finding.repairs, finding.readers)) =
  [([("obligation", .text "O:p01:REF:21"), ("kind", .text "REF")],
    ["Give an answer with the id of the obligation, or a reason for no answer."], ["b1"])]
-- The check asks for the paragraphs that the reading reads only. A reading of the first
-- paragraph has no open obligation in the second one.
#guard found doc { reading with units := reading.units.take 4, answers := reading.answers.take 4 } = []
#guard (found doc { reading with units := reading.units.take 4, answers := reading.answers.take 3 }).map
    (fun item => (item.1, item.2.2.1)) = [("OBL-OPEN", some (1, 27, 28))]
#guard found doc { reader := reading.reader } = []
-- The obligations with no answer are in the order of the text.
#guard (found doc { reading with answers := [] }).map (fun item => (item.1, item.2.2.1)) =
  [("OBL-OPEN", some (1, 6, 7)), ("OBL-OPEN", some (1, 15, 16)), ("OBL-OPEN", some (1, 21, 22)),
   ("OBL-OPEN", some (1, 27, 28)), ("OBL-OPEN", some (2, 0, 1)), ("OBL-OPEN", some (2, 1, 2))]
-- The units of a reading answer an obligation of the kind `UNIT`: the check `READ-COVER`
-- reports a sentence with no unit, and this check does not.
#guard left doc { reading with units := reading.units.filter (·.id != "u2") } = ["O:p01:UNIT:6"]
#guard dischargeFindings doc { reading with units := reading.units.filter (·.id != "u2") } = []

/-! ## A reason for no answer, and an answer of another form -/

-- A reason of the closed list of the kind discharges the obligation.
#guard stateOf (answering ⟨⟨1⟩, .ref, 21⟩ (some (.na .otherSense)))
    { kind := .ref, para := ⟨1⟩, span := ⟨21, 22⟩, question := "", origin := .sentence } =
  .na .otherSense
#guard found doc (answering ⟨⟨1⟩, .ref, 21⟩ (some (.na .otherSense))) = []
-- A connective has no other sense: its relation is then `none`.
#guard left doc (answering ⟨⟨1⟩, .conn, 6⟩ (some (.na .otherSense))) = ["O:p01:CONN:6"]
#guard left doc (answering ⟨⟨1⟩, .conn, 6⟩ (some (.na .quoted))) = []
#guard left doc (answering ⟨⟨1⟩, .conn, 6⟩ (some (.given .unrelated))) = []
-- An answer of the form of another kind does not discharge an obligation, and so does an
-- answer with such an alternative.
#guard left doc (answering ⟨⟨1⟩, .conn, 6⟩ (some (.given (.reference .generic)))) = ["O:p01:CONN:6"]
#guard left doc (answering ⟨⟨1⟩, .conn, 6⟩ (some (.given .unrelated
    [{ body := .support [], status := .live }]))) = ["O:p01:CONN:6"]

/-! ## An answer to no obligation -/

#guard found doc (answering ⟨⟨1⟩, .ref, 3⟩ (some (.given (.reference .generic)))) ==
  [("OBL-UNKNOWN", "warn", some (1, 3, 4),
    "The answer to O:p01:REF:3 is an answer to no obligation: the document has no obligation " ++
    "with this id.")]
-- The paragraph or the word of such an answer can be no part of the document.
#guard (found doc (answering ⟨⟨9⟩, .ref, 0⟩ (some (.given (.reference .generic))))).map
    (fun item => (item.1, item.2.2.1)) = [("OBL-UNKNOWN", none)]
#guard (found doc (answering ⟨⟨2⟩, .ref, 40⟩ (some (.given (.reference .generic))))).map
    (fun item => (item.1, item.2.2.1)) = [("OBL-UNKNOWN", none)]
#guard (found doc (answering ⟨⟨1⟩, .unit, 0⟩ (some (.given (.support []))))).map (·.1) =
  ["OBL-UNKNOWN"]

/-! ## The antecedent of a reference -/

-- An antecedent starts before its word.
#guard found doc (answering ⟨⟨1⟩, .ref, 21⟩ (some (.given (.reference (.bound (place 28 29)))))) ==
  [("OBL-ANTE", "error", some (1, 21, 22),
    "The antecedent of this answer is the words [28, 29) of p01, which do not start before " ++
    "the word. An antecedent starts before its word, unless the answer has the flag " ++
    "cataphoric.")]
#guard found doc (answering ⟨⟨1⟩, .ref, 21⟩ (some (.given (.reference (.bound (place 21 22)))))) != []
-- The flag `cataphoric` says that the antecedent comes after the word.
#guard found doc (answering ⟨⟨1⟩, .ref, 21⟩
    (some (.given (.reference (.bound (place 28 29)) (cataphoric := true))))) = []
-- A word of a later paragraph can point at words of an earlier paragraph, and not the other
-- way.
#guard found doc reading = []
#guard (found doc (answering ⟨⟨1⟩, .ref, 21⟩
    (some (.given (.reference (.discourse (place 0 3 2))))))).map (·.1) = ["OBL-ANTE"]
-- An alternative has an antecedent too.
#guard (found doc (answering ⟨⟨1⟩, .ref, 21⟩ (some (.given (.reference (.bound (place 16 17)))
    [{ body := .reference (.bound (place 30 31)), status := .live }])))).map (·.1) = ["OBL-ANTE"]

/-! ## An obligation that rests on a syntax annotation -/

/-- The document of `We know that it holds.` where the reader `s1` gave the words the parts
of speech `tags`. The second word is the root. -/
def tagged (tags : List Upos) : Doc :=
  let blocks := segment "We know that it holds.".toList
  Doc.of blocks lexicon <| blocks.map fun block =>
    let typed : List Row := (block.words.zip tags).map fun (word, upos) =>
      { word := word.index, sentence := 0, form := word.form, lemma := word.form, upos
        features := [], head := if word.index == 1 then none else some 1
        relation := if word.index == 1 then .root else .dep }
    (block.id, { reader := "s1", rows := typed })

-- An open obligation of a narrow form rests on the reading and on the annotation that gave
-- the form its part of speech.
#guard ((dischargeFindings (tagged [.pron, .verb, .pron, .pron, .verb, .punct])
    { reader := reading.reader, units := [unit "u1" 0 5] }).map fun finding =>
      (finding.place.map (·.span.start), finding.readers)) =
  [(some 2, ["b1", "s1"]), (some 3, ["b1"])]

/-! ## The order of an answer of the kind `SCOPE` -/

/-- The document of the tests with scope-bearing forms in its lexicon. Each sentence of the
first paragraph then raises an order of scope. -/
def bearing : Doc :=
  Doc.of (segment text.toList)
    { lexicon with
      triggers := lexicon.triggers ++
        [{ kind := .quant, forms := ["every"] }, { kind := .scope, forms := ["something"] },
         { kind := .scope, forms := ["anything"] }, { kind := .scope, forms := ["if"] },
         { kind := .scope, forms := ["a"], weak := true }] }

/-- The findings of the orders of a reading with the answers `answers`: the check, the
severity, the place and the message of each. -/
def orders (answers : List (Key × Answer)) :
    List (String × String × Option (Nat × Nat × Nat) × String) :=
  (orderFindings { reading with answers } (gen bearing).obligations).map fun finding =>
    (finding.check, toString finding.severity,
     finding.place.map (fun at_ => (at_.para.number, at_.span.start, at_.span.stop)),
     finding.message)

-- An order names items of its obligation by their first words: each item, or some of them.
#guard orders [(⟨⟨1⟩, .scope, 0⟩, .given (.order [0, 3])),
               (⟨⟨1⟩, .scope, 15⟩, .given (.order [15, 16, 18, 24])),
               (⟨⟨1⟩, .scope, 27⟩, .given (.order [31, 28]))] = []
#guard orders [(⟨⟨1⟩, .scope, 15⟩, .given (.order [16, 18]))] = []
-- A word that is the first word of no item of the obligation is a fault of the answer.
#guard (orders [(⟨⟨1⟩, .scope, 0⟩, .given (.order [0, 4]))]).map
    (fun (check, severity, at_, _) => (check, severity, at_)) =
  [("OBL-ORDER", "error", some (1, 0, 6))]
#guard (orders [(⟨⟨1⟩, .scope, 0⟩, .given (.order [0, 4]))]).map (·.2.2.2) =
  ["The order 0, 4 of this answer names a word that is no scope-bearing item of the " ++
   "sentence. The first words of the items are: 0, 3."]
-- The item of another sentence is no item of the obligation.
#guard (orders [(⟨⟨1⟩, .scope, 0⟩, .given (.order [0, 9]))]).map (·.1) = ["OBL-ORDER"]
-- The order of an alternative has the same rule. Two bodies with one order have one finding.
#guard (orders [(⟨⟨1⟩, .scope, 0⟩,
    .given (.order [0, 3]) [{ body := .order [3, 1], status := .live }])]).map (·.2.2.2) =
  ["The order 3, 1 of this answer names a word that is no scope-bearing item of the " ++
   "sentence. The first words of the items are: 0, 3."]
#guard (orders [(⟨⟨1⟩, .scope, 0⟩,
    .given (.order [0, 4]) [{ body := .order [0, 4], status := .remote }])]).length = 1
-- A reason for no answer has no order, and an answer to no obligation is no fault here.
#guard orders [(⟨⟨1⟩, .scope, 0⟩, .na .otherSense), (⟨⟨1⟩, .scope, 1⟩, .given (.order [7, 8]))] = []
-- The finding names the obligation, the order and the items, and it rests on the reading.
#guard (orderFindings { reading with answers := [(⟨⟨1⟩, .scope, 0⟩, .given (.order [4, 0]))] }
    (gen bearing).obligations).map (fun finding => (finding.evidence, finding.readers)) =
  [([("obligation", .text "O:p01:SCOPE:0"), ("order", .texts ["4", "0"]),
     ("items", .texts ["0", "3"])], ["b1"])]
-- An order is an answer of the form of the kind, and the fault is a finding of the discharge.
#guard ((gen bearing).obligations.filter (·.kind == .scope)).map
    (stateOf { reading with answers := [(⟨⟨1⟩, .scope, 0⟩, .given (.order [0, 4])),
                                        (⟨⟨1⟩, .scope, 6⟩, .na .quoted),
                                        (⟨⟨1⟩, .scope, 15⟩, .given (.modality .deontic))] }) =
  [.answered, .na .quoted, .unanswered, .unanswered]
#guard ((dischargeFindings bearing
    { reading with answers := [(⟨⟨1⟩, .scope, 0⟩, .given (.order [0, 4]))] }).map
    (·.check)).contains "OBL-ORDER"
#guard !((dischargeFindings bearing
    { reading with answers := [(⟨⟨1⟩, .scope, 0⟩, .given (.order [0, 3]))] }).map
    (·.check)).contains "OBL-ORDER"

/-! ## The sense of an answer of the kind `TERM` -/

/-- The document of the tests with the technical term `event`. With `senses`, the lexicon
gives these senses to the term. -/
def termed (senses : List String) : Doc :=
  Doc.of (segment text.toList)
    { lexicon with
      register := [("event", .technical)]
      senses := if senses.isEmpty then [] else [("event", senses)] }

/-- The messages of the findings of the senses of a reading with the answers `answers`, for
the document with the senses `senses` of the term. -/
def senseFaults (senses : List String) (answers : List (Key × Answer)) : List String :=
  (senseFindings { reading with answers } (gen (termed senses)).obligations).map (·.message)

-- A term with senses raises a question at each use, and a term with no senses at its first
-- use only.
#guard ((gen (termed ["happening", "outcome"])).obligations.filter (·.kind == .term)).map (·.id) =
  ["O:p01:TERM:1", "O:p01:TERM:13", "O:p01:TERM:19"]
#guard ((gen (termed [])).obligations.filter (·.kind == .term)).map (·.id) = ["O:p01:TERM:1"]
-- An answer can name a sense that the lexicon gives to the term. Each other form of answer
-- names no sense.
#guard senseFaults ["happening", "outcome"]
    [(⟨⟨1⟩, .term, 1⟩, .given (.sense "happening")),
     (⟨⟨1⟩, .term, 13⟩, .given (.sense "outcome") [{ body := .sense "happening", status := .live }]),
     (⟨⟨1⟩, .term, 19⟩, .given .background)] = []
-- A sense that the term does not have is a fault of the answer, also in an alternative.
#guard senseFaults ["happening", "outcome"] [(⟨⟨1⟩, .term, 1⟩, .given (.sense "result"))] =
  ["The sense \"result\" of this answer is no sense of the term \"event\". The senses of the " ++
   "term are: happening, outcome."]
#guard (senseFaults ["happening", "outcome"]
    [(⟨⟨1⟩, .term, 1⟩, .given .background [{ body := .sense "result", status := .remote }])]).length
  = 1
-- A term with no senses in the lexicon has no sense to name.
#guard senseFaults [] [(⟨⟨1⟩, .term, 1⟩, .given (.sense "happening"))] =
  ["The sense \"happening\" of this answer is no sense of the term \"event\". The lexicon " ++
   "gives no senses to this term."]
-- The finding is an error at the word of the obligation, and it is a finding of the discharge.
#guard (senseFindings { reading with answers := [(⟨⟨1⟩, .term, 1⟩, .given (.sense "result"))] }
    (gen (termed ["happening", "outcome"])).obligations).map
    (fun finding => (finding.check, toString finding.severity, finding.readers,
      finding.place.map (·.span))) =
  [("OBL-SENSE", "error", ["b1"], some ⟨1, 2⟩)]
#guard ((dischargeFindings (termed ["happening", "outcome"])
    { reading with answers := [(⟨⟨1⟩, .term, 1⟩, .given (.sense "result"))] }).map
    (·.check)).contains "OBL-SENSE"

/-! ## The numbers of a reading -/

-- For each kind with an obligation: the number of obligations, of reasons for no answer, and
-- of obligations with no answer.
#guard (tally (gen doc).obligations reading).map (fun item => (item.kind.name, item.total, item.na, item.unanswered)) =
  [("UNIT", 5, 0, 0), ("REF", 2, 0, 0), ("CONN", 3, 0, 0), ("STANCE", 1, 0, 0)]
#guard (tally (gen doc).obligations (answering ⟨⟨1⟩, .ref, 21⟩ (some (.na .quoted)))).map
    (fun item => (item.kind.name, item.total, item.na, item.unanswered)) =
  [("UNIT", 5, 0, 0), ("REF", 2, 1, 0), ("CONN", 3, 0, 0), ("STANCE", 1, 0, 0)]
#guard (tally (gen doc).obligations { reader := reading.reader }).map
    (fun item => (item.kind.name, item.total, item.na, item.unanswered)) =
  [("UNIT", 5, 0, 5), ("REF", 2, 0, 2), ("CONN", 3, 0, 3), ("STANCE", 1, 0, 1)]

/-! ## The units of a reading and the obligations of the kind `UNIT` -/

/-- Some sets of units of the first paragraph. -/
def samples : List (List TextUnit) :=
  [[], reading.units, reading.units.take 2, [unit "u1" 4 8], [unit "u1" 0 34, unit "u2" 0 3 2],
   [unit "u1" 5 6], [unit "u1" 33 34, unit "u2" 2 3 2]]

/-- The obligations of the kind `UNIT` of a document in the paragraphs that a reading with
some units reads, and that the units do not answer. -/
def openUnits (document : Doc) (units : List TextUnit) : List String :=
  let subject : Reading := { reader := reading.reader, units }
  ((inScope subject (gen document).obligations).filter fun obligation =>
    obligation.kind == .unit && stateOf subject obligation == .unanswered).map (·.id)

-- The check `READ-COVER` has a finding of a gap exactly when an obligation of the kind `UNIT`
-- is open in a paragraph that the reading reads.
#guard samples.all fun units =>
  (gapFindings doc { reader := reading.reader, units }).isEmpty == (openUnits doc units).isEmpty
#guard samples.all fun units =>
  (gapFindings (tagged [.pron, .verb, .sconj, .pron, .verb, .punct])
    { reader := reading.reader, units }).isEmpty ==
  (openUnits (tagged [.pron, .verb, .sconj, .pron, .verb, .punct]) units).isEmpty
#guard openUnits doc [unit "u1" 4 8] = ["O:p01:UNIT:15", "O:p01:UNIT:27"]

/-! ## The kernel evaluates the discharge -/

example : left doc (answering ⟨⟨1⟩, .ref, 21⟩ none) = ["O:p01:REF:21"] := by
  decide +kernel

example : (orders [(⟨⟨1⟩, .scope, 0⟩, .given (.order [0, 4]))]).map (·.1) = ["OBL-ORDER"] := by
  decide +kernel

end BarocoTest.Oblig.Discharge
