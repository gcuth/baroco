import Baroco.Counted
import Baroco.Oblig.Gen
import Baroco.Read.Reading
import Baroco.Read.Unit
import Baroco.Report.Finding

/-!
# Discharging obligations

A reading discharges an obligation either with an answer of the form its kind
requires, or with a reason from the kind's closed list. A reading's units
discharge `UNIT` obligations: any unit that shares a word with the
obligation's words will do.

Findings:

* `OBL-OPEN`, an error: an obligation with no answer, in a paragraph that the
  reading reads. `READ-COVER` reports open `UNIT` obligations, so this check
  skips them.
* `OBL-UNKNOWN`, a warning: an answer that matches no obligation of the
  document. The id may be wrong, or a later syntax annotation may have
  removed the obligation.
* `OBL-ANTE`, an error: the antecedent of a reference does not start before
  the word, and the answer does not mark the reference as cataphoric.
* `OBL-ORDER`, an error: the order in a `SCOPE` answer names a word that is
  not the first word of one of the obligation's scope-bearing items.
* `OBL-SENSE`, an error: a `TERM` answer names a sense that the lexicon does
  not assign to the obligation's term.

An open obligation that only its paragraph's syntax annotation raises also
rests on that annotation.

`tally` computes the counts for a report: for each kind, the number of
obligations, of reasons for no answer, and of obligations with no answer.

A reader can read part of a document: a reading reads the paragraphs where it
has a unit or an answer, and only obligations in those paragraphs can be open
for it.

The finding functions take the document's obligations as an argument, so
that a caller computes them once.
-/

namespace Baroco.Oblig

open Baroco.Source
open Baroco.Read
open Baroco.Report

/-- What a reading does with an obligation. -/
inductive State where
  /-- The reading answers the obligation. -/
  | answered
  /-- The reading says, with a reason, that the question does not apply. -/
  | na (reason : NaReason)
  /-- The reading has no answer of the form the kind requires. -/
  | unanswered
  deriving DecidableEq, Repr

/-- Whether an answer has the form of a kind: a reason from the kind's closed list, or a body
of the kind whose alternatives are all of the kind too. -/
def hasForm (kind : Kind) : Answer → Bool
  | .na reason => kind.naReasons.contains reason
  | .given body alts => body.kind == kind && alts.all (·.body.kind == kind)

/-- What a reading does with an obligation. A reading's units answer a `UNIT` obligation: any
unit that shares a word with it will do. -/
def stateOf (reading : Reading) (obligation : Obligation) : State :=
  if obligation.kind == .unit then
    if reading.units.any fun unit =>
        unit.place.para == obligation.para && unit.place.span.overlaps obligation.span
    then .answered else .unanswered
  else
    match (reading.answers.lookup obligation.key).filter (hasForm obligation.kind) with
    | some (.na reason) => .na reason
    | some (.given ..) => .answered
    | none => .unanswered

/-- Obligations among `obligations` that a reading must answer: those in the paragraphs it
reads. -/
def inScope (reading : Reading) (obligations : List Obligation) : List Obligation :=
  let scope := reading.scope
  obligations.filter fun obligation => scope.contains obligation.para

/-- Obligations among `obligations` that a reading leaves open: those in the paragraphs it
reads that have no answer. -/
def unanswered (reading : Reading) (obligations : List Obligation) : List Obligation :=
  (inScope reading obligations).filter fun obligation =>
    stateOf reading obligation == .unanswered

/-- Ids of the obligations that a reading leaves open, in the order of `obligations`. -/
def openIds (reading : Reading) (obligations : List Obligation) : List String :=
  (unanswered reading obligations).map (·.id)

/-- Paragraphs that a reading reads and that have an obligation with no answer, in text order,
each with the number of such obligations. `found` holds the document's obligations. Such a
paragraph is blocked for tiers T3 and T4: the reading does not say enough about its words. -/
def blockedParas (doc : Doc) (found : Asked) (reading : Reading) : List (ParaId × Nat) :=
  let left := unanswered reading found.obligations
  doc.blocks.filterMap fun block =>
    let count := (left.filter (·.para == block.id)).length
    if count == 0 then none else some (block.id, count)

/-- Paragraphs of a document that a reading reads, in text order. -/
def readParas (blocks : List Block) (reading : Reading) : List ParaId :=
  let scope := reading.scope
  (blocks.filter fun block => scope.contains block.id).map (·.id)

/-- One line of tool text that says which paragraphs of a document a reading reads. -/
def scopeLine (blocks : List Block) (reading : Reading) : String :=
  let read := (readParas blocks reading).map (·.toString)
  let withWords := (blocks.filter (!·.words.isEmpty)).length
  if read.isEmpty then "The reading has no unit and no answer."
  else if read.length == withWords then "The reading has units or answers for each paragraph."
  else
    s!"The reading has units or answers for {read.length} of " ++
    s!"{counted withWords "paragraph"}: {", ".intercalate read}."

/-- Builds a finding about the discharge of an obligation. -/
private def fault (check : String) (severity : Severity) (readers : List String)
    (place : Option Place) (message : String) (evidence : List (String × Datum))
    (repair : String) : Finding :=
  { check, severity, place, message, evidence, repairs := [repair], readers }

/-- `OBL-OPEN` findings: every obligation of a kind other than `UNIT` with no answer, in a
paragraph that the reading reads, in text order. `found` holds the document's obligations. -/
def openFindings (doc : Doc) (reading : Reading) (found : Asked) : List Finding :=
  ((unanswered reading found.obligations).filter (·.kind != .unit)).map fun obligation =>
      let rests := if found.bySyntax.contains obligation.id then
          (doc.readerOf obligation.para).toList
        else []
      fault "OBL-OPEN" .error (reading.reader.id :: rests).eraseDups
        (some ⟨obligation.para, obligation.span⟩)
        (s!"This obligation of the kind {obligation.kind.name} has no answer: " ++
         obligation.question)
        [("obligation", .text obligation.id), ("kind", .text obligation.kind.name)]
        "Give an answer with the id of the obligation, or a reason for no answer."

/-- First word of the obligation with key `key`, as a place, if the document has that word. -/
private def wordOf (doc : Doc) (key : Key) : Option Place :=
  (doc.paras.find? (·.block.id == key.para)).bind fun para =>
    if key.word < para.words.length then some ⟨key.para, ⟨key.word, key.word + 1⟩⟩ else none

/-- `OBL-UNKNOWN` findings: every answer whose id matches no obligation of the document. Units
answer `UNIT` obligations, so an answer to one is reported too. `obligations` are the
document's obligations. -/
def unknownFindings (doc : Doc) (reading : Reading) (obligations : List Obligation) :
    List Finding :=
  (reading.answers.filter fun (key, _) =>
    key.kind == .unit || !obligations.any (·.key == key)).map fun (key, _) =>
      fault "OBL-UNKNOWN" .warn [reading.reader.id] (wordOf doc key)
        (s!"The answer to {key.toString} is an answer to no obligation: the document has no " ++
         "obligation with this id.")
        [("obligation", .text key.toString)]
        "Call obligations for the ids, and correct the id or remove the answer."

/-- Words that a body gives as the antecedent of a reference, unless the answer marks the
reference as cataphoric. -/
private def antecedent : Body → Option Place
  | .reference (.bound ante) false => some ante
  | .reference (.discourse words) false => some words
  | _ => none

/-- `OBL-ANTE` findings: an answer, or one of its alternatives, whose antecedent does not
start before the obligation's first word. `obligations` are the document's obligations. -/
def anteFindings (doc : Doc) (reading : Reading) (obligations : List Obligation) :
    List Finding :=
  let order := doc.paras.map (·.block.id)
  obligations.flatMap fun obligation =>
    match reading.answers.lookup obligation.key with
    | none => []
    | some answer =>
      ((answer.bodies.filterMap antecedent).eraseDups.filter fun ante =>
        !ante.startsBefore order ⟨obligation.para, obligation.span⟩).map fun ante =>
          fault "OBL-ANTE" .error [reading.reader.id] (some ⟨obligation.para, obligation.span⟩)
            (s!"The antecedent of this answer is the words [{ante.span.start}, " ++
             s!"{ante.span.stop}) of {ante.para}, which do not start before the word. An " ++
             "antecedent starts before its word, unless the answer has the flag cataphoric.")
            [("obligation", .text obligation.id), ("para", .text ante.para.toString),
             ("start", .count ante.span.start), ("stop", .count ante.span.stop)]
            "Correct the antecedent, or give the flag cataphoric."

/-- Words of the order that a body gives. -/
private def orderOf : Body → Option (List Nat)
  | .order words => some words
  | _ => none

/-- `OBL-ORDER` findings: an answer to a `SCOPE` obligation, or one of its alternatives, whose
order names a word that is not the first word of one of the obligation's scope-bearing items.
`obligations` are the document's obligations. -/
def orderFindings (reading : Reading) (obligations : List Obligation) : List Finding :=
  (obligations.filter (·.kind == .scope)).flatMap fun obligation =>
    let items := obligation.items.map (·.start)
    let listed (words : List Nat) : String := ", ".intercalate (words.map toString)
    match reading.answers.lookup obligation.key with
    | none => []
    | some answer =>
      ((answer.bodies.filterMap orderOf).eraseDups.filter fun order =>
        !order.all items.contains).map fun order =>
          fault "OBL-ORDER" .error [reading.reader.id] (some ⟨obligation.para, obligation.span⟩)
            (s!"The order {listed order} of this answer names a word that is no " ++
             "scope-bearing item of the sentence. The first words of the items are: " ++
             s!"{listed items}.")
            [("obligation", .text obligation.id), ("order", .texts (order.map toString)),
             ("items", .texts (items.map toString))]
            "Give an order of the first words of two items or more."

/-- Id of the sense that a body gives. -/
private def senseOf : Body → Option String
  | .sense id => some id
  | _ => none

/-- `OBL-SENSE` findings: an answer to a `TERM` obligation, or one of its alternatives, that
names a sense the lexicon does not assign to the obligation's term. `obligations` are the
document's obligations. -/
def senseFindings (reading : Reading) (obligations : List Obligation) : List Finding :=
  (obligations.filter (·.kind == .term)).flatMap fun obligation =>
    let senses := obligation.origin.senses
    let term := obligation.origin.termKey.getD ""
    match reading.answers.lookup obligation.key with
    | none => []
    | some answer =>
      ((answer.bodies.filterMap senseOf).eraseDups.filter fun id => !senses.contains id).map
        fun id =>
          fault "OBL-SENSE" .error [reading.reader.id] (some ⟨obligation.para, obligation.span⟩)
            (s!"The sense \"{id}\" of this answer is no sense of the term \"{term}\". " ++
             (if senses.isEmpty then "The lexicon gives no senses to this term."
              else s!"The senses of the term are: {", ".intercalate senses}."))
            [("obligation", .text obligation.id), ("sense", .text id), ("senses", .texts senses)]
            "Give a sense of the term, or an answer of the type defined or background."

/-- Findings on how a reading discharges a document's obligations: obligations with no
answer, antecedents that do not precede their words, orders that name no item, senses that a
term does not have, and answers to no obligation. -/
def dischargeFindings (doc : Doc) (reading : Reading) : List Finding :=
  let found := asked doc
  openFindings doc reading found ++ anteFindings doc reading found.obligations ++
    orderFindings reading found.obligations ++ senseFindings reading found.obligations ++
    unknownFindings doc reading found.obligations

/-- A reading's counts for one kind of obligation. -/
structure Tally where
  /-- The kind. -/
  kind : Kind
  /-- Number of obligations of the kind. -/
  total : Nat
  /-- Number of them with a reason for no answer. -/
  na : Nat
  /-- Number of them with no answer. -/
  unanswered : Nat
  deriving DecidableEq, Repr

/-- A reading's counts for a document's obligations, for every kind that has at least one
obligation. -/
def tally (obligations : List Obligation) (reading : Reading) : List Tally :=
  let states := obligations.map fun obligation =>
    (obligation.kind, stateOf reading obligation)
  Kind.all.filterMap fun kind =>
    let own := (states.filter (·.1 == kind)).map (·.2)
    if own.isEmpty then none
    else some {
      kind, total := own.length
      na := (own.filter fun state => state != .answered && state != .unanswered).length
      unanswered := (own.filter (· == .unanswered)).length }

end Baroco.Oblig
