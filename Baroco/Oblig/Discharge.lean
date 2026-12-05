import Baroco.Counted
import Baroco.Oblig.Gen
import Baroco.Read.Reading
import Baroco.Read.Unit
import Baroco.Report.Finding

/-!
# The discharge of the obligations by a reading

A reading discharges an obligation with an answer of the form of its kind, or
with a reason from the closed list of the kind (the specification, sections
8.1 and 8.3). The units of a reading discharge an obligation of the kind
`UNIT`: a unit that shares a word with the words of the obligation.

The findings:

* `OBL-OPEN`, an error: an obligation with no answer, in a paragraph that the
  reading reads. The check `READ-COVER` reports an open obligation of the
  kind `UNIT`, so this check does not.
* `OBL-UNKNOWN`, a warning: an answer to no obligation of the document. The
  id can be wrong, or a later syntax annotation removed the obligation.
* `OBL-ANTE`, an error: the antecedent of a reference does not start before
  the word, and the answer does not say that the reference is cataphoric.
* `OBL-ORDER`, an error: the order of an answer of the kind `SCOPE` names a
  word that is not the first word of a scope-bearing item of the obligation.
* `OBL-SENSE`, an error: an answer of the kind `TERM` names a sense that the
  lexicon does not give to the term of the obligation.

An open obligation that only the syntax annotation of its paragraph raises
rests on that annotation too.

`tally` gives the numbers for a report: for each kind, the obligations, the
reasons for no answer, and the obligations with no answer.

A reader can read a part of a document: the reading reads the paragraphs in
which it has a unit or an answer, and only an obligation of these paragraphs
can be open for it.

The functions of the findings take the obligations of the document, so that a
caller computes them one time.
-/

namespace Baroco.Oblig

open Baroco.Source
open Baroco.Read
open Baroco.Report

/-- What a reading does with an obligation. -/
inductive State where
  /-- The reading answers the obligation. -/
  | answered
  /-- The reading says that the question does not apply, with a reason. -/
  | na (reason : NaReason)
  /-- The reading has no answer of the form of the kind. -/
  | unanswered
  deriving DecidableEq, Repr

/-- Does an answer have the form of a kind: a reason of the closed list of the kind, or a
body of the kind whose alternatives are of the kind too? -/
def hasForm (kind : Kind) : Answer → Bool
  | .na reason => kind.naReasons.contains reason
  | .given body alts => body.kind == kind && alts.all (·.body.kind == kind)

/-- What a reading does with an obligation. The units of the reading answer an obligation of
the kind `UNIT`: a unit that shares a word with its words. -/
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

/-- The obligations among `obligations` that a reading must answer: those of the paragraphs
that it reads. -/
def inScope (reading : Reading) (obligations : List Obligation) : List Obligation :=
  let scope := reading.scope
  obligations.filter fun obligation => scope.contains obligation.para

/-- The obligations among `obligations` that a reading leaves open: those of the paragraphs
that it reads, with no answer. -/
def unanswered (reading : Reading) (obligations : List Obligation) : List Obligation :=
  (inScope reading obligations).filter fun obligation =>
    stateOf reading obligation == .unanswered

/-- The ids of the obligations that a reading leaves open, in the order of `obligations`. -/
def openIds (reading : Reading) (obligations : List Obligation) : List String :=
  (unanswered reading obligations).map (·.id)

/-- The paragraphs that a reading reads and that have an obligation with no answer, in the
order of the text, each with the number of these obligations. `found` has the obligations
of the document. Such a paragraph is blocked for the tiers T3 and T4 (the specification,
section 8.3): the reading does not say enough about its words. -/
def blockedParas (doc : Doc) (found : Asked) (reading : Reading) : List (ParaId × Nat) :=
  let left := unanswered reading found.obligations
  doc.blocks.filterMap fun block =>
    let count := (left.filter (·.para == block.id)).length
    if count == 0 then none else some (block.id, count)

/-- The paragraphs of a document that a reading reads, in the order of the text. -/
def readParas (blocks : List Block) (reading : Reading) : List ParaId :=
  let scope := reading.scope
  (blocks.filter fun block => scope.contains block.id).map (·.id)

/-- What a reading reads of a document, as a line of the text of a tool. -/
def scopeLine (blocks : List Block) (reading : Reading) : String :=
  let read := (readParas blocks reading).map (·.toString)
  let withWords := (blocks.filter (!·.words.isEmpty)).length
  if read.isEmpty then "The reading has no unit and no answer."
  else if read.length == withWords then "The reading has units or answers for each paragraph."
  else
    s!"The reading has units or answers for {read.length} of " ++
    s!"{counted withWords "paragraph"}: {", ".intercalate read}."

/-- A finding of the discharge of an obligation. -/
private def fault (check : String) (severity : Severity) (readers : List String)
    (place : Option Place) (message : String) (evidence : List (String × Datum))
    (repair : String) : Finding :=
  { check, severity, place, message, evidence, repairs := [repair], readers }

/-- The findings of `OBL-OPEN`: each obligation of a kind other than `UNIT` with no answer,
in a paragraph that the reading reads, in the order of the text. `found` has the obligations
of the document. -/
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

/-- The first word of the obligation of a key, as a place, if the document has this word. -/
private def wordOf (doc : Doc) (key : Key) : Option Place :=
  (doc.paras.find? (·.block.id == key.para)).bind fun para =>
    if key.word < para.words.length then some ⟨key.para, ⟨key.word, key.word + 1⟩⟩ else none

/-- The findings of `OBL-UNKNOWN`: each answer whose id is the id of no obligation of the
document. The units answer an obligation of the kind `UNIT`, so an answer to one is such an
answer too. `obligations` are the obligations of the document. -/
def unknownFindings (doc : Doc) (reading : Reading) (obligations : List Obligation) :
    List Finding :=
  (reading.answers.filter fun (key, _) =>
    key.kind == .unit || !obligations.any (·.key == key)).map fun (key, _) =>
      fault "OBL-UNKNOWN" .warn [reading.reader.id] (wordOf doc key)
        (s!"The answer to {key.toString} is an answer to no obligation: the document has no " ++
         "obligation with this id.")
        [("obligation", .text key.toString)]
        "Call obligations for the ids, and correct the id or remove the answer."

/-- The words that a body gives as the antecedent of a reference, if the answer does not say
that the reference is cataphoric. -/
private def antecedent : Body → Option Place
  | .reference (.bound ante) false => some ante
  | .reference (.discourse words) false => some words
  | _ => none

/-- The findings of `OBL-ANTE`: an answer, or an alternative of it, whose antecedent does not
start before the first word of the obligation. `obligations` are the obligations of the
document. -/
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

/-- The words of the order that a body gives. -/
private def orderOf : Body → Option (List Nat)
  | .order words => some words
  | _ => none

/-- The findings of `OBL-ORDER`: an answer to an obligation of the kind `SCOPE`, or an
alternative of it, whose order names a word that is not the first word of a scope-bearing
item of the obligation. `obligations` are the obligations of the document. -/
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

/-- The id of the sense that a body gives. -/
private def senseOf : Body → Option String
  | .sense id => some id
  | _ => none

/-- The findings of `OBL-SENSE`: an answer to an obligation of the kind `TERM`, or an
alternative of it, that names a sense which the lexicon does not give to the term of the
obligation. `obligations` are the obligations of the document. -/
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

/-- The findings of the discharge of the obligations of a document by a reading: the
obligations with no answer, the antecedents that are not before their words, the orders that
name no item, the senses that a term does not have, and the answers to no obligation. -/
def dischargeFindings (doc : Doc) (reading : Reading) : List Finding :=
  let found := asked doc
  openFindings doc reading found ++ anteFindings doc reading found.obligations ++
    orderFindings reading found.obligations ++ senseFindings reading found.obligations ++
    unknownFindings doc reading found.obligations

/-- The numbers of a reading for one kind of obligation. -/
structure Tally where
  /-- The kind. -/
  kind : Kind
  /-- The number of obligations of the kind. -/
  total : Nat
  /-- The number of them with a reason for no answer. -/
  na : Nat
  /-- The number of them with no answer. -/
  unanswered : Nat
  deriving DecidableEq, Repr

/-- The numbers of a reading for the obligations of a document, for each kind that has an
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
