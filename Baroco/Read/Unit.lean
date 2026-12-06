import Baroco.Doc
import Baroco.Read.Reading
import Baroco.Report.Finding

/-!
# Unit coverage (`READ-COVER`)

The units of a reading must cover the text:

* every non-empty sentence has a unit, that is, a unit that contains at least
  one of its words;
* in a paragraph with a syntax annotation in force, the head of every clause
  lies in a unit: the unit of its own clause, or of a clause that contains
  it;
* two units share words only if one lies inside the other.

The first two conditions are the obligations of kind `UNIT`: a unit that
shares a word with such an obligation discharges it. A sentence with no unit
yields one finding, and the check does not also report its clauses.

A reader may read only part of a document. The check asks for units only in
the paragraphs that the reading covers: those in which it has a unit or an
answer to an obligation.

A gap finding rests on the reading. It also rests on the syntax annotation of
its paragraph, unless the document without annotations yields the same
finding.
-/

namespace Baroco.Source

/-- Whether two spans share a word. -/
def Span.overlaps (first second : Span) : Bool :=
  first.start < second.stop && second.start < first.stop

/-- Whether `outer` contains every word of `inner`. -/
def Span.contains (outer inner : Span) : Bool :=
  outer.start ≤ inner.start && inner.stop ≤ outer.stop

end Baroco.Source

namespace Baroco.Read

open Baroco.Source
open Baroco.Report

/-- A `READ-COVER` finding. -/
private def fault (readers : List String) (place : Place) (message : String)
    (evidence : List (String × Datum)) (repair : String) : Finding :=
  { check := "READ-COVER", severity := .error, place := some place, message, evidence
    repairs := [repair], readers }

/-- Gaps in a reading's units within one paragraph: every non-empty sentence that no unit
touches, and, in the other sentences, every clause head that lies in no unit. A clause-head
gap carries the form of the head. -/
private def gapsIn (para : Para) (units : List Span) : List (Span × Option String) :=
  let heads := (para.parse.map fun parse => Syntax.clauseHeads parse.rows).getD []
  para.sentenceWords.flatMap fun sentence =>
    if sentence.length == 0 then []
    else if !units.any (·.overlaps sentence.span) then [(sentence.span, none)]
    else
      (heads.filter fun head =>
        sentence.span.contains ⟨head.word, head.word + 1⟩ &&
        !units.any (·.contains ⟨head.word, head.word + 1⟩)).map fun head =>
          (⟨head.word, head.word + 1⟩, some head.form)

/-- Gaps in a reading's units across every paragraph of the document that the reading
covers. -/
private def gaps (doc : Doc) (reading : Reading) : List (Para × Span × Option String) :=
  let scope := reading.scope
  (doc.paras.filter fun para => scope.contains para.block.id).flatMap fun para =>
    let units := (reading.units.filter (·.place.para == para.block.id)).map (·.place.span)
    (gapsIn para units).map (para, ·)

/-- Reports `READ-COVER` for every gap in a reading's units within the paragraphs it covers:
a sentence with no unit, or a clause head that lies in no unit. -/
def gapFindings (doc : Doc) (reading : Reading) : List Finding :=
  let plain := (gaps doc.plain reading).map fun (para, span, _) => (para.block.id, span)
  (gaps doc reading).map fun (para, span, head) =>
    let place : Place := ⟨para.block.id, span⟩
    let rests := if plain.contains (para.block.id, span) then []
      else (para.parse.map (·.reader)).toList
    let readers := (reading.reader.id :: rests).eraseDups
    match head with
    | none =>
      fault readers place
        "No unit has a word of this sentence. Each sentence has one unit at least."
        [("fault", .text "sentence")]
        "Give a unit for the words of the sentence."
    | some form =>
      fault readers place
        (s!"The head \"{form}\" of a clause is in no unit. The head of each clause is in the " ++
         "unit of its clause, or in the unit of a clause that this clause is a part of.")
        [("fault", .text "clause"), ("head", .text form)]
        "Give a unit that has this word, or correct the span of the unit of its clause."

/-- Every pair of an item of a list with an item that comes after it. -/
private def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | first :: rest => rest.map (first, ·) ++ pairs rest

/-- Reports `READ-COVER` for every pair of units that share words while neither lies inside
the other. The finding points at the shared words. -/
def overlapFindings (reading : Reading) : List Finding :=
  (pairs reading.units).filterMap fun (first, second) =>
    let a := first.place.span
    let b := second.place.span
    if first.place.para == second.place.para && a.overlaps b && !a.contains b && !b.contains a then
      some <| fault [reading.reader.id]
        ⟨first.place.para, ⟨max a.start b.start, min a.stop b.stop⟩⟩
        (s!"The units \"{first.id}\" and \"{second.id}\" share these words, and neither has " ++
         "each word of the other. Two units share words only if one of them is inside the " ++
         "other.")
        [("fault", .text "overlap"), ("units", .texts [first.id, second.id])]
        "Correct the span of one of the two units."
    else none

end Baroco.Read
