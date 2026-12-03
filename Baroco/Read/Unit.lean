import Baroco.Doc
import Baroco.Read.Reading
import Baroco.Report.Finding

/-!
# The units of a reading and the text: the check `READ-COVER`

The units of a reading cover the text (the specification, section 7.4):

* each sentence with a word has a unit: a unit with one word of the sentence
  at least;
* in a paragraph with a syntax annotation in force, the head of each clause
  is in a unit: the unit of its clause, or the unit of a clause that the
  clause is a part of;
* two units share words only if one of them is inside the other.

The first two conditions are the obligations of the kind `UNIT`: a unit that
shares a word with the words of such an obligation discharges it. A sentence
with no unit is one finding, and the check does not name its clauses too.

A reader can read a part of a document. The check asks for a unit in the
paragraphs that the reading reads only: those in which it has a unit or the
answer to an obligation.

A finding of a gap rests on the reading. It also rests on the syntax
annotation of its paragraph, if the document without its annotations does
not give the same finding.
-/

namespace Baroco.Source

/-- Do two spans share a word? -/
def Span.overlaps (first second : Span) : Bool :=
  first.start < second.stop && second.start < first.stop

/-- Does the span `outer` have each word of the span `inner`? -/
def Span.contains (outer inner : Span) : Bool :=
  outer.start ≤ inner.start && inner.stop ≤ outer.stop

end Baroco.Source

namespace Baroco.Read

open Baroco.Source
open Baroco.Report

/-- A finding of the check `READ-COVER`. -/
private def fault (readers : List String) (place : Place) (message : String)
    (evidence : List (String × Datum)) (repair : String) : Finding :=
  { check := "READ-COVER", severity := .error, place := some place, message, evidence
    repairs := [repair], readers }

/-- The gaps of the units of a reading in a paragraph: the words of each sentence with a word
and no unit, and the head of each clause of the other sentences that is in no unit. Each
gap has the form of the head if it is the head of a clause. -/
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

/-- The gaps of the units of a reading in each paragraph of a document that the reading
reads. -/
private def gaps (doc : Doc) (reading : Reading) : List (Para × Span × Option String) :=
  let scope := reading.scope
  (doc.paras.filter fun para => scope.contains para.block.id).flatMap fun para =>
    let units := (reading.units.filter (·.place.para == para.block.id)).map (·.place.span)
    (gapsIn para units).map (para, ·)

/-- The findings of `READ-COVER` for the gaps of the units of a reading in the paragraphs that
it reads: a sentence with no unit, and the head of a clause that is in no unit. -/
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

/-- The pairs of an item of a list and an item after it. -/
private def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | first :: rest => rest.map (first, ·) ++ pairs rest

/-- The findings of `READ-COVER` for the units of a reading that share words where neither
is inside the other. The finding points at the shared words. -/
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
