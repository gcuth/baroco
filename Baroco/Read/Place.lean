import Baroco.Counted
import Baroco.Report.Finding

/-!
# Places

Readings and intent sheets name words by place: a paragraph and a span of
words. This module holds what their form checks share: a test of whether a
place lies inside the document, and the text, evidence and repair of the
finding for a place that does not.
-/

namespace Baroco.Read

open Baroco.Source
open Baroco.Report

/-- Number of words in each paragraph of a document. A punctuation mark counts as a word,
as it does in a span. -/
def sizesOf (blocks : List Block) : List (ParaId × Nat) :=
  blocks.map fun block => (block.id, block.words.length)

/-- Whether a place lies inside the document: its span is not empty and fits within one of
the paragraphs. `sizes` holds the number of words in each paragraph. -/
def isInside (sizes : List (ParaId × Nat)) (place : Place) : Bool :=
  place.span.start < place.span.stop && (sizes.lookup place.para).any (place.span.stop ≤ ·)

/-- The place if it lies inside the document, otherwise `none`. A finding points only at a
place inside the document. -/
def shownPlace (sizes : List (ParaId × Nat)) (place : Place) : Option Place :=
  if isInside sizes place then some place else none

/-- Describes what is wrong with a place outside the document, or returns `none` for a place
inside it. The text completes a sentence that starts with the thing that has the place,
followed by the word `has`. -/
def placeProblem (sizes : List (ParaId × Nat)) (place : Place) : Option String :=
  let span := s!"[{place.span.start}, {place.span.stop})"
  if place.span.start ≥ place.span.stop then some s!"the span {span}, which has no word."
  else match sizes.lookup place.para with
    | none => some s!"the words {span} of {place.para}, and the document has no such paragraph."
    | some size =>
      if place.span.stop ≤ size then none
      else some s!"the words {span} of {place.para}, and the paragraph has {counted size "word"}."

/-- Evidence for a finding about a place: its paragraph and the bounds of its span. -/
def placeEvidence (place : Place) : List (String × Datum) :=
  [("para", .text place.para.toString), ("start", .count place.span.start),
   ("stop", .count place.span.stop)]

/-- Repair for a place outside the document. -/
def placeRepair : String :=
  "Call words for the numbers of the words of the paragraph, and correct the span."

end Baroco.Read
