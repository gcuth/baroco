import Baroco.Counted
import Baroco.Report.Finding

/-!
# The places that a layer names

A reading and an intent sheet name words by place: a paragraph and a span of
words. This module has what their form checks share: the answer to "is the
place a place of the document?", and the words of a finding for a place that
is not.
-/

namespace Baroco.Read

open Baroco.Source
open Baroco.Report

/-- The number of words of each paragraph of a document. A punctuation mark is a word
here, as in a span. -/
def sizesOf (blocks : List Block) : List (ParaId × Nat) :=
  blocks.map fun block => (block.id, block.words.length)

/-- Is the place a place of a document: has it a word, and are its words those of one of the
paragraphs? `sizes` has the number of words of each paragraph. -/
def isInside (sizes : List (ParaId × Nat)) (place : Place) : Bool :=
  place.span.start < place.span.stop && (sizes.lookup place.para).any (place.span.stop ≤ ·)

/-- A place, if it is a place of the document. A finding points only at such a place. -/
def shownPlace (sizes : List (ParaId × Nat)) (place : Place) : Option Place :=
  if isInside sizes place then some place else none

/-- What is wrong with a place that is no place of the document: the end of a sentence that
starts with the thing that has the place and the word `has`. A place of the document has no
such text. -/
def placeProblem (sizes : List (ParaId × Nat)) (place : Place) : Option String :=
  let span := s!"[{place.span.start}, {place.span.stop})"
  if place.span.start ≥ place.span.stop then some s!"the span {span}, which has no word."
  else match sizes.lookup place.para with
    | none => some s!"the words {span} of {place.para}, and the document has no such paragraph."
    | some size =>
      if place.span.stop ≤ size then none
      else some s!"the words {span} of {place.para}, and the paragraph has {counted size "word"}."

/-- The evidence of a finding that names a place. -/
def placeEvidence (place : Place) : List (String × Datum) :=
  [("para", .text place.para.toString), ("start", .count place.span.start),
   ("stop", .count place.span.stop)]

/-- The repair for a place that is no place of the document. -/
def placeRepair : String :=
  "Call words for the numbers of the words of the paragraph, and correct the span."

end Baroco.Read
