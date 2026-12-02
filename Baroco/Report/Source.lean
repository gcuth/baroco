import Baroco.Report.Finding

/-!
# Findings about the source

The segmenter reads a part of Markdown. Each other construct, such as a table,
gives the finding `SRC-UNSUPPORTED`, so that nothing is left out with no
report. Such a finding is about the document as a whole: it has no words.
-/

namespace Baroco.Report

open Baroco.Source

/-- The largest number of characters of the first line of a construct in a finding. -/
def firstLineLimit : Nat := 40

/-- The first line of a text, cut after `firstLineLimit` characters. -/
def firstLine (text : List Char) : String :=
  let line := text.takeWhile (· != '\n')
  if line.length ≤ firstLineLimit then String.ofList line
  else String.ofList (line.take firstLineLimit) ++ "..."

/--
The findings for the blocks `others` from the first of them on. `earlier`
holds the names and the first lines of the constructs before them.

The evidence of a finding names the construct, its first line, and its number
among the constructs with this name and this first line. It has no byte
offset, so the finding keeps its key when the text before it changes.
-/
private def unsupportedFrom (earlier : List (String × String)) : List Other → List Finding
  | [] => []
  | block :: rest =>
    match block.kind with
    | .unsupported what =>
      let first := firstLine block.text
      let number := (earlier.filter (· == (what, first))).length + 1
      { check := "SRC-UNSUPPORTED"
        severity := .warn
        place := none
        message := s!"The source has {what} at the bytes {block.start} to {block.stop}: " ++
                   s!"\"{first}\". The checks do not read it."
        evidence := [("what", .text what), ("first", .text first), ("occurrence", .count number)]
        repairs := ["Write the content as text, if the checks must read it."] } ::
        unsupportedFrom ((what, first) :: earlier) rest
    | _ => unsupportedFrom earlier rest

/-- The findings about the source: one for each construct that the segmenter does not read,
in source order. -/
def sourceFindings (others : List Other) : List Finding := unsupportedFrom [] others

end Baroco.Report
