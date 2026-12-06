import Baroco.Report.Finding
import Baroco.Source.Cover
import Baroco.Source.Nfc

/-!
# Source findings

The segmenter reads a subset of Markdown. Every other construct, such as a
table, raises `SRC-UNSUPPORTED`, so that nothing is skipped without a report.

The segmenter can be wrong. `Cover.check` validates its result, and every
fault it finds raises `SRC-COVER`: an error that faults the tool, not the
text.

The server never changes a character of the source. A source that is not, or
may not be, in Unicode NFC raises `SRC-NFC`, a note.

All these findings concern the document as a whole and point at no words.
-/

namespace Baroco.Report

open Baroco.Source

/-- Maximum number of characters of a construct's first line that a finding shows. -/
def firstLineLimit : Nat := 40

/-- First line of a text, cut after `firstLineLimit` characters. -/
def firstLine (text : List Char) : String :=
  let line := text.takeWhile (· != '\n')
  if line.length ≤ firstLineLimit then String.ofList line
  else String.ofList (line.take firstLineLimit) ++ "..."

/--
`SRC-UNSUPPORTED` findings for the unsupported constructs among some blocks.
`earlier` holds the names and first lines of the constructs already seen.

A finding's evidence names the construct, its first line, and its occurrence
number among constructs with the same name and first line. It holds no byte
offset, so the finding keeps its key when earlier text changes.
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

/-- Findings for the faults in segmenting a source into the blocks `parts`. There are none
when the segmenter is right. -/
def coverFindings (source : List Char) (parts : List Part) : List Finding :=
  (Cover.check source parts).map fun fault =>
    { check := "SRC-COVER"
      severity := .error
      place := none
      message := s!"The segmentation of the source has a fault. {fault} This is a fault of " ++
                 "baroco, not of the text."
      evidence := [("fault", .text fault)]
      repairs := ["Report the fault with the source text."] }

/-- Code point of a character in the form `U+00E9`, with at least four hexadecimal digits. -/
def codePointName (c : Char) : String :=
  let digits := (Nat.toDigits 16 c.toNat).map Char.toUpper
  "U+" ++ String.ofList (List.replicate (4 - digits.length) '0' ++ digits)

/-- Finding for a source that is not, or may not be, in Unicode NFC. A source has at most one,
for the first character that shows the fault. The evidence holds no byte offset, so the
finding keeps its key when text before the character changes. -/
def nfcFindings (source : List Char) : List Finding :=
  let finding (result message : String) (char : Char) : Finding :=
    { check := "SRC-NFC"
      severity := .note
      place := none
      message
      evidence := [("result", .text result), ("character", .text (codePointName char))]
      repairs := ["Convert the text to Unicode NFC. The checks read each character as it is, " ++
                  "so a word that is not in NFC does not match its entry in the lexicon."] }
  match nfcCheck source with
  | .yes => []
  | .no offset char =>
    [finding "no" ("The text is not in Unicode NFC. The first fault is the character " ++
       s!"{codePointName char} at the byte {offset}.") char]
  | .maybe offset char =>
    [finding "maybe" (s!"The text is possibly not in Unicode NFC. The character " ++
       s!"{codePointName char} at the byte {offset} can combine with the character before it.")
       char]

/-- Findings about a source with the blocks `parts`: segmentation faults, the Unicode NFC
finding, and one finding for every construct that the segmenter does not read, in source
order. -/
def sourceFindings (source : List Char) (parts : List Part) : List Finding :=
  coverFindings source parts ++ nfcFindings source ++ unsupportedFrom [] (otherBlocks parts)

end Baroco.Report
