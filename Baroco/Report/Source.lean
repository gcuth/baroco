import Baroco.Report.Finding
import Baroco.Source.Cover
import Baroco.Source.Nfc

/-!
# Findings about the source

The segmenter reads a part of Markdown. Each other construct, such as a table,
gives the finding `SRC-UNSUPPORTED`, so that nothing is left out with no
report.

The segmenter can be wrong. `Cover.check` validates its result, and each fault
that the check finds gives the finding `SRC-COVER`: an error, and a fault of
the tool.

The server does not change a character of the source. A source that is not in
Unicode NFC, or that is possibly not in it, gives the finding `SRC-NFC`: a
note.

Each of these findings is about the document as a whole: it has no words.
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

/-- The findings for the faults of the segmentation of a source into the blocks `parts`.
There is none when the segmenter is right. -/
def coverFindings (source : List Char) (parts : List Part) : List Finding :=
  (Cover.check source parts).map fun fault =>
    { check := "SRC-COVER"
      severity := .error
      place := none
      message := s!"The segmentation of the source has a fault. {fault} This is a fault of " ++
                 "baroco, not of the text."
      evidence := [("fault", .text fault)]
      repairs := ["Report the fault with the source text."] }

/-- The code point of a character in the form `U+00E9`, with four hexadecimal digits or
more. -/
def codePointName (c : Char) : String :=
  let digits := (Nat.toDigits 16 c.toNat).map Char.toUpper
  "U+" ++ String.ofList (List.replicate (4 - digits.length) '0' ++ digits)

/-- The finding for a source that is not in Unicode NFC, or that is possibly not in it. A
source has one such finding at most: for the first character that shows the fault. The
evidence has no byte offset, so the finding keeps its key when the text before the character
changes. -/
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

/-- The findings about a source with the blocks `parts`: the faults of the segmentation, the
finding about Unicode NFC, and one finding for each construct that the segmenter does not
read, in source order. -/
def sourceFindings (source : List Char) (parts : List Part) : List Finding :=
  coverFindings source parts ++ nfcFindings source ++ unsupportedFrom [] (otherBlocks parts)

end Baroco.Report
