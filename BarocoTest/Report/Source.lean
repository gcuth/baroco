import Baroco.Report.Source

/-!
# Tests for `Baroco.Report.Source`
-/

namespace BarocoTest.Report.Source

open Baroco.Source
open Baroco.Report

/-- The findings about the source `source`. -/
def found (source : String) : List Finding := sourceFindings source.toList (layout source.toList)

-- A table gives a finding about the document as a whole, with a warning.
#guard found "Text.\n\n| a | b |\n|---|---|\n\nMore." =
  [{ check := "SRC-UNSUPPORTED", severity := .warn, place := none,
     message := "The source has a table at the bytes 7 to 26: \"| a | b |\". The checks do " ++
                "not read it.",
     evidence := [("what", .text "a table"), ("first", .text "| a | b |"), ("occurrence", .count 1)],
     repairs := ["Write the content as text, if the checks must read it."] }]

-- A code block and a comment give no finding: the segmenter reads them as what they are.
#guard found "```\ncode\n```\n\n<!-- a note -->\n\nText." = []
#guard found "Text." = [] && found "" = []
-- A block with no end, and text after the end of a comment, give a finding.
#guard (found "<!-- a --> text\n\n```\ncode").map (·.message) =
  ["The source has an HTML comment with text after its end at the bytes 0 to 15: " ++
     "\"<!-- a --> text\". The checks do not read it.",
   "The source has a code block that no fence closes at the bytes 17 to 25: \"```\". " ++
     "The checks do not read it."]
#guard (found "Text.\n\n<!-- a\n\nmore").map (·.message) =
  ["The source has an HTML comment that no \"-->\" closes at the bytes 7 to 19: \"<!-- a\". " ++
     "The checks do not read it."]

-- Each construct gives a finding, in source order.
#guard (found "---\n\n<div>\nx\n</div>\n\n$$\nm\n$$\n\n    code\n\n[a]: b").map (·.message) =
  ["The source has a thematic break or a setext heading at the bytes 0 to 3: \"---\". " ++
     "The checks do not read it.",
   "The source has an HTML block at the bytes 5 to 19: \"<div>\". The checks do not read it.",
   "The source has display mathematics at the bytes 21 to 28: \"$$\". The checks do not read it.",
   "The source has an indented block at the bytes 30 to 38: \"    code\". The checks do not read it.",
   "The source has a link reference definition at the bytes 40 to 46: \"[a]: b\". " ++
     "The checks do not read it."]

-- The evidence has no byte offset, so a finding keeps its key when the text before it
-- changes. Two constructs with one first line have two numbers.
#guard (found "---\n\na\n\n---").map (·.evidence) =
  [[("what", .text thematicBreak), ("first", .text "---"), ("occurrence", .count 1)],
   [("what", .text thematicBreak), ("first", .text "---"), ("occurrence", .count 2)]]
#guard (found "Text.\n\n---").map (·.evidence) = (found "A longer text.\n\n---").map (·.evidence)

/-! ## A source that is not in Unicode NFC -/

#guard codePointName 'A' = "U+0041" && codePointName (Char.ofNat 0x301) = "U+0301"
#guard codePointName (Char.ofNat 0x1F600) = "U+1F600" && codePointName (Char.ofNat 0) = "U+0000"

-- A text in NFC gives no finding.
#guard nfcFindings "Na\u00efve caf\u00e9.".toList = [] && nfcFindings [] = []
-- A character that NFC does not have: the finding is a note about the document.
#guard nfcFindings "2 \u212b long.".toList =
  [{ check := "SRC-NFC", severity := .note, place := none,
     message := "The text is not in Unicode NFC. The first fault is the character U+212B " ++
                "at the byte 2.",
     evidence := [("result", .text "no"), ("character", .text "U+212B")],
     repairs := ["Convert the text to Unicode NFC. The checks read each character as it is, " ++
                 "so a word that is not in NFC does not match its entry in the lexicon."] }]
-- A character that can combine: the check does not decide.
#guard (nfcFindings "cafe\u0301.".toList).map (fun finding => (finding.message, finding.evidence)) =
  [("The text is possibly not in Unicode NFC. The character U+0301 at the byte 4 can " ++
    "combine with the character before it.",
    [("result", .text "maybe"), ("character", .text "U+0301")])]
-- One finding for a source, at the first fault. The evidence has no byte offset.
#guard (nfcFindings "a\u0340 b\u0340 \u212b".toList).length = 1
#guard (nfcFindings "cafe\u0301.".toList).map (·.evidence) =
  (nfcFindings "The cafe\u0301.".toList).map (·.evidence)
-- The finding is with the findings about the source, after a fault of the segmentation.
#guard (found "---\n\ncafe\u0301").map (·.check) = ["SRC-NFC", "SRC-UNSUPPORTED"]

/-! ## A fault of the segmentation -/

-- The segmenter gives no fault for these sources.
#guard coverFindings "# A\n\n*b* c.".toList (layout "# A\n\n*b* c.".toList) = []

-- With a block left out, the check finds a fault, and the fault is an error of the tool.
#guard coverFindings "A b.\n\nC d.".toList ((layout "A b.\n\nC d.".toList).take 1) =
  [{ check := "SRC-COVER", severity := .error, place := none,
     message := "The segmentation of the source has a fault. The blocks do not fit the " ++
                "source: a byte outside the blocks is no whitespace, or a block is not the " ++
                "text at its byte range. This is a fault of baroco, not of the text.",
     evidence := [("fault", .text ("The blocks do not fit the source: a byte outside the " ++
                  "blocks is no whitespace, or a block is not the text at its byte range."))],
     repairs := ["Report the fault with the source text."] }]
-- The findings about the faults are before the findings about the constructs.
#guard (sourceFindings "A b.\n\n---\n\nC d.".toList ((layout "A b.\n\n---\n\nC d.".toList).take 2)).map
    (·.check) = ["SRC-COVER", "SRC-UNSUPPORTED"]

-- A long first line is cut.
#guard firstLine "0123456789012345678901234567890123456789".toList =
  "0123456789012345678901234567890123456789"
#guard firstLine "0123456789012345678901234567890123456789x\nmore".toList =
  "0123456789012345678901234567890123456789..."
#guard firstLine "ab\ncd".toList = "ab" && firstLine [] = ""

end BarocoTest.Report.Source
