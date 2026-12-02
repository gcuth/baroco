import Baroco.Report.Source

/-!
# Tests for `Baroco.Report.Source`
-/

namespace BarocoTest.Report.Source

open Baroco.Source
open Baroco.Report

/-- The findings about the source `source`. -/
def found (source : String) : List Finding := sourceFindings (otherBlocks (layout source.toList))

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

-- A long first line is cut.
#guard firstLine "0123456789012345678901234567890123456789".toList =
  "0123456789012345678901234567890123456789"
#guard firstLine "0123456789012345678901234567890123456789x\nmore".toList =
  "0123456789012345678901234567890123456789..."
#guard firstLine "ab\ncd".toList = "ab" && firstLine [] = ""

end BarocoTest.Report.Source
