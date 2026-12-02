import Baroco.Source.Block

/-!
# Tests for `Baroco.Source.Block`
-/

namespace BarocoTest.Source.Block

open Baroco.Source

/-- The id, the byte range and the text of each block of a source. -/
def blocks (source : String) : List (String × Nat × Nat × String) :=
  (segment source.toList).map fun block =>
    (block.id.toString, block.start, block.stop, String.ofList block.text)

/-! ## Paragraph ids -/

#guard (ParaId.mk 1).toString = "p01"
#guard (ParaId.mk 12).toString = "p12"
#guard (ParaId.mk 100).toString = "p100"
#guard ParaId.parse "p01" = some ⟨1⟩
#guard ParaId.parse "p99" = some ⟨99⟩
#guard ParaId.parse "p100" = some ⟨100⟩
-- An id is `p` and a number of two digits or more, with no zero before a longer number.
#guard ["p1", "p001", "p0100", "01", "q01", "p", "p1x", "P01", "p-1", ""].all
  (ParaId.parse · |>.isNone)

/-! ## Lines -/

#guard (lines "ab\ncd".toList).map (fun line => (line.start, String.ofList line.text)) =
  [(0, "ab"), (3, "cd")]
-- A line end at the end of the source starts no new line.
#guard (lines "ab\n".toList).map (fun line => (line.start, String.ofList line.text)) = [(0, "ab")]
#guard (lines "é\n\nb".toList).map (fun line => (line.start, String.ofList line.text)) =
  [(0, "é"), (3, ""), (4, "b")]
#guard lines [] = []

/-! ## Paragraphs: runs of lines that are not blank -/

#guard blocks "A b.\n\nC d.\n" = [("p01", 0, 4, "A b."), ("p02", 6, 10, "C d.")]
-- A paragraph can have more than one line.
#guard blocks "a\nb\n\nc" = [("p01", 0, 3, "a\nb"), ("p02", 5, 6, "c")]
-- A line of whitespace is a blank line.
#guard blocks "a\n \t \n\n\nb" = [("p01", 0, 1, "a"), ("p02", 8, 9, "b")]
-- Blank lines at the start and at the end give no block.
#guard blocks "\n\n  \na\n\n\n" = [("p01", 5, 6, "a")]
-- Offsets are byte offsets.
#guard blocks "é\n\nb" = [("p01", 0, 2, "é"), ("p02", 4, 5, "b")]
-- A carriage return before a line end is whitespace at the end of the line.
#guard blocks "a\r\n\r\nb\r\n" = [("p01", 0, 2, "a\r"), ("p02", 5, 7, "b\r")]

-- No text, no block.
#guard blocks "" = []
#guard blocks " \n\n\t\n" = []

-- Ids count from `p01` in text order.
#guard (segment (String.intercalate "\n\n" (List.replicate 12 "x")).toList).map (·.id.toString) =
  ["p01", "p02", "p03", "p04", "p05", "p06", "p07", "p08", "p09", "p10", "p11", "p12"]

-- The text of each block is the slice of the source at the byte range of the block.
#guard ["A b.\n\nC d.\n", "a\nb\n\nc", "é\n\nb", "a\r\n\r\nb\r\n", "\n\n  \na\n\n\n"].all fun source =>
  (segment source.toList).all fun block =>
    slice source.toList block.start block.stop = some block.text

/-! ## The kernel evaluates the segmenter -/

example : (segment ['a', '\n', '\n', 'b']).map (fun block => (block.start, block.stop)) =
    [(0, 1), (3, 4)] := by decide

end BarocoTest.Source.Block
