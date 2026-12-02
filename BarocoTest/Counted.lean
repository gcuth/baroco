import Baroco.Counted

/-!
# Tests for `Baroco.Counted`
-/

namespace BarocoTest.Counted

open Baroco

#guard counted 0 "word" = "0 words"
#guard counted 1 "word" = "1 word"
#guard counted 2 "paragraph" = "2 paragraphs"

/-! ## The kernel evaluates the text -/

example : counted 12 "row" = "12 rows" := by decide +kernel

end BarocoTest.Counted
