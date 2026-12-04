import Baroco.Counted

/-!
# Tests for `Baroco.Counted`
-/

namespace BarocoTest.Counted

open Baroco

#guard counted 0 "word" = "0 words"
#guard counted 1 "word" = "1 word"
#guard counted 2 "paragraph" = "2 paragraphs"

-- A list of names has commas and the word `and`.
#guard joined [] = "" && joined ["a"] = "a" && joined ["a", "b"] = "a and b"
#guard joined ["a", "b", "c"] = "a, b and c"
#guard quoted ["a"] = "\"a\"" && quoted ["a", "b", "c"] = "\"a\", \"b\" and \"c\""

/-! ## The kernel evaluates the text -/

example : counted 12 "row" = "12 rows" := by decide +kernel

end BarocoTest.Counted
