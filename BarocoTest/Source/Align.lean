import Baroco.Source.Align

/-!
# Tests for `Baroco.Source.Align`
-/

namespace BarocoTest.Source.Align

open Baroco.Source

/-- The alignment of the text `new` with the first version of the text `old`. `last` is the
last id of the old version, if it is not the id of its last block. -/
def aligned (old new : String) (last : Option Nat := none) : Alignment :=
  let before := segment old.toList
  align before ⟨last.getD before.length⟩ (layout new.toList)

/-- The id and the status of each block of the new text, in text order. -/
def changes (old new : String) (last : Option Nat := none) : List (String × String) :=
  (aligned old new last).changes.map fun (id, change) => (id.toString, change.name)

/-- The ids of the removed blocks, and the last id of the new version. -/
def rest (old new : String) (last : Option Nat := none) : List String × String :=
  let result := aligned old new last
  (result.removed.map (·.toString), result.lastId.toString)

/-- Three paragraphs of the tests. -/
def one : String := "The first paragraph has some words of its own here."
@[inherit_doc one] def two : String := "A second one says another thing with other words."
@[inherit_doc one] def three : String := "Then the last block ends this small text for now."

/-- Some paragraphs as one text. -/
def text (paras : List String) : String := "\n\n".intercalate paras

/-! ## Blocks that do not change -/

#guard changes (text [one, two, three]) (text [one, two, three]) =
  [("p01", "unchanged"), ("p02", "unchanged"), ("p03", "unchanged")]
#guard rest (text [one, two, three]) (text [one, two, three]) = ([], "p03")
-- Blank lines between the blocks are no part of a block.
#guard changes (text [one, two]) (one ++ "\n\n\n\n" ++ two ++ "\n") =
  [("p01", "unchanged"), ("p02", "unchanged")]
-- A block that moves keeps its id.
#guard changes (text [one, two, three]) (text [three, one, two]) =
  [("p03", "unchanged"), ("p01", "unchanged"), ("p02", "unchanged")]
-- Two blocks with one text: the first of the new text is the first of the old text.
#guard changes (text [one, two, one]) (text [one, one]) = [("p01", "unchanged"), ("p03", "unchanged")]
#guard rest (text [one, two, one]) (text [one, one]) = (["p02"], "p03")
#guard changes (text [one]) (text [one, one]) = [("p01", "unchanged"), ("p02", "new")]

/-! ## New blocks and removed blocks -/

-- A new block gets the id after the last id, and a removed block leaves its id.
#guard changes (text [one, three]) (text [one, two, three]) =
  [("p01", "unchanged"), ("p03", "new"), ("p02", "unchanged")]
#guard rest (text [one, three]) (text [one, two, three]) = ([], "p03")
#guard changes (text [one, two, three]) (text [one, three]) = [("p01", "unchanged"), ("p03", "unchanged")]
#guard rest (text [one, two, three]) (text [one, three]) = (["p02"], "p03")
-- New blocks get their ids in text order.
#guard changes (text [two]) (text [one, two, three]) =
  [("p02", "new"), ("p01", "unchanged"), ("p03", "new")]
-- The last id of the old version can be higher than its ids: no id is used again.
#guard changes (text [one]) (text [one, two]) (last := some 7) = [("p01", "unchanged"), ("p08", "new")]
#guard rest (text [one]) (text [one, two]) (last := some 7) = ([], "p08")
#guard rest (text [one, two]) (text [one]) (last := some 7) = (["p02"], "p07")
-- A text with no shared run of words is a new block, and the old block is removed.
#guard changes (text [one, two]) (text [one, three]) = [("p01", "unchanged"), ("p03", "new")]
#guard rest (text [one, two]) (text [one, three]) = (["p02"], "p03")
-- Two short sentences with some shared words and no shared run of two words.
#guard changes "The tool is fast." "The claim is false." = [("p02", "new")]

/-! ## Blocks that change -/

-- One word changes: the block keeps its id.
#guard changes (text [one, two]) (text [one, "A second one says another thing with new words."]) =
  [("p01", "unchanged"), ("p02", "changed")]
#guard rest (text [one, two]) (text [one, "A second one says another thing with new words."]) =
  ([], "p02")
-- Punctuation marks, capital letters and markup do not count.
#guard changes "It is so, and it is good." "it is so; and it is *good*!" = [("p01", "changed")]
-- The marker of a block changes: the text is another text, and the words are the same.
#guard changes "- one point of the list" "* one point of the list" = [("p01", "changed")]
#guard changes "A title of some words" "# A title of some words" = [("p01", "changed")]
-- A changed block that moves keeps its id.
#guard changes (text [one, two, three])
    (text ["Then the last block ends this small text for today.", one, two]) =
  [("p03", "changed"), ("p01", "unchanged"), ("p02", "unchanged")]
-- A block with half of its runs of two words, or more, is the block; with less, it is new.
#guard changes "a b c d e" "a b c x y" = [("p01", "changed")]
#guard changes "a b c d e" "a b x y z" = [("p02", "new")]
-- A block of one word: the words are compared, and not the runs of two words.
#guard changes "# Results" "# The results" = [("p01", "changed")]
#guard changes "# Results" "# The final results of it" = [("p02", "new")]
#guard changes "# Results" "# Method" = [("p02", "new")]
-- A block with no word is the same block only with the same text.
#guard changes "---x\n\n`a`" "---x\n\n`b`" = [("p01", "unchanged"), ("p03", "new")]

-- A block is split: the larger part keeps the id, and the other part is new.
#guard changes "a b c d e f g h i j" "a b c d e f\n\ng h i j" = [("p01", "changed"), ("p02", "new")]
-- Two blocks are joined: the block has the id of its larger part.
#guard changes "a b c d\n\ne f g h i j" "a b c d e f g h i j" = [("p02", "changed")]
#guard rest "a b c d\n\ne f g h i j" "a b c d e f g h i j" = (["p01"], "p02")
-- Of two old blocks that are like a new block, the more similar block is its partner. If
-- they are equally similar, the first is.
#guard changes "a b c d x\n\na b c d e" "a b c d e f" = [("p02", "changed")]
#guard changes "a b c d x\n\na b c d y" "a b c d z" = [("p01", "changed")]
-- Each old block is the partner of one new block at most.
#guard changes "a b c d e" "a b c d x\n\na b c d y" = [("p01", "changed"), ("p02", "new")]

/-! ## The blocks of the new version -/

-- The blocks of the result have the ids of the alignment, and the other blocks stay.
#guard (aligned (text [one, two]) (text [two, "```\ncode\n```", three, one])).parts.map
    (fun part => match part with
      | .text block => block.id.toString
      | .other block => block.kind.name) =
  ["p02", "code", "p03", "p01"]

/-! ## The kernel evaluates the alignment -/

example : (align (segment "a b c\n\nd e f".toList) ⟨2⟩ (layout "d e f\n\na b x\n\ng".toList)).changes =
    [(⟨2⟩, .unchanged), (⟨1⟩, .changed), (⟨3⟩, .new)] := by
  decide +kernel

end BarocoTest.Source.Align
