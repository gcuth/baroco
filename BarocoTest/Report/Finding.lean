import Baroco.Wire.Finding

/-!
# Tests for `Baroco.Report.Finding` and `Baroco.Wire.Finding`
-/

namespace BarocoTest.Report.Finding

open Baroco.Source
open Baroco.Report
open Baroco.Wire

/-- The blocks of a source with two paragraphs. -/
def blocks : List Block := segment "It doesn't follow.\n\nNaïve café — 3.14!\n".toList

/-- A finding at the words `start` to `stop` of the paragraph with the number `para`. -/
def finding (para start stop : Nat) : Finding :=
  { check := "STY-W02", severity := .error, place := some ⟨⟨para⟩, ⟨start, stop⟩⟩,
    message := "The word \"follow\" is stock vocabulary.",
    evidence := [("class", .text "stock"), ("count", .count 3), ("forms", .texts ["a", "b"])],
    repairs := ["Use a plain word."] }

/-! ## Quotes: the words of a span, cut from the text of the block -/

#guard quote blocks ⟨⟨1⟩, ⟨3, 4⟩⟩ = some "follow"
-- A span of more than one word keeps the text between the words.
#guard quote blocks ⟨⟨1⟩, ⟨0, 3⟩⟩ = some "It doesn't"
#guard quote blocks ⟨⟨2⟩, ⟨0, 3⟩⟩ = some "Naïve café —"
-- A span can cut a contraction: `does` and `n't` are two words.
#guard quote blocks ⟨⟨1⟩, ⟨1, 2⟩⟩ = some "does"
#guard quote blocks ⟨⟨1⟩, ⟨2, 4⟩⟩ = some "n't follow"
-- A quote has the markup between its words, and no HTML comment: an author writes a comment
-- for the author, and a comment is no text of the document.
#guard quote (segment "A *plain* claim <!-- not the first cause --> stands here.".toList)
    ⟨⟨1⟩, ⟨1, 4⟩⟩ = some "plain* claim  stands"
#guard quote (segment "Naïve <!-- née --> café <!-- two --> here.".toList) ⟨⟨1⟩, ⟨0, 3⟩⟩ =
  some "Naïve  café  here"
-- No quote for an empty span, a span past the last word, or a paragraph that does not exist.
#guard quote blocks ⟨⟨1⟩, ⟨2, 2⟩⟩ = none
#guard quote blocks ⟨⟨1⟩, ⟨3, 2⟩⟩ = none
#guard quote blocks ⟨⟨1⟩, ⟨4, 6⟩⟩ = none
#guard quote blocks ⟨⟨7⟩, ⟨0, 1⟩⟩ = none

/-! ## The short form of a quote, for a line of text -/

/-- A paragraph of 14 words. -/
def long : List Block := segment "a b c d e f g h i j k l m n".toList

-- A quote of 12 words or fewer is whole.
#guard shortQuote long ⟨⟨1⟩, ⟨0, 12⟩⟩ = some "a b c d e f g h i j k l"
#guard shortQuote blocks ⟨⟨1⟩, ⟨0, 3⟩⟩ = quote blocks ⟨⟨1⟩, ⟨0, 3⟩⟩
-- A longer quote shows its first 6 words and its last 3 words.
#guard shortQuote long ⟨⟨1⟩, ⟨0, 13⟩⟩ = some "a b c d e f ... k l m"
#guard shortQuote long ⟨⟨1⟩, ⟨1, 14⟩⟩ = some "b c d e f g ... l m n"
-- No quote, no short form.
#guard shortQuote long ⟨⟨1⟩, ⟨3, 3⟩⟩ = none
#guard shortQuote long ⟨⟨2⟩, ⟨0, 13⟩⟩ = none
#guard shortQuote long ⟨⟨1⟩, ⟨0, 15⟩⟩ = none

/-! ## Severities have an order -/

#guard Severity.note.rank < Severity.warn.rank && Severity.warn.rank < Severity.error.rank
#guard [Severity.error, .warn, .note].map (·.toString) = ["error", "warn", "note"]
#guard ["error", "warn", "note", "ban", ""].map Severity.parse =
  [some .error, some .warn, some .note, none, none]

/-! ## Keys: the same finding has the same key -/

/-- The key of a finding in the blocks of the tests. -/
def keyOf (finding : Finding) : String := finding.key blocks

#guard keyOf (finding 1 3 4) = keyOf (finding 1 3 4)
#guard (keyOf (finding 1 3 4)).length = 16
-- The check, the place and the evidence make the key. The message does not.
#guard keyOf (finding 1 3 4) != keyOf (finding 1 2 4)
#guard keyOf (finding 1 3 4) != keyOf (finding 2 3 4)
#guard keyOf (finding 1 3 4) != keyOf { finding 1 3 4 with check := "STY-W03" }
#guard keyOf (finding 1 3 4) != keyOf { finding 1 3 4 with evidence := [] }
#guard keyOf (finding 1 3 4) != keyOf { finding 1 3 4 with readers := ["b1"] }
#guard keyOf (finding 1 3 4) = keyOf { finding 1 3 4 with message := "Other words." }
#guard keyOf (finding 1 3 4) = keyOf { finding 1 3 4 with severity := .note }
-- A finding with no place has a key too.
#guard keyOf { finding 1 3 4 with place := none } != keyOf (finding 1 3 4)

-- The quoted words make the key too. A later version of the paragraph can have other words
-- at the place of the finding: then the finding is another finding.
#guard (finding 1 3 4).key (segment "It doesn't follow.".toList) = keyOf (finding 1 3 4)
#guard (finding 1 3 4).key (segment "It doesn't matter.".toList) != keyOf (finding 1 3 4)
-- Other words of the paragraph do not make the key, and its place in the source does not.
#guard (finding 1 3 4).key (segment "It doesn't follow at all!".toList) = keyOf (finding 1 3 4)
#guard (finding 1 3 4).key (segment "# A title\n\nIt doesn't follow.".toList |>.map fun block =>
    { block with id := ⟨3 - block.id.number⟩ }) = keyOf (finding 1 3 4)
-- A finding with no place has no quote: the blocks do not change its key.
#guard ({ finding 1 3 4 with place := none } : Finding).key [] =
  keyOf { finding 1 3 4 with place := none }

/-! ## The record of a finding -/

#guard (encodeFinding blocks (finding 1 3 4)).compress =
  "{\"blame\":\"open\",\"check\":\"STY-W02\"," ++
  "\"evidence\":{\"class\":\"stock\",\"count\":3,\"forms\":[\"a\",\"b\"]}," ++
  "\"flags\":[],\"key\":\"" ++ keyOf (finding 1 3 4) ++ "\"," ++
  "\"message\":\"The word \\\"follow\\\" is stock vocabulary.\"," ++
  "\"para\":\"p01\",\"quote\":\"follow\",\"readers\":[]," ++
  "\"repairs\":[\"Use a plain word.\"],\"severity\":\"error\",\"span\":[3,4]," ++
  "\"status\":\"open\"}"

-- A finding with no place has no paragraph, no span and no quote.
#guard (encodeFinding blocks
    { check := "SRC-NFC", severity := .note, place := none, message := "m" }).compress =
  "{\"blame\":\"open\",\"check\":\"SRC-NFC\",\"evidence\":{},\"flags\":[]," ++
  "\"key\":\"" ++ keyOf { check := "SRC-NFC", severity := .note, place := none, message := "m" } ++
  "\",\"message\":\"m\",\"readers\":[],\"repairs\":[],\"severity\":\"note\",\"status\":\"open\"}"

end BarocoTest.Report.Finding
