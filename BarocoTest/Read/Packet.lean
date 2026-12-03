import Baroco.Read.Packet

/-!
# Tests for `Baroco.Read.Packet`
-/

namespace BarocoTest.Read.Packet

open Baroco.Read
open Baroco.Source

/-! ## The level of a packet -/

#guard Level.all.map (·.name) = ["words", "syntax"]
#guard Level.all.all fun level => Level.parse level.name == some level
#guard Level.parse "rows" = none
-- A packet shows the text and the word tables, and the rows at the level `syntax` only. It
-- shows nothing that a blind packet cannot hold.
#guard Level.words.saw = [.text, .words]
#guard Level.rows.saw = [.text, .words, .rows]
#guard Level.all.all fun level => level.saw.all (·.inPacket)

/-! ## The name of a new blind reader -/

#guard newBlindId [] = "b1"
#guard newBlindId ["b1"] = "b2"
#guard newBlindId ["a1", "s1", "b10"] = "b1"
-- The name is the first one that no reader has.
#guard newBlindId ["b1", "b3", "b2"] = "b4"
#guard newBlindId ["b1", "b3"] = "b2"
#guard newBlindId ["b2", "b1", "b2"] = "b3"

/-! ## The record of the reader of a packet -/

-- A new blind reader is a new context that saw only the packet.
#guard Reader.blind "b1" .words =
  { id := "b1", role := .blind, independence := .fresh, saw := [.text, .words] }
#guard (Reader.blind "b2" .rows).saw = [.text, .words, .rows]
#guard Level.all.all fun level => (Reader.blind "b1" level).keepsFresh

-- A reader that gets one more packet saw what the packet shows too. The other fields of its
-- record do not change, and the list is in the order of the things that a reader can see.
#guard (Reader.blind "b1" .words).shown .words = Reader.blind "b1" .words
#guard (Reader.blind "b1" .words).shown .rows = Reader.blind "b1" .rows
#guard (Reader.blind "b1" .rows).shown .words = Reader.blind "b1" .rows

/-- The drafting session as a reader. -/
def author : Reader :=
  { id := "a1", role := .author, independence := .shared, saw := [.intent, .text] }

#guard author.shown .rows = { author with saw := [.text, .words, .rows, .intent] }

/-! ## The paragraphs of a packet -/

/-- A sentence of `count` words: `count` times the word `a`, and a full stop. -/
def sentence (count : Nat) : String := String.join (List.replicate count "a ") ++ "."

/-- The blocks of a document with a paragraph of each of the sizes `sizes`. -/
def blocks (sizes : List Nat) : List Block :=
  segment ("\n\n".intercalate (sizes.map sentence)).toList

-- The size of a paragraph is its word count: a punctuation mark is no word of the text.
#guard (blocks [3, 2]).map (fun block => (block.id.toString, wordCount block.words)) =
  [("p01", 3), ("p02", 2)]

-- A request that names no paragraph gets the first paragraphs of the document: those that
-- have 500 words or fewer together.
#guard packetWords = 500
#guard (firstParas (blocks [3, 2])).map (·.toString) = ["p01", "p02"]
#guard (firstParas (blocks [200, 300, 1, 2])).map (·.toString) = ["p01", "p02"]
#guard (firstParas (blocks [200, 299, 1, 2])).map (·.toString) = ["p01", "p02", "p03"]
-- The paragraphs follow each other: a short paragraph after the first long one is not one of
-- them.
#guard (firstParas (blocks [400, 200, 5])).map (·.toString) = ["p01"]
-- The first paragraph is always one of them.
#guard (firstParas (blocks [600, 5])).map (·.toString) = ["p01"]
#guard firstParas [] = []

/-- The parts of the packet for the paragraphs `asked` of a document of five paragraphs: the
id of each block with the answer to "does the reader read it?", and the later paragraphs.
The packet is for a new reader if `fromStart` is true. -/
def parts (asked : List Nat) (fromStart : Bool := true) : List (String × Bool) × List String :=
  let packet := Packet.of (blocks [2, 2, 2, 2, 2]) (asked.map fun number => ⟨number⟩) fromStart
  (packet.blocks.map fun (block, isAsked) => (block.id.toString, isAsked),
   packet.later.map (·.toString))

-- The packet of a new reader has the text from the start of the document to the last
-- paragraph that the reader reads. A paragraph before it that the reader does not read is
-- context.
#guard parts [1, 2] = ([("p01", true), ("p02", true)], ["p03", "p04", "p05"])
#guard parts [3] = ([("p01", false), ("p02", false), ("p03", true)], ["p04", "p05"])
#guard parts [4, 2] =
  ([("p01", false), ("p02", true), ("p03", false), ("p04", true)], ["p05"])
#guard parts [1, 2, 3, 4, 5] =
  ([("p01", true), ("p02", true), ("p03", true), ("p04", true), ("p05", true)], [])
-- The order of the request does not change the packet.
#guard parts [2, 1] = parts [1, 2]

-- One more packet for a reader starts at the first paragraph that the reader reads: the
-- reader has the text before it from its earlier packets. A paragraph between two of its
-- paragraphs is context.
#guard parts [3] false = ([("p03", true)], ["p04", "p05"])
#guard parts [4, 2] false = ([("p02", true), ("p03", false), ("p04", true)], ["p05"])
#guard parts [1, 2] false = parts [1, 2]

#guard ((Packet.of (blocks [2, 2, 2]) [⟨2⟩] true).asked.map (·.id.toString),
        (Packet.of (blocks [2, 2, 2]) [⟨2⟩] true).context.map (·.id.toString)) =
  (["p02"], ["p01"])

-- A packet names the paragraphs of the next packet: the first of the later paragraphs, by
-- the rule for a request that names no paragraph.
#guard ((Packet.of (blocks [3, 200, 300, 1, 2]) [⟨1⟩] true).next.map (·.toString)) =
  ["p02", "p03"]
#guard ((Packet.of (blocks [3, 600, 5]) [⟨1⟩] true).next.map (·.toString)) = ["p02"]
#guard (Packet.of (blocks [3, 2]) [⟨2⟩] true).next = []

/-! ## The kernel evaluates the functions -/

example : newBlindId ["b1", "a1"] = "b2" := by decide +kernel
example : (Reader.blind "b1" .rows).shown .words = Reader.blind "b1" .rows := by decide +kernel
example : (firstParas (blocks [3, 2])).map (·.number) = [1, 2] := by decide +kernel
example : (Packet.of (blocks [2, 2, 2]) [⟨2⟩] false).later = [⟨3⟩] := by decide +kernel

end BarocoTest.Read.Packet
