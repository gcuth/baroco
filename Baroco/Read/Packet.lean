import Baroco.Read.Reader
import Baroco.Source.Block

/-!
# The blind packet

A blind packet is what a blind reader may see of a version of a document, and
nothing else (the specification, section 9.2): the text of the paragraphs
that the reader reads and the text before them, the word tables, the
obligations of these paragraphs and, at the level `syntax`, the rows of the
syntax annotations.

This module has the parts of a packet that do not depend on the form of a
response: the level, the record of the reader, and the paragraphs. The text
of a paragraph in a packet is the text as a reader of the document sees it
(`Block.shown`): it has no HTML comment.

A request can name the paragraphs that the reader reads. The packet of a new
reader has the text from the start of the document to the last of them: a
paragraph in between that the request does not name is context, and the
packet has its text only. One more packet for a reader starts at the first
paragraph that the request names, because the reader has the text before it
from its earlier packets. So a reader that reads a long document in many
packets does not get the same text many times.

A request that names no paragraph gets the first paragraphs of the document,
so that a packet of a long document is not too large for one result. Each
packet names the later paragraphs, and the first of them as the paragraphs
of the next packet. The reader asks for them in the next call.
-/

namespace Baroco.Read

open Baroco.Source

/-- The level of a blind packet. -/
inductive Level where
  /-- The text, the word tables and the obligations. -/
  | words
  /-- Also the rows of the syntax annotations. The name on the wire is `syntax`. -/
  | rows
  deriving DecidableEq, Repr

namespace Level

/-- Each level. -/
def all : List Level := [.words, .rows]

/-- The name of a level on the wire. -/
def name : Level → String
  | .words => "words"
  | .rows => "syntax"

/-- The level with the name `name`. -/
def parse (name : String) : Option Level := all.find? (·.name == name)

/-- What a packet of a level shows to its reader. -/
def saw : Level → List Seen
  | .words => [.text, .words]
  | .rows => [.text, .words, .rows]

end Level

/-- The name of a new blind reader: `b` and a number. The number is the smallest one from 1
on that gives a name which is not one of `names`, the names of the readers of the version. -/
def newBlindId (names : List String) : String :=
  let name (index : Nat) : String := s!"b{index + 1}"
  let free := (List.range (names.length + 1)).find? fun index => !names.contains (name index)
  name (free.getD names.length)

/-- The record of a new blind reader with the name `id`, for a packet of the level `level`:
a new context that saw only the packet. -/
def Reader.blind (id : String) (level : Level) : Reader :=
  { id, role := .blind, independence := .fresh, saw := level.saw }

/-- The record of a reader after one more packet, of the level `level`: the reader also saw
what the packet shows. -/
def Reader.shown (reader : Reader) (level : Level) : Reader :=
  { reader with
    saw := Seen.all.filter fun seen => reader.saw.contains seen || level.saw.contains seen }

/-- The number of words of the packet for a request that names no paragraph. A packet of
this size, with its obligations and the rows of its annotations, is a text that a client
takes as one result. -/
def packetWords : Nat := 500

/-- The blocks at the start of a list that have `budget` words or fewer together, by the
word count of each block. -/
private def within : Nat → List Block → List Block
  | _, [] => []
  | budget, block :: rest =>
    let size := wordCount block.words
    if size ≤ budget then block :: within (budget - size) rest else []

/-- The paragraphs that a reader reads in the packet for a request that names none: the
first block of the document, and each block after it while the blocks have `packetWords`
words or fewer together. -/
def firstParas : List Block → List ParaId
  | [] => []
  | first :: rest =>
    (first :: within (packetWords - wordCount first.words) rest).map (·.id)

/-- The paragraphs of a blind packet. -/
structure Packet where
  /-- The blocks of the packet in text order, to the last block that the reader reads, each
  with the answer to "does the reader read it in this packet?". A block that the reader does
  not read is context: the packet has its text only. -/
  blocks : List (Block × Bool)
  /-- The ids of the blocks after them, in text order. -/
  later : List ParaId
  /-- The paragraphs of the next packet: the first of the later blocks, by the rule of
  `firstParas`. -/
  next : List ParaId
  deriving DecidableEq, Repr

namespace Packet

/-- The packet for a reader that reads the paragraphs `asked` of a document with the blocks
`blocks`. The packet of a new reader starts at the start of the document (`fromStart`). One
more packet for a reader starts at the first block that the reader reads. -/
def of (blocks : List Block) (asked : List ParaId) (fromStart : Bool) : Packet :=
  let isAsked (block : Block) : Bool := asked.contains block.id
  let count := blocks.length - (blocks.reverse.takeWhile (!isAsked ·)).length
  let upToLast := blocks.take count
  let shown := if fromStart then upToLast else upToLast.dropWhile (!isAsked ·)
  let rest := blocks.drop count
  { blocks := shown.map fun block => (block, isAsked block)
    later := rest.map (·.id)
    next := firstParas rest }

/-- The blocks that the reader reads. -/
def asked (packet : Packet) : List Block := (packet.blocks.filter (·.2)).map (·.1)

/-- The blocks of the context. -/
def context (packet : Packet) : List Block := (packet.blocks.filter (!·.2)).map (·.1)

end Packet

end Baroco.Read
