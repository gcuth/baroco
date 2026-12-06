import Baroco.Read.Reader
import Baroco.Source.Block

/-!
# Blind packets

A blind packet is everything a blind reader may see of a version of a
document, and nothing more: the text of the paragraphs the reader reads and
the text before them, the word tables, the obligations of those paragraphs
and, at level `syntax`, the rows of the syntax annotations.

This module holds the parts of a packet that do not depend on the response
format: the level, the reader's record, and the paragraphs. A paragraph's text
in a packet is the text as a reader of the document sees it (`Block.shown`),
without HTML comments.

A request can name the paragraphs the reader reads. A new reader's packet
holds the text from the start of the document to the last named paragraph;
any unnamed paragraph in between is context, and the packet holds only its
text. A follow-up packet for the same reader starts at the first named
paragraph, because the reader already has the text before it from earlier
packets. A reader who reads a long document in many packets therefore never
receives the same text twice.

A request that names no paragraph gets the first paragraphs of the document,
so that a packet of a long document still fits in one result. Every packet
lists the paragraphs after it and proposes the first of them as the next
packet's paragraphs, which the reader asks for in the next call.
-/

namespace Baroco.Read

open Baroco.Source

/-- The level of a blind packet. -/
inductive Level where
  /-- The text, the word tables and the obligations. -/
  | words
  /-- Also the rows of the syntax annotations. The wire name is `syntax`. -/
  | rows
  deriving DecidableEq, Repr

namespace Level

/-- Every level. -/
def all : List Level := [.words, .rows]

/-- Wire name of a level. -/
def name : Level → String
  | .words => "words"
  | .rows => "syntax"

/-- Parses a wire name into a level. -/
def parse (name : String) : Option Level := all.find? (·.name == name)

/-- What a packet at this level shows its reader. -/
def saw : Level → List Seen
  | .words => [.text, .words]
  | .rows => [.text, .words, .rows]

end Level

/-- Name for a new blind reader: `b` followed by the smallest number from 1 up that does not
clash with `names`, the readers of the version. -/
def newBlindId (names : List String) : String :=
  let name (index : Nat) : String := s!"b{index + 1}"
  let free := (List.range (names.length + 1)).find? fun index => !names.contains (name index)
  name (free.getD names.length)

/-- Record of a new blind reader called `id`, for a packet at `level`: a new context that saw
only the packet. -/
def Reader.blind (id : String) (level : Level) : Reader :=
  { id, role := .blind, independence := .fresh, saw := level.saw }

/-- Updates a reader's record after a further packet at `level`: the reader has now also seen
what that packet shows. -/
def Reader.shown (reader : Reader) (level : Level) : Reader :=
  { reader with
    saw := Seen.all.filter fun seen => reader.saw.contains seen || level.saw.contains seen }

/-- Word budget of the packet for a request that names no paragraph. A packet of this size,
with its obligations and annotation rows, fits in one result for a client. -/
def packetWords : Nat := 500

/-- The longest prefix of a list of blocks whose word counts add up to at most `budget`. -/
private def within : Nat → List Block → List Block
  | _, [] => []
  | budget, block :: rest =>
    let size := wordCount block.words
    if size ≤ budget then block :: within (budget - size) rest else []

/-- Paragraphs the reader reads when the request names none: the first block of the
document, then each following block while the total stays within `packetWords` words. The
first block is always included, however long it is. -/
def firstParas : List Block → List ParaId
  | [] => []
  | first :: rest =>
    (first :: within (packetWords - wordCount first.words) rest).map (·.id)

/-- The paragraphs of a blind packet. -/
structure Packet where
  /-- Blocks of the packet in text order, up to the last block the reader reads, each paired
  with whether the reader reads it in this packet. A block the reader does not read is
  context: the packet holds only its text. -/
  blocks : List (Block × Bool)
  /-- Ids of the blocks that follow, in text order. -/
  later : List ParaId
  /-- Paragraphs proposed for the next packet: the first of the later blocks, chosen as in
  `firstParas`. -/
  next : List ParaId
  deriving DecidableEq, Repr

namespace Packet

/-- Builds the packet for a reader who reads the paragraphs `asked` of a document. A new
reader's packet starts at the start of the document (`fromStart`); a follow-up packet starts
at the first block the reader reads. -/
def of (blocks : List Block) (asked : List ParaId) (fromStart : Bool) : Packet :=
  let isAsked (block : Block) : Bool := asked.contains block.id
  let count := blocks.length - (blocks.reverse.takeWhile (!isAsked ·)).length
  let upToLast := blocks.take count
  let shown := if fromStart then upToLast else upToLast.dropWhile (!isAsked ·)
  let rest := blocks.drop count
  { blocks := shown.map fun block => (block, isAsked block)
    later := rest.map (·.id)
    next := firstParas rest }

/-- Blocks the reader reads. -/
def asked (packet : Packet) : List Block := (packet.blocks.filter (·.2)).map (·.1)

/-- Blocks included only as context. -/
def context (packet : Packet) : List Block := (packet.blocks.filter (!·.2)).map (·.1)

end Packet

end Baroco.Read
