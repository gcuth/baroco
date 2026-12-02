import Baroco.Source.Token

/-!
# Blocks

The segmenter cuts a source into blocks. A block that holds text is a
paragraph in the sense of the specification: the unit of annotation, with an
id `p01`, `p02`, ...

This first part reads paragraphs only: a paragraph is a run of lines that are
not blank. A block covers whole lines, from the first byte of its first line to
the end of its last line, without the line end. A byte outside every block is
whitespace.

The segmenter is not on trust: `Cover.check` validates its output.
-/

namespace Baroco.Source

/-- The id of a paragraph. The id `p07` has the number 7. -/
structure ParaId where
  /-- The number of the paragraph. -/
  number : Nat
  deriving DecidableEq, Repr

/-- The text of an id: `p` and the number, with two digits at least. -/
def ParaId.toString (id : ParaId) : String :=
  if id.number < 10 then s!"p0{id.number}" else s!"p{id.number}"

instance : ToString ParaId := ⟨ParaId.toString⟩

/-- The id with the text `text`, if `text` is the text of an id. -/
def ParaId.parse (text : String) : Option ParaId :=
  match text.toList with
  | 'p' :: digits =>
    match (String.ofList digits).toNat? with
    | some number => if (ParaId.mk number).toString == text then some ⟨number⟩ else none
    | none => none
  | _ => none

/-- A line of the source, without its line end. -/
structure Line where
  /-- The byte offset of the first byte of the line. -/
  start : Nat
  /-- The characters of the line. -/
  text : List Char
  deriving DecidableEq, Repr

/-- The byte offset after the last byte of a line. -/
def Line.stop (line : Line) : Nat := line.start + byteLength line.text

/-- Is the line blank: does it hold only whitespace? -/
def Line.isBlank (line : Line) : Bool := line.text.all isSpace

/--
The lines of a text from the byte offset `offset` on.

`start` is the offset of the first byte of the current line, and `open` holds
its characters so far, last character first.
-/
def linesFrom (offset start : Nat) («open» : List Char) : List Char → List Line
  | [] => if «open».isEmpty then [] else [{ start, text := «open».reverse }]
  | c :: rest =>
    let next := offset + c.utf8Size
    if c == '\n' then { start, text := «open».reverse } :: linesFrom next next [] rest
    else linesFrom next start (c :: «open») rest

/-- The lines of a source. A line end at the end of the source starts no new line. -/
def lines (source : List Char) : List Line := linesFrom 0 0 [] source

/-- A block of the source. -/
structure Block where
  /-- The id of the block. -/
  id : ParaId
  /-- The byte offset of the first byte of the block in the source. -/
  start : Nat
  /-- The byte offset after the last byte of the block. -/
  stop : Nat
  /-- The characters of the block. -/
  text : List Char
  deriving DecidableEq, Repr

/-- The block with the number `number` that holds the lines `first :: more`. -/
private def paragraph (number : Nat) (first : Line) (more : List Line) : Block :=
  { id := ⟨number⟩
    start := first.start
    stop := (more.getLast?.getD first).stop
    text := (first :: more).map (·.text) |> List.intersperse ['\n'] |>.flatten }

/--
The blocks of some lines, where the next block gets the number `number`.

`open` holds the lines of the current paragraph, last line first.
-/
def blocksFrom (number : Nat) («open» : List Line) : List Line → List Block
  | [] =>
    match «open».reverse with
    | [] => []
    | first :: more => [paragraph number first more]
  | line :: rest =>
    if line.isBlank then
      match «open».reverse with
      | [] => blocksFrom number [] rest
      | first :: more => paragraph number first more :: blocksFrom (number + 1) [] rest
    else blocksFrom number (line :: «open») rest

/-- The blocks of a source, in order, with the ids `p01`, `p02`, ... -/
def segment (source : List Char) : List Block := blocksFrom 1 [] (lines source)

/-- The tokens of a block, with byte offsets from the start of the block. -/
def Block.tokens (block : Block) : List Token := tokenize block.text

/-- The words of a block. -/
def Block.words (block : Block) : List Word := Source.words block.tokens

/-- A span: the words of one paragraph from the number `start` up to, and without, the
number `stop`. -/
structure Span where
  /-- The number of the first word of the span. -/
  start : Nat
  /-- The number after the last word of the span. -/
  stop : Nat
  deriving DecidableEq, Repr

/-- Is the span `first` before the span `second` in text order: by the first word, then by
the word after the last word? -/
def Span.isBefore (first second : Span) : Bool :=
  first.start < second.start || (first.start == second.start && first.stop < second.stop)

/-- The text of the words of a span of a block: the characters from the first byte of the
first word to the last byte of the last word. There is no text for an empty span or for a
span that is not inside the block. -/
def Block.quote (block : Block) (span : Span) : Option (List Char) :=
  let words := block.words
  if span.start < span.stop then
    match words[span.start]?, words[span.stop - 1]? with
    | some first, some last => slice block.text first.start last.stop
    | _, _ => none
  else none

end Baroco.Source
