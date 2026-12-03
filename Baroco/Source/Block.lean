import Baroco.Source.Inline
import Baroco.Source.Line
import Baroco.Source.Token

/-!
# Blocks

The segmenter cuts a source into blocks. A block covers whole lines, from the
first byte of its first line to the end of its last line, without the line
end. Each line that is not blank is in one block, so the segmenter drops
nothing: a byte outside every block is whitespace.

A block that holds text is a paragraph in the sense of the specification: the
unit of annotation, with an id `p01`, `p02`, ... There are five kinds of them:
a paragraph, a heading, a list item, a block quotation and a footnote
definition. The marker of such a block, for example `#`, `>` or `-`, is
markup: the tokenizer does not read it. A block of text also has inline
spans, which `Inline.lean` finds: the delimiters of emphasis and of a link
are markup, and a code span, a citation, a footnote reference, mathematics
and an HTML comment are opaque.

A block that holds no text for annotation is a code block, an HTML comment or
a construct that the segmenter does not read, such as a table. The server
reports each construct of the last kind.

The rules for the lines follow CommonMark where the two overlap:

* A blank line ends a block. A code block, a comment and display mathematics
  end at their closing line.
* A line that starts no block continues a block of text before it.
* A list item with a number other than 1, an empty list item and a link
  reference definition do not interrupt a block of text.
* A line with 4 spaces or more at its start continues a block of text. Where
  there is none, it starts a construct that the segmenter does not read,
  unless it is a list item below a list item.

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
    let id : ParaId := ⟨numberOf digits⟩
    if !digits.isEmpty && digits.all Char.isDigit && id.toString == text then some id else none
  | _ => none

/-- The kind of a block that holds text. -/
inductive TextKind where
  /-- A paragraph. -/
  | para
  /-- A heading with 1 to 6 characters `#`. -/
  | heading (level : Nat)
  /-- A list item. -/
  | item
  /-- A block quotation. -/
  | quote
  /-- A footnote definition. -/
  | footnote
  deriving DecidableEq, Repr

/-- The name of a kind on the wire and in a text for a reader. -/
def TextKind.name : TextKind → String
  | .para => "para"
  | .heading _ => "heading"
  | .item => "item"
  | .quote => "quote"
  | .footnote => "footnote"

/-- A block of the source that holds text. -/
structure Block where
  /-- The id of the block. -/
  id : ParaId
  /-- The kind of the block. -/
  kind : TextKind := .para
  /-- The byte offset of the first byte of the block in the source. -/
  start : Nat
  /-- The byte offset after the last byte of the block. -/
  stop : Nat
  /-- The characters of the block. -/
  text : List Char
  /-- The markup of the block, in the order of the first bytes: the markers of the block and
  the inline spans. A span can be inside another span. -/
  marks : List Mark := []
  deriving DecidableEq, Repr

/-- The kind of a block that holds no text for annotation. -/
inductive OtherKind where
  /-- A code block between two fences. -/
  | code
  /-- An HTML comment. -/
  | comment
  /-- A construct that the segmenter does not read. `what` names it for a reader. -/
  | unsupported (what : String)
  deriving DecidableEq, Repr

/-- The name of a kind on the wire. -/
def OtherKind.name : OtherKind → String
  | .code => "code"
  | .comment => "comment"
  | .unsupported _ => "unsupported"

/-- A block of the source that holds no text for annotation. -/
structure Other where
  /-- The kind of the block. -/
  kind : OtherKind
  /-- The byte offset of the first byte of the block in the source. -/
  start : Nat
  /-- The byte offset after the last byte of the block. -/
  stop : Nat
  /-- The characters of the block. -/
  text : List Char
  deriving DecidableEq, Repr

/-- A block of the source. -/
inductive Part where
  /-- A block that holds text. -/
  | text (block : Block)
  /-- A block that holds no text for annotation. -/
  | other (other : Other)
  deriving DecidableEq, Repr

/-- The byte offset of the first byte of a block. -/
def Part.start : Part → Nat
  | .text block => block.start
  | .other block => block.start

/-- The byte offset after the last byte of a block. -/
def Part.stop : Part → Nat
  | .text block => block.stop
  | .other block => block.stop

/-! ## Runs of lines -/

/-- The names of the constructs that the segmenter does not read. -/
def thematicBreak : String := "a thematic break or a setext heading"

@[inherit_doc thematicBreak]
def displayMathematics : String := "display mathematics"

@[inherit_doc thematicBreak]
def table : String := "a table"

@[inherit_doc thematicBreak]
def htmlBlock : String := "an HTML block"

@[inherit_doc thematicBreak]
def indentedBlock : String := "an indented block"

@[inherit_doc thematicBreak]
def referenceDefinition : String := "a link reference definition"

@[inherit_doc thematicBreak]
def openCode : String := "a code block that no fence closes"

@[inherit_doc thematicBreak]
def openComment : String := "an HTML comment that no \"-->\" closes"

@[inherit_doc thematicBreak]
def commentWithText : String := "an HTML comment with text after its end"

/-- A run of lines that is one block, before the block has an id. The lines are in order. -/
private inductive Raw where
  /-- A block that holds text. -/
  | text (kind : TextKind) (lines : List Line)
  /-- A block that holds no text for annotation. -/
  | other (kind : OtherKind) (lines : List Line)

/-- The run of lines that the segmenter reads. The lines are in reverse order. -/
private inductive Run where
  /-- No block is open. -/
  | none
  /-- A block of text. A line that starts no block continues it. -/
  | text (kind : TextKind) (lines : List Line)
  /-- A code block that a fence of `length` characters `mark` opened. -/
  | code (mark : Char) (length : Nat) (lines : List Line)
  /-- An HTML comment that is not closed yet. -/
  | comment (lines : List Line)
  /-- Display mathematics that is not closed yet. -/
  | math (lines : List Line)
  /-- A construct that the segmenter does not read. It goes on to the next blank line. -/
  | unread (what : String) (lines : List Line)

/-- The block of the lines of a run, when the source ends or a new block starts. A code
block, a comment and display mathematics end only with their closing line, so such a run is
open only when the source ends: the block then has no end, and the segmenter does not read
it. -/
private def Run.close : Run → List Raw
  | .none => []
  | .text kind lines => [.text kind lines.reverse]
  | .code _ _ lines => [.other (.unsupported openCode) lines.reverse]
  | .comment lines => [.other (.unsupported openComment) lines.reverse]
  | .math lines => [.other (.unsupported displayMathematics) lines.reverse]
  | .unread what lines => [.other (.unsupported what) lines.reverse]

/-- Is a block of text open? -/
private def Run.isText : Run → Bool
  | .text _ _ => true
  | _ => false

/-- The run with one more line. A run with no block starts a paragraph. -/
private def Run.add (line : Line) : Run → Run
  | .none => .text .para [line]
  | .text kind lines => .text kind (line :: lines)
  | .code mark length lines => .code mark length (line :: lines)
  | .comment lines => .comment (line :: lines)
  | .math lines => .math (line :: lines)
  | .unread what lines => .unread what (line :: lines)

/-- Does the line end display mathematics: is `$$` at its end? -/
private def endsMathematics (line : Line) : Bool :=
  ['$', '$'].isPrefixOf (line.text.reverse.dropWhile isSpace)

/--
Read one line. The result is the blocks that the line completes, and the run
after the line.

`afterItem` says that the last block before the line is a list item. Only then
is a list item with 4 spaces or more at its start a list item.
-/
private def step (run : Run) (afterItem : Bool) (line : Line) : List Raw × Run :=
  let kind := line.kind
  /- The line starts a block of its own, and the run goes on with `next`. -/
  let starts (next : Run) : List Raw × Run := (run.close, next)
  /- The line is a complete block. -/
  let alone (raw : Raw) : List Raw × Run := (run.close ++ [raw], .none)
  /- The line continues the run. -/
  let continues : List Raw × Run := ([], run.add line)
  match run with
  | .code mark length lines =>
    if kind == .fence mark length true ||
        (match kind with
         | .fence other count true => other == mark && count ≥ length
         | _ => false) then
      ([.other .code (line :: lines).reverse], .none)
    else continues
  | .comment lines =>
    match commentEnd line.text with
    | .none => continues
    | .bare => ([.other .comment (line :: lines).reverse], .none)
    | .withText => ([.other (.unsupported commentWithText) (line :: lines).reverse], .none)
  | .math lines =>
    if endsMathematics line then
      ([.other (.unsupported displayMathematics) (line :: lines).reverse], .none)
    else continues
  | _ =>
    /- A line that starts no block of text: it continues a block of text, or it starts or
    continues a construct that the segmenter does not read. -/
    let unread (what : String) : List Raw × Run :=
      if run.isText then continues
      else match run with
        | .unread _ _ => continues
        | _ => starts (.unread what [line])
    match kind with
    | .blank => starts .none
    | .fence mark length _ => starts (.code mark length [line])
    | .math closed =>
      if closed then alone (.other (.unsupported displayMathematics) [line])
      else starts (.math [line])
    | .comment ending =>
      match ending with
      | .none => starts (.comment [line])
      | .bare => alone (.other .comment [line])
      | .withText => alone (.other (.unsupported commentWithText) [line])
    | .heading level => alone (.text (.heading level) [line])
    | .rule => alone (.other (.unsupported thematicBreak) [line])
    | .quote =>
      match run with
      | .text .quote _ => continues
      | _ => starts (.text .quote [line])
    | .item number empty =>
      let interrupts := match number with
        | some first => first == 1
        | none => !empty
      if (indentOf line.text).1 ≥ 4 && !afterItem then unread indentedBlock
      else match run with
        | .text .item _ => starts (.text .item [line])
        | .text _ _ => if interrupts then starts (.text .item [line]) else continues
        | _ => starts (.text .item [line])
    | .footnote => starts (.text .footnote [line])
    | .reference =>
      if run.isText then continues else alone (.other (.unsupported referenceDefinition) [line])
    | .table =>
      match run with
      | .unread _ _ => continues
      | _ => starts (.unread table [line])
    | .html => unread htmlBlock
    | .indented => unread indentedBlock
    | .text =>
      match run with
      | .unread what _ => if what == indentedBlock then starts (.text .para [line]) else continues
      | _ => continues

/-- The blocks of some lines, as runs of lines. -/
private def rawsFrom (run : Run) (afterItem : Bool) : List Line → List Raw
  | [] => run.close
  | line :: rest =>
    let (done, next) := step run afterItem line
    let isItem : Raw → Bool
      | .text .item _ => true
      | _ => false
    let after := match next with
      | .text .item _ => true
      | .none => (done.getLast?.map isItem).getD afterItem
      | _ => false
    done ++ rawsFrom next after rest

/-! ## Markup at the start of a line -/

/-- The whitespace at the start of a line: spaces and tabs. -/
private def lead (text : List Char) : List Char := text.takeWhile fun c => c == ' ' || c == '\t'

/-- The marks of the characters `>` at the start of a line of a block quotation. `offset` is
the byte offset of the first of the characters. -/
private def quoteMarks (offset : Nat) : List Char → List Mark
  | ' ' :: rest | '\t' :: rest => quoteMarks (offset + 1) rest
  | '>' :: rest => { start := offset, stop := offset + 1 } :: quoteMarks (offset + 1) rest
  | _ => []

/-- The marks of a heading: the characters `#` at its start, and the characters `#` at its
end if a space is before them. -/
private def headingMarks (offset : Nat) (text : List Char) : List Mark :=
  let first := offset + byteLength (lead text)
  let body := text.drop (lead text).length
  let level := (body.takeWhile (· == '#')).length
  let content := (body.drop level).reverse.dropWhile isSpace
  let closing := (content.takeWhile (· == '#')).length
  let before := content.drop closing
  let last := first + level + byteLength before
  { start := first, stop := first + level } ::
    (if closing > 0 && before.head?.any isSpace then [{ start := last, stop := last + closing }]
     else [])

/-- The marks of the line at the byte `offset` of a block of the kind `kind`. `isFirst` says
that the line is the first line of the block, which has the marker of the block. -/
private def lineMarks (kind : TextKind) (isFirst : Bool) (offset : Nat) (text : List Char) :
    List Mark :=
  let first := offset + byteLength (lead text)
  let body := text.drop (lead text).length
  match kind, isFirst with
  | .quote, _ => quoteMarks offset text
  | .heading _, true => headingMarks offset text
  | .item, true =>
    let digits := (body.takeWhile Char.isDigit).length
    [{ start := first, stop := first + (if digits == 0 then 1 else digits + 1) }]
  | .footnote, true =>
    let label := body.takeWhile (· != ']')
    [{ start := first, stop := first + byteLength label + 2 }]
  | _, _ => []

/-- The characters of a text, with a space for each byte of the markers `markers`. `offset`
is the byte offset of the first character. The inline scanner reads this text, so that it
does not read a marker as inline markup, and the byte offsets stay the same. -/
private def withoutMarkers (markers : List Mark) (offset : Nat) : List Char → List Char
  | [] => []
  | c :: rest =>
    let inMarker := markers.any fun marker => marker.start ≤ offset && offset < marker.stop
    (if inMarker then List.replicate c.utf8Size ' ' else [c]) ++
      withoutMarkers markers (offset + c.utf8Size) rest

/-- The block of text with the number `number`, the kind `kind` and the lines
`first :: more`. -/
private def textBlock (number : Nat) (kind : TextKind) (first : Line) (more : List Line) : Block :=
  let lines := first :: more
  let text := (lines.map (·.text)).intersperse ['\n'] |>.flatten
  let markers := lines.zipIdx.flatMap fun (line, index) =>
    lineMarks kind (index == 0) (line.start - first.start) line.text
  { id := ⟨number⟩
    kind
    start := first.start
    stop := (more.getLast?.getD first).stop
    text
    marks := sortBy (fun one other => one.start < other.start)
      (markers ++ inlineMarks (withoutMarkers markers 0 text)) }

/-- The blocks of some runs of lines, where the next block of text gets the number
`number`. -/
private def partsFrom (number : Nat) : List Raw → List Part
  | [] => []
  | .text kind (first :: more) :: rest =>
    .text (textBlock number kind first more) :: partsFrom (number + 1) rest
  | .other kind (first :: more) :: rest =>
    .other { kind
             start := first.start
             stop := (more.getLast?.getD first).stop
             text := ((first :: more).map (·.text)).intersperse ['\n'] |>.flatten } ::
      partsFrom number rest
  | _ :: rest => partsFrom number rest

/-- The blocks of a source, in order. The blocks of text have the ids `p01`, `p02`, ... -/
def layout (source : List Char) : List Part :=
  partsFrom 1 (rawsFrom .none false (lines source))

/-- The blocks of text of some blocks. -/
def textBlocks (parts : List Part) : List Block :=
  parts.filterMap fun
    | .text block => some block
    | .other _ => none

/-- The blocks that hold no text for annotation. -/
def otherBlocks (parts : List Part) : List Other :=
  parts.filterMap fun
    | .text _ => none
    | .other block => some block

/-- The blocks of text of a source, in order, with the ids `p01`, `p02`, ... -/
def segment (source : List Char) : List Block := textBlocks (layout source)

/-! ## Tokens and words -/

/--
The tokens of a text outside the stretches of bytes `hidden`, which are in
order and do not overlap. `index` is the number of the next token, and
`offset` is the byte offset of the first character of `text`.

The text between two stretches is tokenized by itself, so a token does not go
across markup.
-/
def tokensOutside (index offset : Nat) (text : List Char) : List (Nat × Nat) → List Token
  | [] => tokensFrom index offset (pieces text)
  | (start, stop) :: rest =>
    match takeBytes (start - offset) text, dropBytes (stop - offset) text with
    | some before, some after =>
      let tokens := tokensFrom index offset (pieces before)
      tokens ++ tokensOutside (index + tokens.length) stop after rest
    | _, _ => tokensFrom index offset (pieces text)

/-- The tokens of a block, with byte offsets from the start of the block. No token has a
byte of markup: a marker, a delimiter or an opaque span. -/
def Block.tokens (block : Block) : List Token :=
  tokensOutside 0 0 block.text (hiddenBytes block.marks)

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

/-- A place: a span of words in one paragraph. A finding points at a place, and a reading
names the words that it means by their place. -/
structure Place where
  /-- The paragraph. -/
  para : ParaId
  /-- The words. -/
  span : Span
  deriving DecidableEq, Repr

/-- Does the place `first` start before the place `second` in the order of the text? `order`
has the paragraphs of the document in the order of the text. A place of no paragraph of the
document starts before nothing. -/
def Place.startsBefore (order : List ParaId) (first second : Place) : Bool :=
  match order.idxOf? first.para, order.idxOf? second.para with
  | some a, some b => a < b || (a == b && first.span.start < second.span.start)
  | _, _ => false

/-- Is the span `first` before the span `second` in text order: by the first word, then by
the word after the last word? -/
def Span.isBefore (first second : Span) : Bool :=
  first.start < second.start || (first.start == second.start && first.stop < second.stop)

/-- The characters of a text that are outside each of the stretches of bytes `hidden`.
`offset` is the byte offset of the first character. -/
private def outside (hidden : List (Nat × Nat)) (offset : Nat) : List Char → List Char
  | [] => []
  | c :: rest =>
    let isShown := hidden.all fun (start, stop) => offset < start || stop ≤ offset
    (if isShown then [c] else []) ++ outside hidden (offset + c.utf8Size) rest

/-- The stretches of bytes of the HTML comments in a block. -/
private def Block.comments (block : Block) : List (Nat × Nat) :=
  (block.marks.filter (·.kind == .comment)).map fun mark => (mark.start, mark.stop)

/-- The text of a block as a reader of the document sees it: the characters of the block
without its HTML comments. An author writes a comment for the author, so a comment is no
text of the document. The other markup stays. -/
def Block.shown (block : Block) : List Char := outside block.comments 0 block.text

/-- The text of the words of a span of a block, where `words` are the words of the block
(`Block.words`): the characters from the first byte of the first word to the last byte of
the last word, without an HTML comment between them. There is no text for an empty span or
for a span that is not inside the block. A caller that has the words of the block gives
them, so that the block is not cut into words one more time. -/
def Block.quoteIn (block : Block) (words : List Word) (span : Span) : Option (List Char) :=
  if span.start < span.stop then
    match words[span.start]?, words[span.stop - 1]? with
    | some first, some last =>
      (slice block.text first.start last.stop).map (outside block.comments first.start)
    | _, _ => none
  else none

/-- The text of the words of a span of a block (`Block.quoteIn`). -/
def Block.quote (block : Block) (span : Span) : Option (List Char) :=
  block.quoteIn block.words span

end Baroco.Source
