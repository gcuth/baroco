import Baroco.Source.Block

/-!
# The check of the segmentation

The segmenter and the inline scanner are search: they can be wrong. This
module is the small check of what they give. It does not call them, and it
reads their result as data:

* The blocks are in order, each block is the slice of the source at its byte
  range, and each byte outside the blocks is whitespace.
* In a block of text, each byte is in one token, in one stretch of markup, or
  is whitespace. A token is the slice of the block at its byte range and has
  no whitespace.
* The words of a token are the slices of the token that follow each other
  from its first byte to its last byte.
* Each typed span has the shape of its type, and two spans do not cross.

`check` gives the faults that it finds. No fault means that no byte of the
source is left out or read twice.
-/

namespace Baroco.Source.Cover

/-- A stretch of bytes of a text that must be there: its byte range, and the characters that
it must have, if they are known. -/
structure Stretch where
  /-- The first byte. -/
  start : Nat
  /-- The byte after the last byte. -/
  stop : Nat
  /-- The characters of the stretch, for a stretch that must have these characters. -/
  form : Option (List Char) := none

/-- The characters of a text from the byte `offset` up to the byte `target`, and the
characters after them. There is no result if the text ends before `target`, or if `target`
is inside a character. -/
def upTo (target : Nat) : Nat → List Char → Option (List Char × List Char)
  | offset, [] => if offset == target then some ([], []) else none
  | offset, c :: rest =>
    if offset == target then some ([], c :: rest)
    else if offset + c.utf8Size ≤ target then
      (upTo target (offset + c.utf8Size) rest).map fun (taken, after) => (c :: taken, after)
    else none

/--
Do the stretches tile the text? The stretches are in order, each has a byte or
more and the characters that it must have, and each character outside the
stretches is whitespace.

`offset` is the byte offset of the first of the characters `chars`.
-/
def tiles (offset : Nat) (chars : List Char) : List Stretch → Bool
  | [] => chars.all isSpace
  | stretch :: rest =>
    stretch.start < stretch.stop && offset ≤ stretch.start &&
    match upTo stretch.start offset chars with
    | some (gap, atStart) =>
      gap.all isSpace &&
      match upTo stretch.stop stretch.start atStart with
      | some (taken, atStop) =>
        stretch.form.all (· == taken) && tiles stretch.stop atStop rest
      | none => false
    | none => false

/-! ## The shape of a typed span -/

/-- Do the characters start and end with the characters `first` and `last`, with one
character or more between them? -/
private def isBetween (first last : List Char) (text : List Char) : Bool :=
  first.isPrefixOf text && last.isSuffixOf text && text.length > first.length + last.length

/-- Does the text of the marker of a block of the kind `kind` have the shape of such a
marker? A paragraph has no marker. -/
def markerShape (kind : TextKind) (text : List Char) : Bool :=
  match kind with
  | .para => false
  | .heading _ => !text.isEmpty && text.all (· == '#')
  | .quote => text == ['>']
  | .item =>
    match text.reverse with
    | [bullet] => ['-', '*', '+'].contains bullet
    | close :: digits => (close == '.' || close == ')') && !digits.isEmpty && digits.all Char.isDigit
    | [] => false
  | .footnote => isBetween ['[', '^'] [']', ':'] text

/-- Does the text of an inline span of the kind `kind` have the shape of this kind? `offset`
is the byte offset of the first byte of the span in its block. -/
def inlineShape (kind : MarkKind) (offset : Nat) (text : List Char) : Bool :=
  match kind with
  | .marker => false
  | .emph => isBetween ['*'] ['*'] text || isBetween ['_'] ['_'] text
  | .strong => isBetween ['*', '*'] ['*', '*'] text || isBetween ['_', '_'] ['_', '_'] text
  | .link textEnd =>
    let inner := (upTo textEnd offset text).map (·.2)
    (text.head? == some '[' && text.getLast? == some ')' &&
      inner.any ([']', '('].isPrefixOf ·)) ||
    (text.head? == some '<' && text.getLast? == some '>' && textEnd == offset + 1 &&
      text.length > 2)
  | .code => isBetween ['`'] ['`'] text
  | .cite =>
    (text.head? == some '[' && text.getLast? == some ']' && text.contains '@') ||
    (text.head? == some '@' && text.length > 1)
  | .note => isBetween ['[', '^'] [']'] text
  | .math => isBetween ['$'] ['$'] text
  | .comment => "<!--".toList.isPrefixOf text && "-->".toList.isSuffixOf text && text.length ≥ 7

/-- Do the two marks not cross: is one of them before the other, or inside the other? -/
def apart (first second : Mark) : Bool :=
  first.stop ≤ second.start || second.stop ≤ first.start ||
  (first.start ≤ second.start && second.stop ≤ first.stop) ||
  (second.start ≤ first.start && first.stop ≤ second.stop)

/-! ## The check of one block of text -/

/-- The faults of the words of some tokens: the words of a token must be slices of the token
that follow each other from its first byte to its last byte. -/
private def wordFaults (text : List Char) : List Token → List Word → List String
  | [], [] => []
  | [], word :: _ => [s!"the word {word.index} is in no token"]
  | token :: tokens, words =>
    let own := words.takeWhile (·.token == token.index)
    let stretches : List Stretch := own.map fun word =>
      { start := word.start, stop := word.stop, form := some word.form.toList }
    let fits :=
      !own.isEmpty && own.head?.any (·.start == token.start) &&
      own.getLast?.any (·.stop == token.stop) &&
      ((own.zip (own.drop 1)).all fun (first, second) => first.stop == second.start) &&
      match upTo token.start 0 text with
      | some (_, atToken) =>
        (upTo token.stop token.start atToken).any fun (taken, _) => tiles token.start taken stretches
      | none => false
    (if fits then [] else [s!"the words of the token {token.index} do not make up the token"]) ++
      wordFaults text tokens (words.drop own.length)

/--
The faults of one block of text: of its marks, of its tokens `tokens` and of
its words `words`.

The tokens and the words are arguments, so that the check reads them as data.
-/
def blockFaults (block : Block) (tokens : List Token) (words : List Word) : List String :=
  let textOf (mark : Mark) : Option (List Char) := slice block.text mark.start mark.stop
  let shapes := block.marks.filterMap fun mark =>
    let fits := (textOf mark).any fun text =>
      if mark.kind == .marker then markerShape block.kind text
      else inlineShape mark.kind mark.start text
    if fits then none
    else some s!"the span at the bytes {mark.start} to {mark.stop} is no {mark.kind.name}"
  let crossing := block.marks.zipIdx.flatMap fun (mark, index) =>
    (block.marks.drop (index + 1)).filterMap fun other =>
      if apart mark other then none
      else some <|
        s!"the spans at the bytes {mark.start} to {mark.stop} and {other.start} to " ++
        s!"{other.stop} cross"
  let hidden : List Stretch := (hiddenBytes block.marks).map fun (start, stop) => { start, stop }
  let read : List Stretch := tokens.map fun token =>
    { start := token.start, stop := token.stop, form := some token.form.toList }
  let stretches := sortBy (fun first second => first.start < second.start) (hidden ++ read)
  let partition :=
    if tiles 0 block.text stretches then []
    else ["a byte is in no token, in no markup and is no whitespace, or it is in two of them"]
  let spaces :=
    if tokens.all fun token => token.form.toList.all (!isSpace ·) then []
    else ["a token has whitespace"]
  shapes ++ crossing ++ partition ++ spaces ++ wordFaults block.text tokens words

/-! ## The check of a source -/

/--
The faults of the segmentation of a source into the blocks `parts`. Each fault
is a sentence that starts with the place of the fault.

The check reads the tokens and the words of each block of text. No fault means
that the blocks, the spans, the tokens and the words fit the source.
-/
def check (source : List Char) (parts : List Part) : List String :=
  let stretches : List Stretch := parts.map fun
    | .text block => { start := block.start, stop := block.stop, form := some block.text }
    | .other block => { start := block.start, stop := block.stop, form := some block.text }
  let blocks :=
    if tiles 0 source stretches then []
    else ["The blocks do not fit the source: a byte outside the blocks is no whitespace, or " ++
          "a block is not the text at its byte range."]
  let ids := (textBlocks parts).map (·.id)
  let repeated := if ids.eraseDups.length == ids.length then [] else ["Two blocks have one id."]
  blocks ++ repeated ++ (textBlocks parts).flatMap fun block =>
    (blockFaults block block.tokens block.words).map fun fault => s!"In {block.id}, {fault}."

end Baroco.Source.Cover
