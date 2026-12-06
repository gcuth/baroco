import Baroco.Source.Block

/-!
# Segmentation check

The segmenter and the inline scanner are search, so they can be wrong. This
module is the small checker for their output. It never calls them, and it
treats their result as data. It checks that:

* the blocks are in order, every block is the slice of the source at its byte
  range, and every byte outside the blocks is whitespace;
* in a text block, every byte is in exactly one token or stretch of markup, or
  is whitespace, and every token is the slice of the block at its byte range
  and contains no whitespace;
* the words of a token are consecutive slices of it, from its first byte to
  its last;
* every typed span has the shape of its type, and no two spans cross.

`check` returns the faults it finds. No faults means that no byte of the
source is skipped or read twice.
-/

namespace Baroco.Source.Cover

/-- A stretch of bytes that a text must contain: its byte range and, if they are known, the
characters it must hold. -/
structure Stretch where
  /-- The first byte. -/
  start : Nat
  /-- The byte after the last one. -/
  stop : Nat
  /-- The characters that the stretch must hold, if they are fixed. -/
  form : Option (List Char) := none

/-- Splits a text that starts at byte `offset` at byte `target`, and returns the characters
before and after the cut. Returns `none` if the text ends before `target` or `target` falls
inside a character. -/
def upTo (target : Nat) : Nat → List Char → Option (List Char × List Char)
  | offset, [] => if offset == target then some ([], []) else none
  | offset, c :: rest =>
    if offset == target then some ([], c :: rest)
    else if offset + c.utf8Size ≤ target then
      (upTo target (offset + c.utf8Size) rest).map fun (taken, after) => (c :: taken, after)
    else none

/--
Whether the stretches tile the text: they are in order, each holds at least one
byte and the characters it must hold, and every character outside them is
whitespace.

`offset` is the byte offset of the first character in `chars`.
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

/-! ## Span shapes -/

/-- Whether the text starts with `first` and ends with `last`, with at least one character
between them. -/
private def isBetween (first last : List Char) (text : List Char) : Bool :=
  first.isPrefixOf text && last.isSuffixOf text && text.length > first.length + last.length

/-- Whether `text` has the shape of the marker of a block of kind `kind`. A paragraph has no
marker. -/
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

/-- Whether the text of an inline span has the shape of its kind. `offset` is the byte offset
of the span in its block. -/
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

/-- Whether two marks do not cross, that is, one lies before or inside the other. -/
def apart (first second : Mark) : Bool :=
  first.stop ≤ second.start || second.stop ≤ first.start ||
  (first.start ≤ second.start && second.stop ≤ first.stop) ||
  (second.start ≤ first.start && first.stop ≤ second.stop)

/-! ## Checking a text block -/

/-- Reports faults in the words of some tokens. The words of a token must be consecutive
slices of it, from its first byte to its last. -/
private def wordFaults (text : List Char) : List Token → List Word → List String
  | [], [] => []
  | [], word :: _ => [s!"the word {word.index} is in no token"]
  | token :: tokens, words =>
    let own := words.takeWhile (·.token == token.index)
    let stretches : List Stretch := own.map fun word =>
      { start := word.start, stop := word.stop, form := some word.chars }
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
Reports the faults of one text block: in its marks, its `tokens` and its
`words`.

The tokens and words are arguments, so that the check treats them as data.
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
    { start := token.start, stop := token.stop, form := some token.chars }
  let stretches := sortBy (fun first second => first.start < second.start) (hidden ++ read)
  let partition :=
    if tiles 0 block.text stretches then []
    else ["a byte is in no token, in no markup and is no whitespace, or it is in two of them"]
  let spaces :=
    if tokens.all fun token => token.chars.all (!isSpace ·) then []
    else ["a token has whitespace"]
  shapes ++ crossing ++ partition ++ spaces ++ wordFaults block.text tokens words

/-! ## Checking a source -/

/--
Reports the faults in the segmentation of a source into the blocks `parts`.
Every fault is a sentence. A fault in a text block starts with the block's id
(`In p03, …`); the two faults of the whole source (the blocks do not fit it,
or two blocks share an id) name no block.

The check reads the tokens and words of every text block. No faults means that
the blocks, spans, tokens and words all fit the source.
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
