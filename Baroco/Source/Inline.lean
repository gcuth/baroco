import Baroco.Sort
import Baroco.Source.Bytes

/-!
# Markup inside a block

A block of text has markup: the marker of the block, and inline spans. This
module names the kinds of markup and finds the inline spans of a text.

The specification names eight kinds of inline span. Three of them hold text
between delimiters, and the tokenizer reads this text: emphasis, strong
emphasis and a link. The other five are opaque, and the tokenizer does not
read them: a code span, a citation, a footnote reference, mathematics and an
HTML comment.

The scanner reads the part of the inline syntax of CommonMark and of pandoc
that argumentative prose uses, with rules that are simple to state:

* A backslash before a punctuation mark makes the mark plain text.
* A code span is between two runs of backticks of one length.
* Mathematics is between two characters `$`, where no space follows the first
  and no space is before the second, and no digit follows the second. It is
  also between two runs `$$`.
* An HTML comment is from `<!--` to `-->`.
* A footnote reference is `[^label]`.
* A citation is a pair of square brackets with `@key` in it and no `(` after
  it, as in `[@smith2020, p. 12]`. A key with no brackets, `@smith2020`, is a
  citation too, if no letter and no digit is before the `@`.
* A link is `[text](destination)`. An autolink is `<scheme:...>`.
* Emphasis is between two characters `*` or two characters `_`, and strong
  emphasis is between two runs `**` or `__`. No space follows the opening
  delimiter, and no space is before the closing delimiter. A delimiter `_`
  inside a word is plain text. A run of three delimiters or more is plain
  text.

Markup that is not complete is plain text: the tokenizer reads it.
-/

namespace Baroco.Source

/-- The kind of a stretch of markup in a block. -/
inductive MarkKind where
  /-- The marker of a block: `#` of a heading, `>` of a block quotation, the bullet or the
  number of a list item, or the label of a footnote definition. -/
  | marker
  /-- Emphasis: its first byte and its last byte are delimiters. -/
  | emph
  /-- Strong emphasis: its first two bytes and its last two bytes are delimiters. -/
  | strong
  /-- A link. The byte at the offset `textEnd` ends the text of the link; the bytes from
  there on, and the first byte, are markup. -/
  | link (textEnd : Nat)
  /-- A code span. -/
  | code
  /-- A citation in the form of pandoc. -/
  | cite
  /-- A footnote reference. -/
  | note
  /-- Mathematics. -/
  | math
  /-- An HTML comment. -/
  | comment
  deriving DecidableEq, Repr

/-- The name of a kind of markup on the wire. -/
def MarkKind.name : MarkKind → String
  | .marker => "marker"
  | .emph => "emph"
  | .strong => "strong"
  | .link _ => "link"
  | .code => "code"
  | .cite => "cite"
  | .note => "note"
  | .math => "math"
  | .comment => "comment"

/-- A stretch of a block that is markup or that holds markup. The offsets are byte offsets
from the first byte of the block. -/
structure Mark where
  /-- The offset of the first byte. -/
  start : Nat
  /-- The offset after the last byte. -/
  stop : Nat
  /-- The kind of the markup. -/
  kind : MarkKind := .marker
  deriving DecidableEq, Repr

/-- The stretches of bytes of a mark that are not text. For emphasis, strong emphasis and a
link, these are the delimiters. For each other kind, it is the whole mark. -/
def Mark.hidden (mark : Mark) : List (Nat × Nat) :=
  match mark.kind with
  | .emph => [(mark.start, mark.start + 1), (mark.stop - 1, mark.stop)]
  | .strong => [(mark.start, mark.start + 2), (mark.stop - 2, mark.stop)]
  | .link textEnd => [(mark.start, mark.start + 1), (textEnd, mark.stop)]
  | _ => [(mark.start, mark.stop)]

/-- The stretches of bytes of some marks that are not text, in order. -/
def hiddenBytes (marks : List Mark) : List (Nat × Nat) :=
  sortBy (fun first second => first.1 < second.1) (marks.flatMap Mark.hidden)

/-! ## Searches in the characters after a place -/

/-- The number of characters before the first place where the characters `run` are, if there
is such a place. -/
def indexOfRun (run : List Char) : List Char → Option Nat
  | [] => if run.isEmpty then some 0 else none
  | c :: rest =>
    if run.isPrefixOf (c :: rest) then some 0 else (indexOfRun run rest).map (· + 1)

/-- The number of characters before the first run of exactly `length` backticks, if there is
such a run. `inRun` says that the character before is a backtick. -/
private def indexOfTicks (length : Nat) (inRun : Bool) : List Char → Option Nat
  | [] => none
  | c :: rest =>
    if c == '`' && !inRun && ((c :: rest).takeWhile (· == '`')).length == length then some 0
    else (indexOfTicks length (c == '`') rest).map (· + 1)

/-- The number of characters before the character `$` that closes mathematics: no space is
before it, and no digit follows it. `before` is the character before the first character. -/
private def indexOfDollar (before : Char) : List Char → Option Nat
  | [] => none
  | c :: rest =>
    if c == '$' && !isSpace before && !(rest.head?.any Char.isDigit) then some 0
    else (indexOfDollar c rest).map (· + 1)

/-- Is `c` a character of a citation key after its first character? -/
private def isKeyChar (c : Char) : Bool := c.isAlphanum || "_-:.".toList.contains c

/-- Do the characters have a citation key: `@` and a letter, a digit or `_`? -/
private def hasKey : List Char → Bool
  | '@' :: c :: _ => c.isAlphanum || c == '_'
  | _ => false

/-- Is a citation key in the characters? -/
private def hasKeyIn : List Char → Bool
  | [] => false
  | c :: rest => hasKey (c :: rest) || hasKeyIn rest

/-- The number of characters of an autolink at the start of the characters: `<`, a scheme of
two letters or more, `:`, characters that are not spaces and not `<`, and `>`. -/
private def autolinkLength (chars : List Char) : Option Nat :=
  match chars with
  | '<' :: rest =>
    let scheme := rest.takeWhile Char.isAlpha
    match rest.drop scheme.length with
    | ':' :: after =>
      let target := after.takeWhile fun c => !isSpace c && c != '<' && c != '>'
      if scheme.length ≥ 2 && !target.isEmpty && (after.drop target.length).head? == some '>' then
        some (scheme.length + target.length + 3)
      else none
    | _ => none
  | _ => none

/-! ## The scanner -/

/-- A delimiter of emphasis that is open: its character, its length and its place. -/
private structure Opener where
  /-- The character: `*` or `_`. -/
  mark : Char
  /-- The number of characters: 1 or 2. -/
  length : Nat
  /-- The byte offset of the delimiter. -/
  offset : Nat

/-- The state of the scanner at a character. -/
private structure Scan where
  /-- The byte offset of the character. -/
  offset : Nat
  /-- The character before, if there is one. -/
  before : Option Char
  /-- The delimiters of emphasis that are open, the last one first. -/
  openers : List Opener := []
  /-- The marks that the scanner found, in any order. -/
  found : List Mark := []

/-- The state after the scanner went past `count` characters of `chars` as plain text or as
a mark. -/
private def Scan.past (scan : Scan) (chars : List Char) (count : Nat) : Scan :=
  let passed := chars.take count
  { scan with offset := scan.offset + byteLength passed, before := passed.getLast? <|> scan.before }

/-- The state after the scanner found the mark of the kind `kind` in the first `count`
characters of `chars`. -/
private def Scan.mark (scan : Scan) (chars : List Char) (count : Nat) (kind : MarkKind) : Scan :=
  let after := scan.past chars count
  { after with found := { start := scan.offset, stop := after.offset, kind } :: after.found }

/-- The state after a run of `length` delimiters `mark` of emphasis. The run closes the last
open delimiter of its character and its length, if it can close; if not, it opens, if it can
open. `after` is the character after the run. -/
private def Scan.delimiter (scan : Scan) (mark : Char) (length : Nat) (after : Option Char) :
    Scan :=
  let stop := scan.offset + length
  let next : Scan := { scan with offset := stop, before := some mark }
  let wordBefore := scan.before.any Char.isAlphanum
  let wordAfter := after.any Char.isAlphanum
  let canOpen := after.any (!isSpace ·) && (mark == '*' || !wordBefore)
  let canClose := scan.before.any (!isSpace ·) && (mark == '*' || !wordAfter)
  let isPartner (opener : Opener) : Bool := opener.mark == mark && opener.length == length
  match scan.openers.dropWhile (!isPartner ·) with
  | opener :: below =>
    if canClose && length ≤ 2 then
      { next with
        openers := below
        found := { start := opener.offset, stop, kind := if length == 1 then .emph else .strong } ::
          scan.found }
    else if canOpen && length ≤ 2 then
      { next with openers := { mark, length, offset := scan.offset } :: scan.openers }
    else next
  | [] =>
    if canOpen && length ≤ 2 then
      { next with openers := { mark, length, offset := scan.offset } :: scan.openers }
    else next

/--
The marks of some characters. `fuel` is at least the number of the characters.

A step reads one character or one mark. The text of a link is scanned by
itself, so emphasis does not go across the end of a link.
-/
private def scanFrom : Nat → Scan → List Char → List Mark
  | 0, scan, _ | _, scan, [] => scan.found
  | fuel + 1, scan, c :: rest =>
    let chars := c :: rest
    /- Go on after `count` characters of plain text. -/
    let plain (count : Nat) : List Mark := scanFrom fuel (scan.past chars count) (chars.drop count)
    /- Go on after a mark of `count` characters. -/
    let marked (count : Nat) (kind : MarkKind) : List Mark :=
      scanFrom fuel (scan.mark chars count kind) (chars.drop count)
    match c with
    | '\\' => if rest.head?.any isSymbolChar then plain 2 else plain 1
    | '`' =>
      let length := (chars.takeWhile (· == '`')).length
      match indexOfTicks length false (chars.drop length) with
      | some inner => marked (length + inner + length) .code
      | none => plain length
    | '<' =>
      if "<!--".toList.isPrefixOf chars then
        match indexOfRun "-->".toList (chars.drop 4) with
        | some inner => marked (4 + inner + 3) .comment
        | none => plain 1
      else match autolinkLength chars with
        | some count => marked count (.link (scan.offset + 1))
        | none => plain 1
    | '$' =>
      if rest.head? == some '$' then
        match indexOfRun ['$', '$'] (rest.drop 1) with
        | some inner => marked (2 + inner + 2) .math
        | none => plain 2
      else match rest with
        | first :: more =>
          if isSpace first then plain 1
          else match indexOfDollar first more with
            | some inner => marked (inner + 3) .math
            | none => plain 1
        | [] => plain 1
    | '[' =>
      let inner := rest.takeWhile fun d => d != '[' && d != ']'
      let after := rest.drop inner.length
      if after.head? != some ']' then plain 1
      else if inner.head? == some '^' && inner.length > 1 && !inner.any isSpace then
        marked (inner.length + 2) .note
      else if hasKeyIn inner && after.tail.head? != some '(' then marked (inner.length + 2) .cite
      else if after.tail.head? == some '(' then
        match indexOfRun [')'] (after.drop 2) with
        | some target =>
          let textStart := scan.offset + 1
          let textEnd := textStart + byteLength inner
          let count := inner.length + target + 4
          let inText := scanFrom fuel { offset := textStart, before := some '[' } inner
          let linked := scan.mark chars count (.link textEnd)
          scanFrom fuel { linked with found := inText ++ linked.found } (chars.drop count)
        | none => plain 1
      else plain 1
    | '@' =>
      if hasKey chars && !scan.before.any fun b => b.isAlphanum || b == '@' then
        let key := (rest.takeWhile isKeyChar).reverse.dropWhile (fun d => !d.isAlphanum && d != '_')
        marked (key.length + 1) .cite
      else plain 1
    | '*' | '_' =>
      let length := (chars.takeWhile (· == c)).length
      scanFrom fuel (scan.delimiter c length (chars.drop length).head?) (chars.drop length)
    | _ => plain 1
where
  /-- Is `c` an ASCII punctuation mark or symbol, which a backslash can escape? -/
  isSymbolChar (c : Char) : Bool := c.toNat < 128 && !c.isAlphanum && !isSpace c

/-- The inline marks of a text, in the order of their first bytes. -/
def inlineMarks (text : List Char) : List Mark :=
  sortBy (fun first second => first.start < second.start)
    (scanFrom text.length { offset := 0, before := none } text)

end Baroco.Source
