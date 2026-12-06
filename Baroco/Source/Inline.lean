import Baroco.Sort
import Baroco.Source.Bytes

/-!
# Inline markup

A text block carries markup: the block marker, and inline spans. This module
names the kinds of markup and finds the inline spans of a text.

There are eight kinds of inline span. Three hold text between delimiters, and
the tokenizer reads that text: emphasis, strong emphasis and links. The other
five are opaque, and the tokenizer skips them: code spans, citations, footnote
references, mathematics and HTML comments.

The scanner reads the part of CommonMark and pandoc inline syntax that
argumentative prose uses, with rules that are simple to state:

* A backslash before a punctuation mark makes the mark plain text.
* A code span lies between two backtick runs of the same length.
* Mathematics lies between two `$` characters, where no space follows the
  first, no space precedes the second, and no digit follows the second. It
  also lies between two `$$` runs.
* An HTML comment runs from `<!--` to `-->`.
* A footnote reference is `[^label]`.
* A citation is a pair of square brackets that contains `@key` and is not
  followed by `(`, as in `[@smith2020, p. 12]`. A key without brackets,
  `@smith2020`, is also a citation if no letter or digit comes before the `@`.
* A link is `[text](destination)`. An autolink is `<scheme:...>`.
* Emphasis lies between two `*` or two `_` characters, and strong emphasis
  between two `**` or `__` runs. No space follows the opening delimiter, and
  no space precedes the closing one. A `_` delimiter inside a word is plain
  text. A run of three or more delimiters is plain text.

Incomplete markup is plain text, and the tokenizer reads it.
-/

namespace Baroco.Source

/-- The kind of a stretch of markup in a block. -/
inductive MarkKind where
  /-- A block marker: the `#` of a heading, the `>` of a block quotation, the bullet or
  number of a list item, or the label of a footnote definition. -/
  | marker
  /-- Emphasis: its first and last bytes are delimiters. -/
  | emph
  /-- Strong emphasis: its first two and last two bytes are delimiters. -/
  | strong
  /-- A link. The link text ends at byte offset `textEnd`; the first byte and every byte
  from `textEnd` on are markup. -/
  | link (textEnd : Nat)
  /-- A code span. -/
  | code
  /-- A pandoc-style citation. -/
  | cite
  /-- A footnote reference. -/
  | note
  /-- Mathematics. -/
  | math
  /-- An HTML comment. -/
  | comment
  deriving DecidableEq, Repr

/-- Name of a kind of markup on the wire. -/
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

/-- A stretch of a block that is or contains markup. Offsets count bytes from the start of the
block. -/
structure Mark where
  /-- The offset of the first byte. -/
  start : Nat
  /-- The offset after the last byte. -/
  stop : Nat
  /-- The kind of the markup. -/
  kind : MarkKind := .marker
  deriving DecidableEq, Repr

/-- The byte stretches of a mark that are not text: the delimiters for emphasis, strong
emphasis and links, and the whole mark for every other kind. -/
def Mark.hidden (mark : Mark) : List (Nat × Nat) :=
  match mark.kind with
  | .emph => [(mark.start, mark.start + 1), (mark.stop - 1, mark.stop)]
  | .strong => [(mark.start, mark.start + 2), (mark.stop - 2, mark.stop)]
  | .link textEnd => [(mark.start, mark.start + 1), (textEnd, mark.stop)]
  | _ => [(mark.start, mark.stop)]

/-- The byte stretches of some marks that are not text, in order. -/
def hiddenBytes (marks : List Mark) : List (Nat × Nat) :=
  sortBy (fun first second => first.1 < second.1) (marks.flatMap Mark.hidden)

/-! ## Forward searches -/

/-- The number of characters before the first occurrence of `run`, if there is one. -/
def indexOfRun (run : List Char) : List Char → Option Nat
  | [] => if run.isEmpty then some 0 else none
  | c :: rest =>
    if run.isPrefixOf (c :: rest) then some 0 else (indexOfRun run rest).map (· + 1)

/-- The number of characters before the first run of exactly `length` backticks, if there is
one. `inRun` records that the previous character is a backtick. -/
private def indexOfTicks (length : Nat) (inRun : Bool) : List Char → Option Nat
  | [] => none
  | c :: rest =>
    if c == '`' && !inRun && ((c :: rest).takeWhile (· == '`')).length == length then some 0
    else (indexOfTicks length (c == '`') rest).map (· + 1)

/-- The number of characters before the `$` that closes mathematics: the first `$` with no
space before it and no digit after it. `before` is the character just before the first
one. -/
private def indexOfDollar (before : Char) : List Char → Option Nat
  | [] => none
  | c :: rest =>
    if c == '$' && !isSpace before && !(rest.head?.any Char.isDigit) then some 0
    else (indexOfDollar c rest).map (· + 1)

/-- Whether `c` can occur in a citation key after its first character. -/
def isKeyChar (c : Char) : Bool := c.isAlphanum || "_-:.".toList.contains c

/-- Whether the characters start with a citation key: `@` followed by a letter, a digit or
`_`. -/
private def hasKey : List Char → Bool
  | '@' :: c :: _ => c.isAlphanum || c == '_'
  | _ => false

/-- Whether the characters contain a citation key. -/
private def hasKeyIn : List Char → Bool
  | [] => false
  | c :: rest => hasKey (c :: rest) || hasKeyIn rest

/-- The length in characters of the autolink at the start of the characters, if any: `<`, a
scheme of at least two letters, `:`, characters that are neither spaces nor angle brackets,
and `>`. -/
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

/-! ## Scanner -/

/-- An open emphasis delimiter: its character, length and position. -/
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
  /-- The previous character, if there is one. -/
  before : Option Char
  /-- The open emphasis delimiters, most recent first. -/
  openers : List Opener := []
  /-- The marks found so far, in no particular order. -/
  found : List Mark := []

/-- Advances the scanner past the first `count` characters of `chars`, as plain text or as a
mark. -/
private def Scan.past (scan : Scan) (chars : List Char) (count : Nat) : Scan :=
  let passed := chars.take count
  { scan with offset := scan.offset + byteLength passed, before := passed.getLast? <|> scan.before }

/-- Records the first `count` characters of `chars` as a mark of kind `kind`, and advances
past them. -/
private def Scan.mark (scan : Scan) (chars : List Char) (count : Nat) (kind : MarkKind) : Scan :=
  let after := scan.past chars count
  { after with found := { start := scan.offset, stop := after.offset, kind } :: after.found }

/-- Handles a run of `length` emphasis delimiters `mark`. The run closes the most recent open
delimiter with the same character and length, if it can close; otherwise it opens a new one,
if it can open. `after` is the character after the run. -/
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
Scans characters for marks. `fuel` must be at least the number of characters.

Every step reads one character or one mark. The text of a link is scanned on
its own, so emphasis never crosses the end of a link.
-/
private def scanFrom : Nat → Scan → List Char → List Mark
  | 0, scan, _ | _, scan, [] => scan.found
  | fuel + 1, scan, c :: rest =>
    let chars := c :: rest
    /- Continues after `count` characters of plain text. -/
    let plain (count : Nat) : List Mark := scanFrom fuel (scan.past chars count) (chars.drop count)
    /- Continues after a mark of `count` characters. -/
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
  /-- Whether `c` is an ASCII punctuation mark or symbol, which a backslash can escape. -/
  isSymbolChar (c : Char) : Bool := c.toNat < 128 && !c.isAlphanum && !isSpace c

/-- Finds the inline marks of a text, ordered by their first bytes. -/
def inlineMarks (text : List Char) : List Mark :=
  sortBy (fun first second => first.start < second.start)
    (scanFrom text.length { offset := 0, before := none } text)

end Baroco.Source
