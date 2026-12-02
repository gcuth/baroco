import Baroco.Source.Bytes

/-!
# Lines

The segmenter reads a source line by line. This module cuts a source into
lines and says what each line is, or what it starts, by its first characters.

The source is Markdown, and the segmenter reads the part of Markdown that the
specification names: paragraphs, headings, list items, block quotations,
footnote definitions, code blocks and HTML comments. A line that starts a
different construct, such as a table, has a kind of its own, so that the
segmenter can report the construct and does not read it as text.

The kinds follow CommonMark where the two overlap:

* A line with 4 spaces or more at its start, or with a tab, starts none of the
  constructs, apart from a list item below another list item.
* A heading is an ATX heading: 1 to 6 characters `#`, then a space or the end
  of the line.
* A code fence is 3 or more backticks or tildes.
-/

namespace Baroco.Source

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

/-- How a line ends an HTML comment that is open. -/
inductive CommentEnd where
  /-- The line has no `-->`: the comment goes on. -/
  | none
  /-- The line has `-->`, and only whitespace follows it. -/
  | bare
  /-- The line has `-->`, and text follows it. In CommonMark, this text is in the block of
  the comment. -/
  | withText
  deriving DecidableEq, Repr

/-- What a line is, or what it starts. -/
inductive LineKind where
  /-- Only whitespace. -/
  | blank
  /-- Text that starts no construct. -/
  | text
  /-- Text after 4 spaces or more, or after a tab. -/
  | indented
  /-- A code fence: `length` characters `mark`, which is a backtick or a tilde. `bare` says
  that only whitespace follows the fence, so that the line can close a code block. -/
  | fence (mark : Char) (length : Nat) (bare : Bool)
  /-- A line that starts with `$$`: display mathematics. `closed` says that the line also
  ends with `$$`. -/
  | math (closed : Bool)
  /-- A line that starts with `<!--`: an HTML comment. `ending` says how the line ends the
  comment. -/
  | comment (ending : CommentEnd)
  /-- A heading with 1 to 6 characters `#`. -/
  | heading (level : Nat)
  /-- A line of a block quotation: it starts with `>`. -/
  | quote
  /-- A line of 3 or more of one of the characters `=`, `-`, `*` and `_`: a thematic break,
  or the line under a setext heading. -/
  | rule
  /-- A list item. `number` is the number of an ordered item, and `empty` says that nothing
  follows the marker. -/
  | item (number : Option Nat) (empty : Bool)
  /-- A footnote definition: it starts with `[^label]:`. -/
  | footnote
  /-- A link reference definition: it starts with `[label]:`. -/
  | reference
  /-- A row of a table. -/
  | table
  /-- The start of an HTML block. -/
  | html
  deriving DecidableEq, Repr

/-- The number of spaces at the start of some characters, and the characters after them. A
tab counts as 4 spaces. -/
def indentOf : List Char → Nat × List Char
  | ' ' :: rest => let (count, body) := indentOf rest; (count + 1, body)
  | '\t' :: rest => let (count, body) := indentOf rest; (count + 4, body)
  | body => (0, body)

/-- How the line with the characters `text` ends an HTML comment that is open. The first
`-->` of the line ends the comment. -/
def commentEnd : List Char → CommentEnd
  | [] => .none
  | c :: rest =>
    if "-->".toList.isPrefixOf (c :: rest) then
      if ((c :: rest).drop 3).all isSpace then .bare else .withText
    else commentEnd rest

/-- Is the first character a space or a tab, or are there no characters? A marker ends
here. -/
private def endsMarker : List Char → Bool
  | [] => true
  | c :: _ => c == ' ' || c == '\t'

/-- The code fence at the start of `body`. A fence of backticks has no backtick after it,
because a line such as `` ```a``` `` is a code span. -/
private def fenceOf (body : List Char) : Option LineKind :=
  match body with
  | mark :: _ =>
    let length := (body.takeWhile (· == mark)).length
    let after := body.drop length
    if (mark == '`' || mark == '~') && length ≥ 3 && !(mark == '`' && after.contains '`') then
      some (.fence mark length (after.all isSpace))
    else none
  | [] => none

/-- The heading at the start of `body`. -/
private def headingOf (body : List Char) : Option LineKind :=
  let level := (body.takeWhile (· == '#')).length
  if 1 ≤ level && level ≤ 6 && endsMarker (body.drop level) then some (.heading level) else none

/-- Is `body` a line of 3 or more of one of the characters `=`, `-`, `*` and `_`, with
nothing else but whitespace? -/
private def isRule (body : List Char) : Bool :=
  match body.filter (!isSpace ·) with
  | mark :: more =>
    ['=', '-', '*', '_'].contains mark && more.length ≥ 2 && more.all (· == mark)
  | [] => false

/-- The list item at the start of `body`: a bullet `-`, `*` or `+`, or 1 to 9 digits with
`.` or `)`. A space, a tab or the end of the line follows the marker. -/
private def itemOf (body : List Char) : Option LineKind :=
  match body with
  | mark :: rest =>
    if ['-', '*', '+'].contains mark then
      if endsMarker rest then some (.item none (rest.all isSpace)) else none
    else
      let digits := body.takeWhile Char.isDigit
      match body.drop digits.length with
      | close :: after =>
        if 1 ≤ digits.length && digits.length ≤ 9 && (close == '.' || close == ')') &&
            endsMarker after then
          some (.item (some (numberOf digits)) (after.all isSpace))
        else none
      | [] => none
  | [] => none

/-- The label at the start of `body`, if `body` starts with a label in square brackets and a
colon: `[label]:`. A label has one character at least. -/
private def labelOf (body : List Char) : Option (List Char) :=
  match body with
  | '[' :: rest =>
    let label := rest.takeWhile (· != ']')
    if !label.isEmpty && (rest.drop label.length).take 2 == [']', ':'] then some label else none
  | _ => none

/-- The kind of a line that starts with the label `label` and a colon. A label that starts
with `^` is the label of a footnote: it has a name with no whitespace. -/
private def labelKind (label : List Char) : LineKind :=
  match label with
  | '^' :: name => if !name.isEmpty && !name.any isSpace then .footnote else .text
  | _ => .reference

/-- Is `body` a row of a table: a line that starts with `|`, or a line of `|`, `-`, `:` and
spaces with one `|` and one `-` at least? -/
private def isTable (body : List Char) : Bool :=
  body.head? == some '|' ||
  (body.contains '|' && body.contains '-' && body.all fun c => ['|', '-', ':', ' '].contains c)

/-- Does `body` start an HTML block: `<`, then a tag name and a space, `>`, `/` or the end
of the line; or `<!` or `<?`? An autolink such as `<https://example.org>` does not. -/
private def isHtml (body : List Char) : Bool :=
  match body with
  | '<' :: '!' :: _ | '<' :: '?' :: _ => true
  | '<' :: rest =>
    let inner := if rest.head? == some '/' then rest.drop 1 else rest
    let name := inner.takeWhile fun c => c.isAlphanum || c == '-'
    name.head?.any Char.isAlpha &&
    match inner.drop name.length with
    | [] => true
    | c :: _ => c == ' ' || c == '\t' || c == '>' || c == '/'
  | _ => false

/-- What a line is, or what it starts. -/
def Line.kind (line : Line) : LineKind :=
  let (indent, body) := indentOf line.text
  if line.isBlank then .blank
  else if indent ≥ 4 then (itemOf body).getD .indented
  else if let some fence := fenceOf body then fence
  else if ['$', '$'].isPrefixOf body then
    .math (body.length ≥ 4 && ['$', '$'].isSuffixOf (body.reverse.dropWhile isSpace).reverse)
  else if "<!--".toList.isPrefixOf body then .comment (commentEnd body)
  else if let some heading := headingOf body then heading
  else if body.head? == some '>' then .quote
  else if isRule body then .rule
  else if let some item := itemOf body then item
  else if let some label := labelOf body then labelKind label
  else if isTable body then .table
  else if isHtml body then .html
  else .text

end Baroco.Source
