import Baroco.Source.Block

/-!
# Tests for `Baroco.Source.Block`
-/

namespace BarocoTest.Source.Block

open Baroco.Source

/-- The id, the byte range and the text of each block of a source. -/
def blocks (source : String) : List (String × Nat × Nat × String) :=
  (segment source.toList).map fun block =>
    (block.id.toString, block.start, block.stop, String.ofList block.text)

/-! ## Paragraph ids -/

#guard (ParaId.mk 1).toString = "p01"
#guard (ParaId.mk 12).toString = "p12"
#guard (ParaId.mk 100).toString = "p100"
#guard ParaId.parse "p01" = some ⟨1⟩
#guard ParaId.parse "p99" = some ⟨99⟩
#guard ParaId.parse "p100" = some ⟨100⟩
-- An id is `p` and a number of two digits or more, with no zero before a longer number.
#guard ["p1", "p001", "p0100", "01", "q01", "p", "p1x", "P01", "p-1", ""].all
  (ParaId.parse · |>.isNone)

example : ParaId.parse "p12" = some ⟨12⟩ := by decide +kernel

/-! ## Paragraphs: runs of lines that are not blank -/

#guard blocks "A b.\n\nC d.\n" = [("p01", 0, 4, "A b."), ("p02", 6, 10, "C d.")]
-- A paragraph can have more than one line.
#guard blocks "a\nb\n\nc" = [("p01", 0, 3, "a\nb"), ("p02", 5, 6, "c")]
-- A line of whitespace is a blank line.
#guard blocks "a\n \t \n\n\nb" = [("p01", 0, 1, "a"), ("p02", 8, 9, "b")]
-- Blank lines at the start and at the end give no block.
#guard blocks "\n\n  \na\n\n\n" = [("p01", 5, 6, "a")]
-- Offsets are byte offsets.
#guard blocks "é\n\nb" = [("p01", 0, 2, "é"), ("p02", 4, 5, "b")]
-- A carriage return before a line end is whitespace at the end of the line.
#guard blocks "a\r\n\r\nb\r\n" = [("p01", 0, 2, "a\r"), ("p02", 5, 7, "b\r")]

-- No text, no block.
#guard blocks "" = []
#guard blocks " \n\n\t\n" = []

-- Ids count from `p01` in text order.
#guard (segment (String.intercalate "\n\n" (List.replicate 12 "x")).toList).map (·.id.toString) =
  ["p01", "p02", "p03", "p04", "p05", "p06", "p07", "p08", "p09", "p10", "p11", "p12"]

-- The text of each block is the slice of the source at the byte range of the block.
#guard ["A b.\n\nC d.\n", "a\nb\n\nc", "é\n\nb", "a\r\n\r\nb\r\n", "\n\n  \na\n\n\n"].all fun source =>
  (segment source.toList).all fun block =>
    slice source.toList block.start block.stop = some block.text

/-! ## Blocks of each kind -/

/-- The blocks of a source, each as a line of text: for a block of text, its id, its kind and
its text; for another block, its kind and its text. A line end shows as `/`. -/
def parts (source : String) : List String :=
  let shown (text : List Char) : String := (String.ofList text).replace "\n" "/"
  (layout source.toList).map fun
    | .text block => s!"{block.id} {block.kind.name}: {shown block.text}"
    | .other block =>
      match block.kind with
      | .unsupported what => s!"unsupported ({what}): {shown block.text}"
      | kind => s!"{kind.name}: {shown block.text}"

/-- The marks of the first block of text of a source. -/
def marksOf (source : String) : List (Nat × Nat) :=
  ((segment source.toList).head?.map fun block =>
    block.marks.map fun mark => (mark.start, mark.stop)).getD []

/-- The forms of the words of the first block of text of a source. -/
def wordsOf (source : String) : List String :=
  ((segment source.toList).head?.map fun block => block.words.map (·.form)).getD []

/-! ### Headings -/

#guard parts "# Title\n\nText." = ["p01 heading: # Title", "p02 para: Text."]
-- A heading is one line, and it needs no blank line before it or after it.
#guard parts "Text\n## Title\nMore" = ["p01 para: Text", "p02 heading: ## Title", "p03 para: More"]
#guard (segment "### Three".toList).map (·.kind) = [.heading 3]
-- The characters `#` are markup, and so are the characters `#` at the end after a space.
#guard marksOf "# Title" = [(0, 1)] && marksOf "   ## T" = [(3, 5)]
#guard marksOf "## Title ##" = [(0, 2), (9, 11)] && marksOf "# C#" = [(0, 1)]
#guard marksOf "#" = [(0, 1)] && marksOf "## ##" = [(0, 2), (3, 5)]
#guard wordsOf "## Two words" = ["Two", "words"] && wordsOf "# C# ##" = ["C", "#"]

/-! ### List items -/

#guard parts "- one\n- two\n\n1. three\n2. four" =
  ["p01 item: - one", "p02 item: - two", "p03 item: 1. three", "p04 item: 2. four"]
-- A line that starts no block continues the item.
#guard parts "- one\n  more\nand more\n- two" = ["p01 item: - one/  more/and more", "p02 item: - two"]
-- A list item ends a paragraph, but not an item with another number than 1, and not an
-- empty item.
#guard parts "Text\n- item" = ["p01 para: Text", "p02 item: - item"]
#guard parts "Text\n1. item" = ["p01 para: Text", "p02 item: 1. item"]
#guard parts "In the year\n1984. It was cold.\n-\nmore" = ["p01 para: In the year/1984. It was cold./-/more"]
-- With no paragraph before it, each of them is a list item.
#guard parts "1984. It was cold." = ["p01 item: 1984. It was cold."]
-- An item with 4 spaces or more at its start is an item only below another item.
#guard parts "- one\n    - below\n\n      1. deeper" =
  ["p01 item: - one", "p02 item:     - below", "p03 item:       1. deeper"]
#guard parts "Text\n\n    - no item" = ["p01 para: Text", "unsupported (an indented block):     - no item"]
#guard marksOf "- one" = [(0, 1)] && marksOf "12. twelve" = [(0, 3)] && marksOf "  * x" = [(2, 3)]
#guard marksOf "3) x\nmore" = [(0, 2)]
#guard wordsOf "- one two" = ["one", "two"] && wordsOf "1. one" = ["one"]

/-! ### Block quotations -/

#guard parts "> a\n> b\n\nc" = ["p01 quote: > a/> b", "p02 para: c"]
-- A line that starts no block continues the quotation, and a quotation ends a paragraph.
#guard parts "> a\nb" = ["p01 quote: > a/b"]
#guard parts "a\n> b" = ["p01 para: a", "p02 quote: > b"]
-- A heading or an item in a quotation is a part of the quotation.
#guard parts "> # a\n> - b" = ["p01 quote: > # a/> - b"]
#guard marksOf "> a\n> b" = [(0, 1), (4, 5)] && marksOf "> a\nb" = [(0, 1)]
#guard marksOf ">> a" = [(0, 1), (1, 2)] && marksOf " > > a" = [(1, 2), (3, 4)]
#guard wordsOf "> a b\n> c" = ["a", "b", "c"]

/-! ### Footnote definitions -/

#guard parts "[^1]: A note.\n    More of it.\n\nText" = ["p01 footnote: [^1]: A note./    More of it.", "p02 para: Text"]
#guard parts "Text\n[^n]: A note." = ["p01 para: Text", "p02 footnote: [^n]: A note."]
#guard marksOf "[^1]: A note." = [(0, 5)] && marksOf "[^note]: x" = [(0, 8)]
#guard wordsOf "[^1]: A note." = ["A", "note", "."]

/-! ### Code blocks -/

#guard parts "```lean\ndef x := 1\n\n# no heading\n```\nAfter" =
  ["code: ```lean/def x := 1//# no heading/```", "p01 para: After"]
-- A code block with no closing fence goes on to the end of the source. The segmenter does
-- not read it as a code block, so that a finding names it.
#guard parts "Text\n~~~\ncode\n\nmore" =
  ["p01 para: Text", "unsupported (a code block that no fence closes): ~~~/code//more"]
-- The closing fence has the character of the opening fence, is not shorter, and has no text.
#guard parts "````\n```\n~~~~\n````\nx" = ["code: ````/```/~~~~/````", "p01 para: x"]
#guard parts "```\n```lean\n```\nx" = ["code: ```/```lean/```", "p01 para: x"]

/-! ### HTML comments -/

#guard parts "<!-- a note -->\nText" = ["comment: <!-- a note -->", "p01 para: Text"]
#guard parts "Text\n<!--\na note\n\n# no heading\n-->\nMore" =
  ["p01 para: Text", "comment: <!--/a note//# no heading/-->", "p02 para: More"]
-- Text after the end of a comment is in the block of the comment, as in CommonMark. Such a
-- block is more than a comment: the segmenter does not read it, so that a finding names it.
#guard parts "<!-- a note --> and text\nMore" =
  ["unsupported (an HTML comment with text after its end): <!-- a note --> and text",
   "p01 para: More"]
#guard parts "<!--\na note\n--> and text\nMore" =
  ["unsupported (an HTML comment with text after its end): <!--/a note/--> and text",
   "p01 para: More"]
-- A comment with no end goes on to the end of the source.
#guard parts "Text\n\n<!-- a note\n\nMore\n\n# Title" =
  ["p01 para: Text", "unsupported (an HTML comment that no \"-->\" closes): <!-- a note//More//# Title"]

/-! ### Constructs that the segmenter does not read -/

#guard parts "a\n\n---\n\nb" = ["p01 para: a", "unsupported (a thematic break or a setext heading): ---", "p02 para: b"]
#guard parts "Title\n===" = ["p01 para: Title", "unsupported (a thematic break or a setext heading): ==="]
#guard parts "| a | b |\n|---|---|\n1 | 2\n\nText" = ["unsupported (a table): | a | b |/|---|---|/1 | 2", "p01 para: Text"]
#guard parts "<div>\ntext\n</div>\n\nAfter" = ["unsupported (an HTML block): <div>/text/</div>", "p01 para: After"]
-- A tag at the start of a line of a paragraph is text.
#guard parts "Text\n<span>x</span>" = ["p01 para: Text/<span>x</span>"]
#guard parts "    code\n    more\n\nText" = ["unsupported (an indented block):     code/    more", "p01 para: Text"]
-- A line of text ends an indented block, and a line with 4 spaces continues a paragraph.
#guard parts "    code\nText" = ["unsupported (an indented block):     code", "p01 para: Text"]
#guard parts "Text\n    more" = ["p01 para: Text/    more"]
#guard parts "[a]: https://example.org\n\nText\n[b]: c" =
  ["unsupported (a link reference definition): [a]: https://example.org", "p01 para: Text/[b]: c"]
#guard parts "$$\nx = y\n\n$$\nText" = ["unsupported (display mathematics): $$/x = y//$$", "p01 para: Text"]
#guard parts "$$ x = y $$\nText" = ["unsupported (display mathematics): $$ x = y $$", "p01 para: Text"]

/-! ### Inline spans -/

/-- The kinds and the byte ranges of the marks of the first block of text of a source. -/
def typedMarks (source : String) : List (String × Nat × Nat) :=
  ((segment source.toList).head?.map fun block =>
    block.marks.map fun mark => (mark.kind.name, mark.start, mark.stop)).getD []

-- The delimiters of emphasis and of a link are no words, and the text between them is words.
-- A code span, a citation, a footnote reference, mathematics and a comment have no words.
#guard wordsOf "A *b* **c** `d` [e](u) [@k] f[^1] $x$ <!-- g --> h." =
  ["A", "b", "c", "e", "f", "h", "."]
#guard wordsOf "It is *not* so, see <https://example.org>." = ["It", "is", "not", "so", ",", "see", "."]
-- Markup that is not complete is text.
#guard wordsOf "a * b, c_d and `e" = ["a", "*", "b", ",", "c", "_", "d", "and", "`", "e"]
-- The marker of a block is no inline markup: the bullet `*` opens no emphasis.
#guard typedMarks "* a *b*" = [("marker", 0, 1), ("emph", 4, 7)]
#guard typedMarks "[^1]: A *note*." = [("marker", 0, 5), ("emph", 8, 14)]
-- Emphasis can go across the lines of a block quotation.
#guard typedMarks "> *a\n> b*" = [("marker", 0, 1), ("emph", 2, 9), ("marker", 5, 6)]
#guard wordsOf "> *a\n> b*" = ["a", "b"]
#guard typedMarks "## A `b` ##" = [("marker", 0, 2), ("code", 5, 8), ("marker", 9, 11)]

/-! ### Each line that is not blank is in one block -/

/-- Some sources with each kind of block. -/
def sources : List String :=
  ["# Title\n\nText.\n\n- one\n  more\n- two\n\n> a\n> b\n\n[^1]: Note.",
   "A *b* **c** `d` [e](u) [@k] f[^1] $x$ <!-- g --> h.\n\n> *a\n> b* [c *d*](e)",
   "```\ncode\n\n```\n<!-- c -->\n| a |\n\n    x\n---\n$$\nm\n$$",
   "é — ü\n## Ö\n> ñ\n\n\n1. ß", "Text\n- item\n> quote\n# h\n[^n]: f\nmore", ""]

/-- The bytes of a text from the byte `start` to the byte `stop`, or no text. -/
def cut (source : String) (start stop : Nat) : List Char := (slice source.toList start stop).getD []

-- The text of each block is the slice of the source at the byte range of the block. The
-- blocks are in order, and the bytes between them are whitespace.
#guard sources.all fun source =>
  let blocks := layout source.toList
  let texts := blocks.map fun
    | .text block => block.text
    | .other block => block.text
  (blocks.zip texts).all (fun (block, text) => slice source.toList block.start block.stop = some text) &&
  ((blocks.zip (blocks.drop 1)).all fun (first, second) =>
    first.stop ≤ second.start && (cut source first.stop second.start).all isSpace) &&
  (cut source 0 ((blocks.head?.map (·.start)).getD 0)).all isSpace

-- The form of each token is the slice of its block at the byte range of the token, and no
-- token has a byte of the markup.
#guard sources.all fun source =>
  (segment source.toList).all fun block =>
    block.tokens.all fun token =>
      slice block.text token.start token.stop = some token.form.toList &&
      (hiddenBytes block.marks).all fun (start, stop) => token.stop ≤ start || stop ≤ token.start

-- Only the blocks of text have ids, and the ids count from `p01`.
#guard (segment "```\nx\n```\na\n\n<!-- c -->\n# b\n---\nc".toList).map (·.id.toString) =
  ["p01", "p02", "p03"]
#guard (otherBlocks (layout "```\nx\n```\na\n\n<!-- c -->\n# b\n---\nc".toList)).map (·.kind.name) =
  ["code", "comment", "unsupported"]

/-! ## The kernel evaluates the segmenter -/

example : (segment ['a', '\n', '\n', 'b']).map (fun block => (block.start, block.stop)) =
    [(0, 1), (3, 4)] := by decide +kernel

example : (segment ['#', ' ', 'a', '\n', '>', ' ', 'b', '\n', '-', ' ', 'c']).map
    (fun block => (block.kind, block.marks, block.words.map (·.form))) =
    [(.heading 1, [{ start := 0, stop := 1 }], ["a"]), (.quote, [{ start := 0, stop := 1 }], ["b"]),
     (.item, [{ start := 0, stop := 1 }], ["c"])] := by
  decide +kernel

/-! ## The text of a block for a reader of the document -/

/-- The text of the only block of a source, as a reader of the document sees it. -/
def shown (source : String) : String :=
  String.join ((segment source.toList).map fun block => String.ofList block.shown)

-- The markup stays. A comment is no text for a reader of the document.
#guard shown "A *plain* claim with a [link](https://example.org)." =
  "A *plain* claim with a [link](https://example.org)."
#guard shown "A claim <!-- the author means the first cause --> stands." = "A claim  stands."
#guard shown "Naïve café <!-- née --> déjà vu <!-- two --> here." = "Naïve café  déjà vu  here."
#guard shown "# A heading" = "# A heading"

example : shown "A <!-- b --> c." = "A  c." := by decide +kernel

end BarocoTest.Source.Block
