import Baroco.Source.Inline

/-!
# Tests for `Baroco.Source.Inline`

Each kind of inline span has cases with the span and cases with plain text.
-/

namespace BarocoTest.Source.Inline

open Baroco.Source

/-- The inline marks of a text: the kind, the first byte and the byte after the last. -/
def marks (text : String) : List (String × Nat × Nat) :=
  (inlineMarks text.toList).map fun mark => (mark.kind.name, mark.start, mark.stop)

/-! ## Emphasis and strong emphasis -/

#guard marks "an *emphasis* here" = [("emph", 3, 13)]
#guard marks "a _b_ c" = [("emph", 2, 5)]
#guard marks "**strong**" = [("strong", 0, 10)] && marks "__strong__" = [("strong", 0, 10)]
#guard marks "**a *b* c**" = [("strong", 0, 11), ("emph", 4, 7)]
-- Emphasis can go across a line end, and `*` can be inside a word.
#guard marks "*a\nb*" = [("emph", 0, 5)] && marks "2*3*4" = [("emph", 1, 4)]
-- A byte offset counts bytes.
#guard marks "é *a*" = [("emph", 3, 6)]

-- Plain text: a delimiter with a space on the wrong side, `_` inside a word, a delimiter with
-- no partner, and a run of three delimiters.
#guard marks "a * b * c" = [] && marks "snake_case_name" = [] && marks "_a_b" = []
#guard marks "*a" = [] && marks "a*" = [] && marks "*a**" = [] && marks "**a*" = []
#guard marks "***three***" = []
-- Two spans do not cross: the delimiter `_` that is open when `*` closes is plain text.
#guard marks "*a _b* c_" = [("emph", 0, 6)]

/-! ## Code spans -/

#guard marks "a `code` b" = [("code", 2, 8)]
#guard marks "``a ` b``" = [("code", 0, 9)]
#guard marks "`a` and `b`" = [("code", 0, 3), ("code", 8, 11)]
-- The text of a code span is not scanned, and a code span can be inside emphasis.
#guard marks "`*a*`" = [("code", 0, 5)]
#guard marks "*a `b` c*" = [("emph", 0, 9), ("code", 3, 6)]
#guard marks "`no end" = [] && marks "``a`" = []

/-! ## Mathematics -/

#guard marks "the term $x + y$ here" = [("math", 9, 16)]
#guard marks "$x$" = [("math", 0, 3)] && marks "$$x + y$$" = [("math", 0, 9)]
-- Plain text: amounts of money, a space after the first `$`, a digit after the second.
#guard marks "costs $5 and $6" = [] && marks "a $ b $ c" = [] && marks "$x$5" = []
#guard marks "$$no end" = []

/-! ## HTML comments -/

#guard marks "a <!-- c --> b" = [("comment", 2, 12)]
#guard marks "<!-- no end" = [] && marks "a <- b" = []

/-! ## Links -/

#guard marks "see [the text](https://example.org) now" = [("link", 4, 35)]
#guard (inlineMarks "see [the text](https://example.org) now".toList).map (·.kind) = [.link 13]
-- The text of a link is scanned by itself, and emphasis does not go across its end.
#guard marks "[*a*](u)" = [("link", 0, 8), ("emph", 1, 4)]
#guard marks "*a [b*](u)" = [("link", 3, 10)]
-- An autolink has no text.
#guard marks "<https://example.org>" = [("link", 0, 21)]
#guard (inlineMarks "<https://example.org>".toList).map (·.kind) = [.link 1]
#guard marks "[text] only" = [] && marks "[text](no end" = [] && marks "a < b > c" = []
#guard marks "<a b>" = [] && marks "<x:>" = []

/-! ## Citations -/

#guard marks "as shown [@smith2020, p. 12]." = [("cite", 9, 28)]
#guard marks "[see @a; @b]" = [("cite", 0, 12)]
-- A key with no brackets: the punctuation mark after it is not a part of it.
#guard marks "@smith2020 says" = [("cite", 0, 10)] && marks "see @smith2020." = [("cite", 4, 14)]
#guard marks "see @smith:2020-a, and" = [("cite", 4, 17)]
-- Plain text: an address, and `@` with no key.
#guard marks "me@example.org" = [] && marks "@ alone" = [] && marks "[a @ b]" = []
-- Brackets with a key and a destination are a link.
#guard marks "[@key](url)" = [("link", 0, 11), ("cite", 1, 5)]

/-! ## Footnote references -/

#guard marks "a claim[^1] here" = [("note", 7, 11)] && marks "[^note]" = [("note", 0, 7)]
#guard marks "[^]" = [] && marks "[^a b]" = []

/-! ## A backslash before a punctuation mark -/

#guard marks "\\*no emphasis\\*" = [] && marks "\\[no link\\](u)" = []
#guard marks "a \\` b `c`" = [("code", 7, 10)]
-- A backslash before a letter is plain text, and the letter is read.
#guard marks "\\a *b*" = [("emph", 3, 6)]

/-! ## The bytes of a mark that are not text -/

#guard ({ start := 3, stop := 13, kind := .emph } : Mark).hidden = [(3, 4), (12, 13)]
#guard ({ start := 0, stop := 10, kind := .strong } : Mark).hidden = [(0, 2), (8, 10)]
#guard ({ start := 4, stop := 35, kind := .link 13 } : Mark).hidden = [(4, 5), (13, 35)]
#guard ({ start := 2, stop := 8, kind := .code } : Mark).hidden = [(2, 8)]
#guard ({ start := 0, stop := 1 } : Mark).hidden = [(0, 1)]
-- The stretches of some marks are in order.
#guard hiddenBytes (inlineMarks "**a *b* c** `d`".toList) =
  [(0, 2), (4, 5), (6, 7), (9, 11), (12, 15)]

#guard indexOfRun "-->".toList "ab-->c".toList = some 2 && indexOfRun ['x'] "abc".toList = none

/-! ## The kernel evaluates the scanner -/

example : (inlineMarks ['*', 'a', '*', ' ', '`', 'b', '`']).map (fun mark => (mark.start, mark.stop)) =
    [(0, 3), (4, 7)] := by decide +kernel

end BarocoTest.Source.Inline
