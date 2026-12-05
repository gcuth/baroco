import Baroco.Source.Cover

/-!
# Tests for `Baroco.Source.Cover`

The check accepts what the segmenter gives for the sources of the tests, and
it finds each fault that a test puts into a result.
-/

namespace BarocoTest.Source.Cover

open Baroco.Source
open Baroco.Source.Cover

/-! ## The check accepts the result of the segmenter -/

/-- Sources with each kind of block and each kind of inline span. -/
def sources : List String :=
  ["Every event has a cause. So there is something.",
   "It doesn't follow.\n\nNaïve café — 3.14!\n",
   "# Title ##\n\nText.\n\n- one\n  more\n12. two\n\n> a\n> b\n\n[^1]: Note.",
   "```\ncode\n\n```\n<!-- c -->\n| a |\n\n    x\n---\n$$\nm\n$$",
   "A *b* **c** `d` [e](u) [@k] f[^1] $x$ <!-- g --> h, <https://example.org> and @key.",
   "> *a\n> b* [c *d*](e)\n\n* a *b*\n\n## A `b` ##\n\n[^é]: __ü__ ``x ` y``",
   "é — ü\n## Ö\n> ñ\n\n\n1. ß", " \n\n\t\n", ""]

#guard sources.all fun source => check source.toList (layout source.toList) = []

/-! ## Stretches that tile a text -/

#guard tiles 0 "ab  cd".toList [{ start := 0, stop := 2 }, { start := 4, stop := 6 }]
#guard tiles 0 "ab cd".toList [{ start := 0, stop := 2, form := some ['a', 'b'] }, { start := 3, stop := 5 }]
#guard tiles 0 "  ".toList [] && tiles 0 [] []
-- A character outside the stretches that is no whitespace; a stretch with other characters;
-- two stretches with one byte; a stretch with no byte; a stretch after the end of the text;
-- a stretch that ends inside a character.
#guard !tiles 0 "ab cd".toList [{ start := 0, stop := 2 }]
#guard !tiles 0 "ab".toList [{ start := 0, stop := 2, form := some ['a', 'c'] }]
#guard !tiles 0 "abc".toList [{ start := 0, stop := 2 }, { start := 1, stop := 3 }]
#guard !tiles 0 "ab".toList [{ start := 0, stop := 2 }, { start := 2, stop := 2 }]
#guard !tiles 0 "ab".toList [{ start := 0, stop := 3 }]
#guard !tiles 0 "é".toList [{ start := 0, stop := 1 }]

#guard upTo 2 0 "abc".toList = some (['a', 'b'], ['c']) && upTo 0 0 "a".toList = some ([], ['a'])
#guard upTo 1 0 "é".toList = none && upTo 4 0 "abc".toList = none

/-! ## Faults in the blocks -/

/-- The faults of a source with the blocks of the segmenter after a change. -/
def faults (source : String) (change : List Part → List Part) : List String :=
  check source.toList (change (layout source.toList))

/-- The fault of blocks that do not fit the source. -/
def misfit : String :=
  "The blocks do not fit the source: a byte outside the blocks is no whitespace, or a block " ++
  "is not the text at its byte range."

-- A block is absent, so its bytes are outside the blocks.
#guard faults "A b.\n\nC d." (·.take 1) = [misfit]
-- The blocks are not in order.
#guard faults "A b.\n\nC d." List.reverse = [misfit]
-- A block has another byte range than its text.
#guard faults "A b.\n\nC d." (·.map fun
    | .text block => .text { block with start := block.start + 1 }
    | other => other) = [misfit]
-- A block has another text than the source.
#guard (faults "A b." (·.map fun
    | .text block => .text { block with text := "A c.".toList }
    | other => other)).head? = some misfit
-- Two blocks have one id.
#guard faults "A b.\n\nC d." (·.map fun
    | .text block => .text { block with id := ⟨1⟩ }
    | other => other) = ["Two blocks have one id."]

/-! ## Faults in one block of text -/

/-- The faults of the first block of text of a source, after a change to the block, to its
tokens or to its words. -/
def blockFaultsOf (source : String) (block : Block → Block := id)
    (tokens : List Token → List Token := id) (words : List Word → List Word := id) : List String :=
  match (segment source.toList).head? with
  | some first => blockFaults (block first) (tokens first.tokens) (words first.words)
  | none => ["the source has no block of text"]

/-- A token with a space in it, for the text `A b`. -/
def wide : Token := { index := 0, chars := "A b".toList, start := 0, stop := 3 }

/-- The word of the token `wide`. -/
def wideWord : Word := { index := 0, token := 0, chars := "A b".toList, start := 0, stop := 3 }

/-- A word of a token that a block does not have. -/
def stray : Word := { index := 9, token := 9, chars := ['x'], start := 0, stop := 1 }

/-- The fault of bytes that are not in one token, one stretch of markup or whitespace. -/
def unread : String :=
  "a byte is in no token, in no markup and is no whitespace, or it is in two of them"

#guard blockFaultsOf "A *b* c." = []

-- A token is absent; a token is there twice; a token has another form; a token has a byte of
-- the markup; a token has whitespace.
#guard blockFaultsOf "A b c." (tokens := (·.drop 1)) (words := (·.drop 1)) = [unread]
#guard (blockFaultsOf "A b c." (tokens := fun tokens => tokens.take 1 ++ tokens)).head? = some unread
#guard (blockFaultsOf "A b c." (tokens := (·.map fun token => { token with chars := ['x'] }))).head? =
  some unread
#guard (blockFaultsOf "A *b* c." (tokens := (·.map fun token =>
    if token.form == "b" then { token with start := 2, chars := ['*', 'b'] } else token))).head? =
  some unread
#guard blockFaultsOf "A b" (tokens := fun _ => [wide]) (words := fun _ => [wideWord]) =
  ["a token has whitespace"]

-- A word is absent; a word has another form; the words of a token do not reach its end.
#guard blockFaultsOf "It doesn't." (words := (·.filter (·.form != "n't"))) =
  ["the words of the token 1 do not make up the token"]
#guard blockFaultsOf "It doesn't." (words := (·.map fun word =>
    if word.form == "does" then { word with chars := ['d', 'o'] } else word)) =
  ["the words of the token 1 do not make up the token"]
#guard blockFaultsOf "A b." (words := (· ++ [stray])) = ["the word 9 is in no token"]

-- A span has not the shape of its type.
#guard (blockFaultsOf "a b c" (block := fun block =>
    { block with marks := [{ start := 0, stop := 3, kind := .emph }] })).head? =
  some "the span at the bytes 0 to 3 is no emph"
#guard (blockFaultsOf "A b." (block := fun block =>
    { block with marks := [{ start := 0, stop := 1 }] })).head? =
  some "the span at the bytes 0 to 1 is no marker"
#guard (blockFaultsOf "# A" (block := fun block =>
    { block with marks := [{ start := 0, stop := 3 }] })).head? =
  some "the span at the bytes 0 to 3 is no marker"
#guard (blockFaultsOf "[a](b) c" (block := fun block =>
    { block with marks := [{ start := 0, stop := 6, kind := .link 1 }] })).head? =
  some "the span at the bytes 0 to 6 is no link"
-- Two spans cross.
#guard (blockFaultsOf "*a _b* c_" (block := fun block =>
    { block with marks := [{ start := 0, stop := 6, kind := .emph },
                           { start := 3, stop := 9, kind := .emph }] })).contains
  "the spans at the bytes 0 to 6 and 3 to 9 cross"

/-! ## The shape of each kind of span -/

#guard markerShape (.heading 2) "##".toList && !markerShape (.heading 2) "#x".toList
#guard markerShape .quote ['>'] && !markerShape .quote "> ".toList
#guard ["-", "*", "+", "1.", "12)"].all (markerShape .item ·.toList)
#guard ["", "x", ".", "1", "a."].all (!markerShape .item ·.toList)
#guard markerShape .footnote "[^1]:".toList && !markerShape .footnote "[^]:".toList
#guard !markerShape .para ['#']

#guard inlineShape .emph 0 "*a*".toList && inlineShape .emph 0 "_a_".toList
#guard !inlineShape .emph 0 "**".toList && !inlineShape .emph 0 "*a_".toList
#guard inlineShape .strong 0 "**a**".toList && !inlineShape .strong 0 "*a*".toList
#guard inlineShape (.link 2) 0 "[a](b)".toList && inlineShape (.link 6) 4 "[a](b)".toList
#guard !inlineShape (.link 1) 0 "[a](b)".toList && !inlineShape (.link 2) 0 "[a][b]".toList
#guard inlineShape (.link 1) 0 "<x:y>".toList && !inlineShape (.link 2) 0 "<x:y>".toList
#guard inlineShape .code 0 "`a`".toList && !inlineShape .code 0 "``".toList
#guard inlineShape .cite 0 "[@k]".toList && inlineShape .cite 0 "@k".toList
#guard !inlineShape .cite 0 "[k]".toList && !inlineShape .cite 0 "@".toList
#guard inlineShape .note 0 "[^1]".toList && !inlineShape .note 0 "[^]".toList
#guard inlineShape .math 0 "$x$".toList && !inlineShape .math 0 "$$".toList
#guard inlineShape .comment 0 "<!---->".toList && !inlineShape .comment 0 "<!-->".toList
#guard !inlineShape .marker 0 ['#']

#guard apart { start := 0, stop := 3 } { start := 3, stop := 5 }
#guard apart { start := 0, stop := 9 } { start := 3, stop := 5 }
#guard !apart { start := 0, stop := 4 } { start := 3, stop := 5 }

/-! ## The kernel evaluates the check -/

example : check "# a\n\n*b* `c` d.".toList (layout "# a\n\n*b* `c` d.".toList) = [] := by
  decide +kernel

end BarocoTest.Source.Cover
