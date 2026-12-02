import Baroco.Source.Line

/-!
# Tests for `Baroco.Source.Line`

Each kind of line has cases that give the kind and cases that do not.
-/

namespace BarocoTest.Source.Line

open Baroco.Source

/-! ## Lines -/

#guard (lines "ab\ncd".toList).map (fun line => (line.start, String.ofList line.text)) =
  [(0, "ab"), (3, "cd")]
-- A line end at the end of the source starts no new line.
#guard (lines "ab\n".toList).map (fun line => (line.start, String.ofList line.text)) = [(0, "ab")]
#guard (lines "é\n\nb".toList).map (fun line => (line.start, String.ofList line.text)) =
  [(0, "é"), (3, ""), (4, "b")]
#guard lines [] = []
#guard (lines "ab\ncd".toList).map (·.stop) = [2, 5]

/-- The kind of a line with the text `text`. -/
def kind (text : String) : LineKind := ({ start := 0, text := text.toList } : Line).kind

/-- Do all the texts give the kind `expected`? -/
def allOf (expected : LineKind) (texts : List String) : Bool := texts.all (kind · == expected)

#guard indentOf "  a b".toList = (2, "a b".toList)
#guard indentOf "\t a".toList = (5, ['a']) && indentOf [] = (0, [])

/-! ## Blank lines, text, and text after 4 spaces -/

#guard allOf .blank ["", "   ", "\t", " \t \r"]
#guard allOf .text ["Plain text.", "  Two spaces first.", "   Three spaces first."]
#guard allOf .indented ["    Four spaces first.", "\tA tab first.", "     # no heading",
                        "    > no quotation", "    ```"]

/-! ## Code fences and display mathematics -/

#guard kind "```" = .fence '`' 3 true
#guard kind "```lean" = .fence '`' 3 false
#guard kind "~~~~  " = .fence '~' 4 true
#guard kind "   `````text" = .fence '`' 5 false
#guard kind "~~~ a ~ b" = .fence '~' 3 false
-- Two characters are no fence, and a line with a backtick after backticks is a code span.
#guard allOf .text ["``", "~~", "```a``` and more", "` ``"]

#guard kind "$$" = .math false && kind "$$ x = y" = .math false
#guard kind "$$ x = y $$" = .math true && kind "$$x$$  " = .math true
#guard allOf .text ["$5 and $6", "a $$ b"]

/-! ## HTML comments -/

#guard kind "<!-- a note -->" = .comment .bare
#guard kind "  <!-- baroco: allow STY-F01 because of the title -->  " = .comment .bare
#guard kind "<!-- the start" = .comment .none
-- Text after the end of the comment.
#guard kind "<!-- a note --> and text" = .comment .withText
#guard kind "<!-- a --> <!-- b -->" = .comment .withText
-- The end of a comment that an earlier line opened.
#guard commentEnd "the end -->".toList = .bare && commentEnd "-->\t ".toList = .bare
#guard commentEnd "no end -- >".toList = .none && commentEnd "".toList = .none
#guard commentEnd "the end --> text".toList = .withText
-- The first `-->` is the end.
#guard commentEnd "a --> b -->".toList = .withText
#guard allOf .text ["a <!-- note --> in a line", "<-- no comment"]

/-! ## Headings -/

#guard kind "# One" = .heading 1 && kind "###### Six" = .heading 6
#guard kind "  ## Two spaces first" = .heading 2 && kind "#\tTab" = .heading 1
-- A heading can have no text.
#guard kind "#" = .heading 1 && kind "## " = .heading 2
#guard allOf .text ["#hashtag", "####### seven", "a # in a line", "\\# escaped"]

/-! ## Block quotations -/

#guard allOf .quote ["> text", ">text", "   > text", ">", "> # a heading in a quotation",
                     "> - an item in a quotation"]
#guard allOf .text ["a > b", "\\> escaped"]

/-! ## Lines of `=`, `-`, `*` or `_` -/

#guard allOf .rule ["---", "***", "___", "===", "- - -", "* * *", "----------", "  ***  ",
                    "_ _ _ _"]
#guard allOf .text ["--", "==", "-- a", "--- a", "-*-", "=== a"]

/-! ## List items -/

#guard kind "- one" = .item none false && kind "* one" = .item none false
#guard kind "+ one" = .item none false && kind "-\tone" = .item none false
#guard kind "-" = .item none true && kind "*   " = .item none true
#guard kind "1. one" = .item (some 1) false && kind "12) twelve" = .item (some 12) false
#guard kind "7." = .item (some 7) true && kind "007. bond" = .item (some 7) false
-- A list item can be below another item, after 4 spaces or more.
#guard kind "    - nested" = .item none false && kind "      2. nested" = .item (some 2) false
#guard allOf .text ["-one", "*emphasis* first", "+1 for this", "1984 was a year.", "1.5 is a number",
                    "1234567890. ten digits", "a. no number", "1 . a space"]

/-! ## Footnote definitions and link reference definitions -/

#guard allOf .footnote ["[^1]: Text.", "[^note]: Text.", "  [^a-b]:"]
#guard allOf .reference ["[label]: https://example.org", "[1]: <x>", "[a b]: c"]
#guard allOf .text ["[^]: no name", "[^a b]: a space", "[label] no colon", "[]: no label",
                    "[^1] a reference in a line", "a [label]: b"]

/-! ## Tables and HTML blocks -/

#guard allOf .table ["| a | b |", "|---|---|", "---|---", ":-- | --:", "|"]
#guard allOf .text ["a | b", "a - b", "-: no pipe"]

#guard allOf .html ["<div>", "</div>", "<br/>", "<span class=\"x\">text", "<table", "<!DOCTYPE html>",
                    "<?xml version=\"1.0\"?>", "<h2>Title</h2>"]
#guard allOf .text ["<https://example.org> is a link", "<me@example.org>", "< 5 is small",
                    "<3", "<-x>"]

/-! ## The kernel evaluates the kind of a line -/

example : ({ start := 0, text := ['#', '#', ' ', 'a'] } : Line).kind = .heading 2 := by
  decide +kernel

example : ({ start := 0, text := ['1', '.', ' ', 'a'] } : Line).kind = .item (some 1) false := by
  decide +kernel

end BarocoTest.Source.Line
