import Baroco.Style.Pack

/-!
# Tests for `Baroco.Style.Markup` and for the rules `STY-F02`, `STY-F04` and `STY-F05`
-/

namespace BarocoTest.Style.Markup

open Baroco
open Baroco.Source
open Baroco.Style

/-- The document of a text. -/
def doc (text : String) : Doc := Doc.of (segment text.toList) { classes := [] }

/-- The first byte, and the byte after the last byte, of the emphasis at the start of the
first block of a text. -/
def opening (text : String) : Option (Nat × Nat × Bool) :=
  ((segment text.toList).head?.bind openingEmphasis).map fun mark =>
    (mark.start, mark.stop, mark.kind == .strong)

/-- The hits of a rule in a text: the paragraph, the span and the reason. -/
def hits (rule : Rule) (text : String) : List (String × Nat × Nat × String) :=
  (rule.hits (doc text)).map fun hit =>
    (hit.para.toString, hit.span.start, hit.span.stop, hit.why)

/-! ## The emphasis at the start of a block -/

#guard opening "**Lead.** Text." = some (0, 9, true)
#guard opening "*Lead.* Text." = some (0, 7, false)
#guard opening "__Lead.__ Text." = some (0, 9, true) && opening "_Lead._ Text." = some (0, 7, false)
-- The content of a block starts after its marker and after whitespace.
#guard opening "- **Speed:** fast" = some (2, 12, true)
#guard opening "12.   *Speed:* fast" = some (6, 14, false)
#guard opening "  **Lead.** Text." = some (2, 11, true)
-- Emphasis after the first character of the content is not at the start.
#guard opening "The *word* is here." = none && opening "- A **bold** word" = none
#guard opening "\"**Lead.**\" Text." = none
#guard opening "A line\n*emph* more" = none
-- Another span at the start is no emphasis.
#guard opening "`code` and **bold**" = none && opening "[**a**](u) b" = none
#guard opening "Plain text." = none && opening "- item" = none
-- Markup that is not complete is plain text.
#guard opening "**Lead. Text." = none && opening "* Lead.* Text." = none
-- Emphasis around strong emphasis: the first mark is the emphasis.
#guard opening "_**a**_ b" = some (0, 7, false) && opening "**_a_** b" = some (0, 7, true)

/-! ## STY-F02: a list item that starts with strong emphasis -/

/-- The reason of a hit of `STY-F02`. -/
def itemReason : String := "strong emphasis at the start of a list item"

#guard hits Pack.styF02 "- **Speed:** the tool is fast.\n- A plain item." = [("p01", 0, 2, itemReason)]
#guard hits Pack.styF02 "1. __Speed__ is good.\n2. **Cost** is low." =
  [("p01", 0, 1, itemReason), ("p02", 0, 1, itemReason)]
#guard hits Pack.styF02 "-   **Two words** and more" = [("p01", 0, 2, itemReason)]
-- An item of a list below another item.
#guard hits Pack.styF02 "- one\n    - **below** it" = [("p02", 0, 1, itemReason)]
-- Emphasis that is not strong, and strong emphasis after the start.
#guard hits Pack.styF02 "- *Speed:* the tool is fast." = []
#guard hits Pack.styF02 "- The tool is **fast**." = []
#guard hits Pack.styF02 "- _**Speed**_ is good." = []
-- A block that is no list item.
#guard hits Pack.styF02 "**Speed:** the tool is fast." = []
#guard hits Pack.styF02 "> - **Speed:** the tool is fast." = []
#guard hits Pack.styF02 "# **Speed**" = []
-- Strong emphasis with no word gives no hit.
#guard hits Pack.styF02 "- **`code`** and text" = []

/-! ## STY-F04: a paragraph that starts with emphasis -/

/-- The reason of a hit of `STY-F04` for emphasis, and for strong emphasis. -/
def paraReason (strong : Bool) : String :=
  (if strong then "strong emphasis" else "emphasis") ++ " at the start of a paragraph"

#guard hits Pack.styF04 "**Speed.** The tool is fast." = [("p01", 0, 2, paraReason true)]
#guard hits Pack.styF04 "*A note:* the tool is fast." = [("p01", 0, 3, paraReason false)]
#guard hits Pack.styF04 "Plain text.\n\n__Cost.__ The tool is cheap." = [("p02", 0, 2, paraReason true)]
-- A paragraph that is all emphasis.
#guard hits Pack.styF04 "*The tool is fast.*" = [("p01", 0, 5, paraReason false)]
#guard hits Pack.styF04 "_**Speed**_ is good." = [("p01", 0, 1, paraReason false)]
-- Emphasis after the start, also at the start of a later line.
#guard hits Pack.styF04 "The tool is *fast*." = []
#guard hits Pack.styF04 "The tool\n*is* fast." = []
-- A block that is no paragraph.
#guard hits Pack.styF04 "- **Speed:** the tool is fast." = []
#guard hits Pack.styF04 "# *Speed*" = [] && hits Pack.styF04 "> *Speed* is good." = []
#guard hits Pack.styF04 "[^1]: *Speed* is good." = []

/-! ## STY-F05: headings -/

#guard hits Pack.styF05 "# A title\n\nText.\n\n### A part\n\nMore." =
  [("p01", 0, 2, "level 1"), ("p03", 0, 2, "level 3")]
#guard hits Pack.styF05 "Text.\n\n- item\n\n> # a heading in a quotation" = []
-- A heading with no word gives no hit. The segmenter does not read a setext heading.
#guard hits Pack.styF05 "# `code`\n\nText." = [] && hits Pack.styF05 "Title\n===" = []
#guard (Pack.styF05.needs, Pack.styF05.severity, Pack.styF05.budget) = ([.markdown], .warn, none)
-- The rule is off by default.
#guard Pack.styF05.off && !Pack.styF02.off && !Pack.styF04.off
#guard (Pack.styF05.findings (doc "## A part")).map (·.message) = ["Heading (level 2)."]

/-! ## The two rules -/

#guard (Pack.styF02.needs, Pack.styF02.severity, Pack.styF02.budget) = ([.markdown], .ban, none)
#guard (Pack.styF04.needs, Pack.styF04.severity, Pack.styF04.budget) = ([.markdown], .ban, none)
-- The message of a finding.
#guard (Pack.styF02.findings (doc "- **Speed:** fast")).map (·.message) =
  ["Bold opening of a list item (strong emphasis at the start of a list item)."]
#guard (Pack.styF04.findings (doc "*Note:* fast")).map (·.message) =
  ["Emphasis as structure (emphasis at the start of a paragraph)."]

/-! ## The kernel evaluates the rules -/

example : (Pack.styF02.hits (doc "- **a** b")).map (·.span) = [⟨0, 1⟩] := by decide +kernel

example : (Pack.styF04.hits (doc "*a* b")).map (·.span) = [⟨0, 1⟩] := by decide +kernel

example : (Pack.styF05.hits (doc "# a b")).map (·.span) = [⟨0, 2⟩] := by decide +kernel

end BarocoTest.Style.Markup
