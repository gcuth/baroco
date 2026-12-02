import Baroco.Report.Waiver

/-!
# Tests for `Baroco.Report.Waiver`
-/

namespace BarocoTest.Report.Waiver

open Baroco.Source
open Baroco.Report

/-! ## What a comment says to the checker -/

#guard directive "<!-- baroco: allow STY-F01 because the dashes are in a quoted title -->".toList =
  .waiver "STY-F01" "the dashes are in a quoted title"
-- A waiver can be on more than one line, and it can have spaces before it.
#guard directive "  <!--\nbaroco: allow STY-W02\n  because  it is a term\n-->".toList =
  .waiver "STY-W02" "it is a term"
-- The comment marks need no space after them or before them.
#guard directive "<!--baroco: allow STY-W02 because x-->".toList = .waiver "STY-W02" "x"

-- A comment for the checker with another form.
#guard ["<!-- baroco: allow STY-F01 -->", "<!-- baroco: allow STY-F01 because -->",
        "<!-- baroco: skip STY-F01 because x -->", "<!-- baroco: -->",
        "<!-- baroco: allow because x y -->"].all fun text => directive text.toList = .malformed
-- A comment that is not for the checker.
#guard ["<!-- a note -->", "<!-- Baroco: allow STY-F01 because x -->", "<!---->", "<!-- no end",
        "<!-- see baroco: allow STY-F01 because x -->"].all fun text => directive text.toList = .none

/-! ## The comments of a source -/

/-- The comments of a source: the text, the first byte, the byte after the last byte, and
the place. -/
def commentsOf (source : String) : List (String × Nat × Nat × CommentPlace) :=
  (comments (layout source.toList)).map fun comment =>
    (String.ofList comment.text, comment.start, comment.stop, comment.place)

-- A comment on lines of its own is before the next block of text. A comment inside a block
-- of text has its offsets in the source.
#guard commentsOf "<!-- a -->\nOne.\n\nTwo <!-- b --> more.\n\n<!-- c -->\n```\ncode\n```" =
  [("<!-- a -->", 0, 10, .before ⟨1⟩), ("<!-- b -->", 21, 31, .inBlock),
   ("<!-- c -->", 39, 49, .atEnd)]
-- A code block and another comment between a comment and a block of text change nothing.
#guard (commentsOf "<!-- a -->\n```\ncode\n```\n<!-- b -->\n# Title").map (·.2.2.2) =
  [.before ⟨1⟩, .before ⟨1⟩]
#guard commentsOf "One.\n\nTwo." = []

/-! ## What a comment is to the checker -/

/-- The ids of the rules in these tests. -/
def known : List String := ["STY-F01", "STY-W02"]

/-- A comment with the text `text` at the place `place`. -/
def comment (text : String) (place : CommentPlace) : Comment :=
  { text := text.toList, start := 0, stop := text.utf8ByteSize, place }

#guard verdict known (comment "<!-- baroco: allow STY-F01 because a b -->" (.before ⟨3⟩)) =
  .waives { rule := "STY-F01", reason := "a b", target := ⟨3⟩ }
#guard verdict known (comment "<!-- a note -->" (.before ⟨3⟩)) = .ignored
#guard verdict known (comment "<!-- a note -->" .inBlock) = .ignored
/-- The name of the fault of a comment with the text `text` at the place `place`. -/
def faultOf (text : String) (place : CommentPlace) : Option String :=
  match verdict known (comment text place) with
  | .fault name _ => some name
  | _ => none

#guard faultOf "<!-- baroco: allow STY-F01 -->" (.before ⟨1⟩) = some "form"
#guard faultOf "<!-- baroco: allow STY-X99 because a -->" (.before ⟨1⟩) = some "rule"
#guard faultOf "<!-- baroco: allow STY-F01 because a -->" .atEnd = some "no block"
#guard faultOf "<!-- baroco: allow STY-F01 because a -->" .inBlock = some "inline"
-- The form comes first, then the place inside a block, then the rule, then the block.
#guard faultOf "<!-- baroco: allow -->" .inBlock = some "form"
#guard faultOf "<!-- baroco: allow STY-X99 because a -->" .inBlock = some "inline"
#guard faultOf "<!-- baroco: allow STY-X99 because a -->" .atEnd = some "rule"

/-! ## The waivers of a source -/

/-- The waivers of a source: the rule, the reason and the block. -/
def waiversOf (source : String) : List (String × String × String) :=
  (sourceWaivers known (layout source.toList)).1.map fun waiver =>
    (waiver.rule, waiver.reason, waiver.target.toString)

/-- The messages of the findings about the comments of a source. -/
def faultsOf (source : String) : List String :=
  (sourceWaivers known (layout source.toList)).2.map (·.message)

-- A waiver is for the next block of text.
#guard waiversOf "One.\n\n<!-- baroco: allow STY-F01 because of the title -->\nTwo.\n\nThree." =
  [("STY-F01", "of the title", "p02")]
-- Two waivers before one block are both for the block. A comment that is not for the checker
-- and a code block between a waiver and its block change nothing.
#guard waiversOf ("<!-- baroco: allow STY-F01 because a -->\n<!-- a note -->\n" ++
    "<!-- baroco: allow STY-W02 because b -->\n```\ncode\n```\n# Title\n\nText.") =
  [("STY-F01", "a", "p01"), ("STY-W02", "b", "p01")]
#guard waiversOf "One.\n\nTwo." = [] && faultsOf "One.\n\n<!-- a note -->\n\nTwo." = []
#guard faultsOf "<!-- baroco: allow STY-F01 because a -->\nText." = []

-- A comment for the checker that is no waiver in effect gives a finding.
#guard faultsOf "<!-- baroco: allow STY-F01 -->\nText." =
  ["The comment \"<!-- baroco: allow STY-F01 -->\" at the bytes 0 to 30 starts with " ++
   "\"baroco:\" and is no waiver. A waiver has the form " ++
   "\"<!-- baroco: allow <rule-id> because <reason> -->\"."]
#guard faultsOf "<!-- baroco: allow STY-X99 because a -->\nText." =
  ["The comment \"<!-- baroco: allow STY-X99 because a -->\" at the bytes 0 to 40 names the " ++
   "rule \"STY-X99\". No rule has this id."]
#guard faultsOf "Text.\n\n<!-- baroco: allow STY-F01 because a -->\n\n```\ncode\n```" =
  ["The comment \"<!-- baroco: allow STY-F01 because a -->\" at the bytes 7 to 47 is a waiver " ++
   "before no block of text. It waives nothing."]
#guard faultsOf "Text <!-- baroco: allow STY-F01 because a --> more.\n\nNext." =
  ["The comment \"<!-- baroco: allow STY-F01 because a -->\" at the bytes 5 to 45 is a waiver " ++
   "inside a block of text. It waives nothing. Put a waiver on lines of its own before its " ++
   "block."]
-- Such a comment is no waiver.
#guard waiversOf "<!-- baroco: allow STY-X99 because a -->\nText." = []
#guard waiversOf "Text.\n\n<!-- baroco: allow STY-F01 because a -->" = []
#guard waiversOf "Text <!-- baroco: allow STY-F01 because a --> more.\n\nNext." = []
-- A comment inside a block of text that is not for the checker gives no finding.
#guard faultsOf "Text <!-- a note --> more." = []

/-- The check, the severity, the place and the evidence of the findings about the comments
of a source. -/
def findingsOf (source : String) :
    List (String × Severity × Option Place × List (String × Datum)) :=
  (sourceWaivers known (layout source.toList)).2.map fun finding =>
    (finding.check, finding.severity, finding.place, finding.evidence)

-- The finding is a warning about the document. Two comments with one text have two keys.
#guard findingsOf "<!-- baroco: x -->\nA.\n\n<!-- baroco: x -->\nB." =
  [("SRC-WAIVER", .warn, none,
    [("comment", .text "<!-- baroco: x -->"), ("fault", .text "form"), ("occurrence", .count 1)]),
   ("SRC-WAIVER", .warn, none,
    [("comment", .text "<!-- baroco: x -->"), ("fault", .text "form"), ("occurrence", .count 2)])]
-- The findings are in source order. One text with two faults has the number 1 for each.
#guard (findingsOf ("A.\n\n<!-- baroco: allow STY-X99 because a -->\n" ++
    "<!-- baroco: allow STY-F01 because a -->\n<!-- baroco: allow STY-X99 because a -->\n" ++
    "<!-- baroco: allow STY-F01 because a -->")).map (·.2.2.2.drop 1) =
  [[("fault", .text "rule"), ("occurrence", .count 1)],
   [("fault", .text "no block"), ("occurrence", .count 1)],
   [("fault", .text "rule"), ("occurrence", .count 2)],
   [("fault", .text "no block"), ("occurrence", .count 2)]]

/-! ## The kernel evaluates the reading of a comment and the waivers of a source -/

example : directive "<!-- baroco: allow STY-F01 because a b -->".toList = .waiver "STY-F01" "a b" := by
  decide +kernel

example : (sourceWaivers ["STY-F01"]
    (layout "<!-- baroco: allow STY-F01 because a -->\nText.".toList)).1 =
    [{ rule := "STY-F01", reason := "a", target := ⟨1⟩ }] := by
  decide +kernel

end BarocoTest.Report.Waiver
