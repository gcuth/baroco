import Baroco.Report.Source

/-!
# Waivers in the source

An author can waive a rule for one block in the source. The waiver is an HTML
comment on lines of its own before the block:

    <!-- baroco: allow STY-F01 because the dashes are in a quoted title -->

The waiver is for the next block of text. The rule leaves out its hits in
this block: they are no findings, and they do not count for a budget. Each
report lists the waivers, so a waiver cannot be silent.

A comment that starts with `baroco:` and is no waiver in effect gives the
finding `SRC-WAIVER`: the form is wrong, the comment is inside a block of
text, no rule has the id, or no block of text follows the comment. An author
who wrote such a comment expects a waiver, so the report says that there is
none.
-/

namespace Baroco.Report

open Baroco.Source

/-- A waiver in the source. -/
structure SourceWaiver where
  /-- The id of the rule that the waiver is for. -/
  rule : String
  /-- The reason. -/
  reason : String
  /-- The block of text after the comment. -/
  target : ParaId
  deriving DecidableEq, Repr

/-- What an HTML comment says to the checker. -/
inductive Directive where
  /-- The comment is not for the checker: its first word is not `baroco:`. -/
  | none
  /-- The comment is a waiver for the rule `rule` with the reason `reason`. -/
  | waiver (rule reason : String)
  /-- The comment is for the checker and has not the form of a waiver. -/
  | malformed
  deriving DecidableEq, Repr

/-- The words of a text: its runs of characters that are not whitespace. `word` holds the
characters of the current word, last character first. -/
private def wordsFrom (word : List Char) : List Char → List String
  | [] => if word.isEmpty then [] else [String.ofList word.reverse]
  | c :: rest =>
    if isSpace c then
      (if word.isEmpty then [] else [String.ofList word.reverse]) ++ wordsFrom [] rest
    else wordsFrom (c :: word) rest

/-- What the HTML comment with the text `comment` says to the checker. The words of a waiver
are `baroco:`, `allow`, the id of a rule, `because`, and a reason of one word or more. -/
def directive (comment : List Char) : Directive :=
  let opened := (indexOfRun "<!--".toList comment).map fun before => comment.drop (before + 4)
  let inner := opened.bind fun text => (indexOfRun "-->".toList text).map text.take
  match (inner.map (wordsFrom [])).getD [] with
  | "baroco:" :: "allow" :: rule :: "because" :: first :: more =>
    .waiver rule (" ".intercalate (first :: more))
  | "baroco:" :: _ => .malformed
  | _ => .none

/-- Where a comment is in the source. -/
inductive CommentPlace where
  /-- Inside a block of text. -/
  | inBlock
  /-- On lines of its own. The next block of text is `block`. -/
  | before (block : ParaId)
  /-- On lines of its own, with no block of text after it. -/
  | atEnd
  deriving DecidableEq, Repr

/-- A comment of the source. -/
structure Comment where
  /-- The text of the comment, with its marks `<!--` and `-->`. -/
  text : List Char
  /-- The offset of the first byte in the source. -/
  start : Nat
  /-- The offset after the last byte in the source. -/
  stop : Nat
  /-- Where the comment is. -/
  place : CommentPlace
  deriving DecidableEq, Repr

/-- The comments inside a block of text, in source order. -/
private def inlineComments (block : Block) : List Comment :=
  block.marks.filterMap fun mark =>
    match mark.kind with
    | .comment => (slice block.text mark.start mark.stop).map fun text =>
        { text, start := block.start + mark.start, stop := block.start + mark.stop,
          place := .inBlock }
    | _ => none

/-- The comments of some blocks in source order, and the first block of text of the blocks. -/
private def commentsFrom : List Part → List Comment × Option ParaId
  | [] => ([], none)
  | .text block :: rest => (inlineComments block ++ (commentsFrom rest).1, some block.id)
  | .other block :: rest =>
    let (found, next) := commentsFrom rest
    if block.kind == .comment then
      ({ text := block.text, start := block.start, stop := block.stop,
         place := next.elim .atEnd .before } :: found, next)
    else (found, next)

/-- The comments of a source with the blocks `parts`, in source order. -/
def comments (parts : List Part) : List Comment := (commentsFrom parts).1

/-- The form of a waiver, for the text of a finding. -/
def waiverForm : String := "<!-- baroco: allow <rule-id> because <reason> -->"

/-- What a comment is to the checker. -/
inductive Verdict where
  /-- The comment is not for the checker. -/
  | ignored
  /-- The comment is a waiver in effect. -/
  | waives (waiver : SourceWaiver)
  /-- The comment is for the checker and waives nothing. `name` is the name of the fault.
  `message` says what the fault is: it completes a sentence about the comment. -/
  | fault (name message : String)
  deriving DecidableEq, Repr

/-- What a comment is to the checker. `known` holds the ids of the rules. -/
def verdict (known : List String) (comment : Comment) : Verdict :=
  match directive comment.text with
  | .none => .ignored
  | .malformed =>
    .fault "form"
      s!"starts with \"baroco:\" and is no waiver. A waiver has the form \"{waiverForm}\"."
  | .waiver rule reason =>
    match comment.place, known.contains rule with
    | .inBlock, _ =>
      .fault "inline" <| "is a waiver inside a block of text. It waives nothing. " ++
        "Put a waiver on lines of its own before its block."
    | _, false => .fault "rule" s!"names the rule \"{rule}\". No rule has this id."
    | .atEnd, true => .fault "no block" "is a waiver before no block of text. It waives nothing."
    | .before target, true => .waives { rule, reason, target }

/--
The findings for the comments that are for the checker and waive nothing.
Each comment has the name and the message of its fault. `earlier` holds the
first line and the fault of each such comment before them.

The evidence of a finding has the first line of the comment, the name of the
fault, and the number of the comment among the comments with this first line
and this fault. It has no byte offset, so the finding keeps its key when the
text before it changes.
-/
private def faultFindings (earlier : List (String × String)) :
    List (Comment × String × String) → List Finding
  | [] => []
  | (comment, name, message) :: rest =>
    let first := firstLine comment.text
    let number := (earlier.filter (· == (first, name))).length + 1
    { check := "SRC-WAIVER"
      severity := .warn
      place := none
      message := s!"The comment \"{first}\" at the bytes {comment.start} to {comment.stop} " ++
                 message
      evidence := [("comment", .text first), ("fault", .text name), ("occurrence", .count number)]
      repairs := ["Correct the comment, or remove it."] } ::
    faultFindings ((first, name) :: earlier) rest

/-- The waivers in the source with the blocks `parts`, and the findings for the comments
that are for the checker and waive nothing, each in source order. `known` holds the ids of
the rules. A waiver is for the next block of text after its comment. -/
def sourceWaivers (known : List String) (parts : List Part) : List SourceWaiver × List Finding :=
  let verdicts := (comments parts).map fun comment => (comment, verdict known comment)
  (verdicts.filterMap fun
     | (_, .waives waiver) => some waiver
     | _ => none,
   faultFindings [] <| verdicts.filterMap fun
     | (comment, .fault name message) => some (comment, name, message)
     | _ => none)

end Baroco.Report
