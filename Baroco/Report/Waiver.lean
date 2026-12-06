import Baroco.Report.Source

/-!
# Source waivers

An author can waive a rule for one block in the source, with an HTML comment
on lines of its own before the block:

    <!-- baroco: allow STY-F01 because the dashes are in a quoted title -->

The waiver applies to the next block of text. The rule drops its hits in that
block: they produce no findings and do not count towards a budget. Every
report lists the waivers, so a waiver cannot be silent.

A comment that starts with `baroco:` but is not a waiver in effect raises
`SRC-WAIVER`: the form is wrong, the comment is inside a block of text, no
rule has the id, or no block of text follows. An author who wrote such a
comment expects a waiver, so the report says that there is none.
-/

namespace Baroco.Report

open Baroco.Source

/-- A waiver in the source. -/
structure SourceWaiver where
  /-- Id of the rule that the waiver applies to. -/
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
  /-- The comment is for the checker but does not have the form of a waiver. -/
  | malformed
  deriving DecidableEq, Repr

/-- Words of a text: its runs of non-whitespace characters. `word` holds the characters of
the current word, last character first. -/
private def wordsFrom (word : List Char) : List Char → List String
  | [] => if word.isEmpty then [] else [String.ofList word.reverse]
  | c :: rest =>
    if isSpace c then
      (if word.isEmpty then [] else [String.ofList word.reverse]) ++ wordsFrom [] rest
    else wordsFrom (c :: word) rest

/-- What the HTML comment `comment` says to the checker. The words of a waiver are `baroco:`,
`allow`, a rule id, `because`, and a reason of at least one word. -/
def directive (comment : List Char) : Directive :=
  let opened := (indexOfRun "<!--".toList comment).map fun before => comment.drop (before + 4)
  let inner := opened.bind fun text => (indexOfRun "-->".toList text).map text.take
  match (inner.map (wordsFrom [])).getD [] with
  | "baroco:" :: "allow" :: rule :: "because" :: first :: more =>
    .waiver rule (" ".intercalate (first :: more))
  | "baroco:" :: _ => .malformed
  | _ => .none

/-- Where a comment sits in the source. -/
inductive CommentPlace where
  /-- Inside a block of text. -/
  | inBlock
  /-- On lines of its own, before the block of text `block`. -/
  | before (block : ParaId)
  /-- On lines of its own, with no block of text after it. -/
  | atEnd
  deriving DecidableEq, Repr

/-- A comment in the source. -/
structure Comment where
  /-- Text of the comment, including its marks `<!--` and `-->`. -/
  text : List Char
  /-- Byte offset of the start, within the source. -/
  start : Nat
  /-- Byte offset just past the end, within the source. -/
  stop : Nat
  /-- Where the comment sits. -/
  place : CommentPlace
  deriving DecidableEq, Repr

/-- Comments inside a block of text, in source order. -/
private def inlineComments (block : Block) : List Comment :=
  block.marks.filterMap fun mark =>
    match mark.kind with
    | .comment => (slice block.text mark.start mark.stop).map fun text =>
        { text, start := block.start + mark.start, stop := block.start + mark.stop,
          place := .inBlock }
    | _ => none

/-- Comments of some blocks in source order, and the first block of text among them. -/
private def commentsFrom : List Part → List Comment × Option ParaId
  | [] => ([], none)
  | .text block :: rest => (inlineComments block ++ (commentsFrom rest).1, some block.id)
  | .other block :: rest =>
    let (found, next) := commentsFrom rest
    if block.kind == .comment then
      ({ text := block.text, start := block.start, stop := block.stop,
         place := next.elim .atEnd .before } :: found, next)
    else (found, next)

/-- Comments of a source with the blocks `parts`, in source order. -/
def comments (parts : List Part) : List Comment := (commentsFrom parts).1

/-- Form of a waiver, for the text of a finding. -/
def waiverForm : String := "<!-- baroco: allow <rule-id> because <reason> -->"

/-- What a comment is to the checker. -/
inductive Verdict where
  /-- The comment is not for the checker. -/
  | ignored
  /-- The comment is a waiver in effect. -/
  | waives (waiver : SourceWaiver)
  /-- The comment is for the checker but waives nothing. `name` names the fault; `message`
  describes it and completes a sentence about the comment. -/
  | fault (name message : String)
  deriving DecidableEq, Repr

/-- What a comment is to the checker. `known` holds the rule ids. -/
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
Findings for the comments that are for the checker but waive nothing, each
given with the name and message of its fault. `earlier` holds the first line
and fault of every such comment already seen.

A finding's evidence holds the comment's first line, the fault's name, and the
comment's occurrence number among comments with the same first line and
fault. It holds no byte offset, so the finding keeps its key when earlier text
changes.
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

/-- Waivers in the source with the blocks `parts`, and findings for the comments that are for
the checker but waive nothing, both in source order. `known` holds the rule ids. A waiver
applies to the next block of text after its comment. -/
def sourceWaivers (known : List String) (parts : List Part) : List SourceWaiver × List Finding :=
  let verdicts := (comments parts).map fun comment => (comment, verdict known comment)
  (verdicts.filterMap fun
     | (_, .waives waiver) => some waiver
     | _ => none,
   faultFindings [] <| verdicts.filterMap fun
     | (comment, .fault name message) => some (comment, name, message)
     | _ => none)

end Baroco.Report
