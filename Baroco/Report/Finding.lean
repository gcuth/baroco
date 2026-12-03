import Baroco.Source.Block

/-!
# Findings

A finding is one reported problem. It names its check and points at the words
of a span of a paragraph, where the problem is in words. The quoted words of a
finding are cut from the text of the block, so a finding cannot quote words
that are not in the source.
-/

namespace Baroco.Report

open Baroco.Source

/-- How serious a finding is. A banned pattern of a style rule is an error. -/
inductive Severity where
  /-- The text or the reading must change. -/
  | error
  /-- The text or the reading probably must change. -/
  | warn
  /-- Information that needs no change. -/
  | note
  deriving DecidableEq, Repr

/-- The place of a severity in the order from `note` to `error`. -/
def Severity.rank : Severity → Nat
  | .note => 0
  | .warn => 1
  | .error => 2

/-- The name of a severity on the wire. -/
def Severity.toString : Severity → String
  | .error => "error"
  | .warn => "warn"
  | .note => "note"

instance : ToString Severity := ⟨Severity.toString⟩

/-- The severity with the name `name`. -/
def Severity.parse (name : String) : Option Severity :=
  [Severity.error, .warn, .note].find? (·.toString == name)

/-- What is at fault for a finding. -/
inductive Blame where
  /-- Nobody decided yet. -/
  | «open»
  /-- The text. -/
  | text
  /-- The reading. -/
  | reading
  /-- The lexicon. -/
  | lexicon
  /-- The tool. -/
  | tool
  deriving DecidableEq, Repr

/-- The name of a blame on the wire. -/
def Blame.toString : Blame → String
  | .open => "open"
  | .text => "text"
  | .reading => "reading"
  | .lexicon => "lexicon"
  | .tool => "tool"

instance : ToString Blame := ⟨Blame.toString⟩

/-- Each blame. -/
def Blame.all : List Blame := [.open, .text, .reading, .lexicon, .tool]

/-- The blame with the name `name`. -/
def Blame.parse (name : String) : Option Blame := Blame.all.find? (·.toString == name)

/-- What the owner decided about a finding. -/
inductive Status where
  /-- Nobody decided yet. -/
  | «open»
  /-- The text was corrected. -/
  | fixed
  /-- The reading was wrong, not the text. -/
  | readingError
  /-- The owner accepts the finding, with a reason. -/
  | waived
  /-- The finding no longer comes from the current layers. -/
  | stale
  deriving DecidableEq, Repr

/-- The name of a status on the wire. -/
def Status.toString : Status → String
  | .open => "open"
  | .fixed => "fixed"
  | .readingError => "reading-error"
  | .waived => "waived"
  | .stale => "stale"

instance : ToString Status := ⟨Status.toString⟩

/-- Each status. -/
def Status.all : List Status := [.open, .fixed, .readingError, .waived, .stale]

/-- The status with the name `name`. -/
def Status.parse (name : String) : Option Status := Status.all.find? (·.toString == name)

/-- One value of the evidence of a finding. -/
inductive Datum where
  /-- A text. -/
  | text (value : String)
  /-- A count or a number. -/
  | count (value : Nat)
  /-- A list of texts. -/
  | texts (values : List String)
  deriving DecidableEq, Repr

/-- One reported problem. -/
structure Finding where
  /-- The id of the check, such as `STY-W02`. -/
  check : String
  /-- How serious the problem is. -/
  severity : Severity
  /-- The words that the finding points at, if the problem is in words. -/
  place : Option Place
  /-- One or two sentences that state the problem. -/
  message : String
  /-- What shows the problem, as named values. -/
  evidence : List (String × Datum) := []
  /-- Ways to repair the problem. -/
  repairs : List String := []
  /-- The ids of the readers whose layers the finding rests on. -/
  readers : List String := []
  /-- Marks such as `not-independent`. -/
  flags : List String := []
  deriving DecidableEq, Repr

/-- Are two findings the same finding for the findings log: the same check at the same
words, with the same readers and the same evidence? The key of a finding has these parts.
The message, the severity, the repairs and the flags can change, and the finding keeps its
id and its decision. -/
def Finding.isSame (first second : Finding) : Bool :=
  first.check == second.check && first.place == second.place &&
  first.readers == second.readers && first.evidence == second.evidence

/-- The readers and the flags of a finding, as text after its message: ` Readers: b1, s1.`
and ` Flags: corroborated.` A finding with no reader has no text for the readers, and a
finding with no flag has no text for the flags. A line of a tool and an item of a report
have this text, so that each verdict names its reading. -/
def Finding.provenance (finding : Finding) : String :=
  (if finding.readers.isEmpty then "" else s!" Readers: {", ".intercalate finding.readers}.") ++
  (if finding.flags.isEmpty then "" else s!" Flags: {", ".intercalate finding.flags}.")

/-- The words of a place, cut from the text of its block. -/
def quote (blocks : List Block) (place : Place) : Option String :=
  match blocks.find? (·.id == place.para) with
  | some block => (block.quote place.span).map String.ofList
  | none => none

/-- The largest number of words of a quote that a line of text shows whole. -/
def longQuote : Nat := 12

/-- The words of a place for a line of text: a quote of more than `longQuote` words shows
its first 6 words and its last 3 words, with `...` between them. The record of a finding and
the report have every word. -/
def shortQuote (blocks : List Block) (place : Place) : Option String :=
  let span := place.span
  if span.stop - span.start ≤ longQuote then quote blocks place
  else do
    let head ← quote blocks { place with span := ⟨span.start, span.start + 6⟩ }
    let tail ← quote blocks { place with span := ⟨span.stop - 3, span.stop⟩ }
    pure s!"{head} ... {tail}"

end Baroco.Report
