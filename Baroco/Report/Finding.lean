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

/-- One value of the evidence of a finding. -/
inductive Datum where
  /-- A text. -/
  | text (value : String)
  /-- A count or a number. -/
  | count (value : Nat)
  /-- A list of texts. -/
  | texts (values : List String)
  deriving DecidableEq, Repr

/-- The place of a finding: a span of words in one paragraph. -/
structure Place where
  /-- The paragraph. -/
  para : ParaId
  /-- The words. -/
  span : Span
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

/-- The words of a place, cut from the text of its block. -/
def quote (blocks : List Block) (place : Place) : Option String :=
  match blocks.find? (·.id == place.para) with
  | some block => (block.quote place.span).map String.ofList
  | none => none

end Baroco.Report
