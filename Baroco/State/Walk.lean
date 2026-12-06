import Baroco.Arg.Label
import Baroco.Doc
import Baroco.Oblig.Gen
import Baroco.Report.Finding
import Baroco.State.Repairs
import Baroco.State.Step

/-!
# Reader walks

Coherence checks look at what a reader holds at each place in the text. A walk provides this
for one reading and one profile: the document, the frame of the reading, and the units in
text order, each paired with the reader's state after it.

`stateAt` returns the state at some words. A check uses it to ask what the reader holds on
arriving at those words: which terms are defined, which chains a word can refer to, and so on.

Every finding of a T3 check rests on the walk's reading and carries the repairs of its check
(`Baroco.State.Repairs`). It also rests on a syntax annotation if the check used something
that only the annotation provides: an obligation that the unannotated document does not
raise, or the lemmas of a paragraph's words.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report

/-- Commitments of the author that the logic refutes: no situation makes all of their forms
true. -/
structure Clash where
  /-- The commitments that have a form, as pairs of proposition id and whether the author
  takes it to be true. -/
  claims : List (String × Bool)
  /-- How the clash is certified: `table` for a truth table, or `script` for a proof that Lean
  checked. -/
  how : String
  /-- For commitments with a modal form: the assumptions that the result depends on, as the
  name and frame condition of each modality in the forms. -/
  frames : List (String × String) := []
  deriving DecidableEq, Repr

/-- What the logic has established about a reading, for the T3 checks: the verdicts of its
steps, and the author's commitments if the logic refutes them. -/
structure Proved where
  /-- Logic verdicts for the steps of the map. -/
  verdicts : Arg.Verdicts := {}
  /-- The author's commitments, if the logic refutes them. -/
  clash : Option Clash := none
  deriving DecidableEq, Repr

/-- The walk of a reader through a reading. -/
structure Walk where
  /-- The document. -/
  doc : Doc
  /-- The reading, the obligations of the document and its paragraphs. -/
  frame : Frame
  /-- Profile of the reader that the checks assume. -/
  profile : Profile
  /-- Units of the reading in text order, each with the state after it. -/
  steps : List (TextUnit × RState)
  /-- Ids of the obligations that rest on a syntax annotation: the unannotated document raises
  none of them. -/
  bySyntax : List String := []
  /-- Logic verdicts for the steps of the map: those that tier T4 derives from the forms of
  the reading and from the runs of proof files that the server holds. -/
  verdicts : Arg.Verdicts := {}
  /-- The author's commitments, if tier T4 refutes them from the forms of the reading. -/
  clash : Option Clash := none

namespace Walk

/-- Builds the walk of a reader with the given profile through the reading of a frame. `doc`
is the frame's document, and `bySyntax` lists the ids of its obligations that rest on a
syntax annotation. -/
def of (doc : Doc) (frame : Frame) (profile : Profile) (bySyntax : List String := []) : Walk :=
  { doc, frame, profile, bySyntax, steps := frame.units.zip ((trace frame).map (·.2)) }

/-- Readers of the syntax annotations that the given obligations rest on: for each obligation
that only a syntax annotation raises, the reader whose annotation is in force for its
paragraph. -/
def annotators (walk : Walk) (obligations : List Obligation) : List String :=
  Oblig.annotators walk.doc walk.bySyntax obligations

/-- The reader's state at the end of the reading. -/
def last (walk : Walk) : RState := (walk.steps.getLast?.map (·.2)).getD {}

/-- The reader's state at some words: the state after the last unit that starts at or before
the first of those words. A unit that starts at the words contains them, so the state
includes its effects. Words before every unit get the empty state. -/
def stateAt (walk : Walk) (place : Place) : RState :=
  let started := walk.steps.takeWhile fun (unit, _) =>
    !place.startsBefore walk.frame.order unit.place
  (started.getLast?.map (·.2)).getD {}

/-- Builds a coherence finding. It rests on the walk's reading and on the syntax annotations of
`annotators`, and carries the repairs of its check. The reading's reader comes first among its
readers; the others follow in name order. -/
def fault (walk : Walk) (check : String) (severity : Severity) (place : Option Place)
    (message : String) (evidence : List (String × Datum) := [])
    (annotators : List String := []) : Finding :=
  let reader := walk.frame.reading.reader.id
  { check, severity, place, message, evidence
    repairs := repairsOf check
    readers := reader :: sortBy (· < ·) (annotators.eraseDups.filter (· != reader)) }

end Walk

end Baroco.State
