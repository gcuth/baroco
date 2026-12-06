import Baroco.Arg.Label
import Baroco.Doc
import Baroco.Oblig.Gen
import Baroco.Report.Finding
import Baroco.State.Repairs
import Baroco.State.Step

/-!
# The walk of a reader through a reading

A check of the coherence of a text reads what a reader has at each place of
the text (the specification, section 10.2). A walk has this for one reading
and one profile: the document, the frame of the reading, and the units in
the order of the text, each with the state of the reader after it.

`stateAt` gives the state at some words. A check asks it what the reader has
when the reader comes to these words: the terms that are defined there, the
chains that a word can refer to there, and so on.

A finding of a check of this tier rests on the reading of the walk, and it
has the repairs of its check (`Baroco.State.Repairs`). It rests on a syntax
annotation too if the check read what only this annotation gives: an
obligation that the document with no annotation does not raise, or the
lemmas of the words of a paragraph.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report

/-- Commitments of the author that the logic refutes: no situation makes each of their forms
true (the specification, section 11.7). -/
structure Clash where
  /-- The commitments with a form: the proposition, and if the author takes it to be so. -/
  claims : List (String × Bool)
  /-- The certificate: `table` for the truth table, or `script` for a proof that Lean
  checked. -/
  how : String
  /-- For commitments with a modal form: the assumptions of the answer. They are the name and
  the frame condition of each modality of the forms. -/
  frames : List (String × String) := []
  deriving DecidableEq, Repr

/-- What the logic knows of a reading, for the checks of tier T3: the verdicts of its steps,
and the commitments of the author if the logic refutes them. -/
structure Proved where
  /-- The verdicts of the logic for the steps of the map. -/
  verdicts : Arg.Verdicts := {}
  /-- The commitments of the author, if the logic refutes them. -/
  clash : Option Clash := none
  deriving DecidableEq, Repr

/-- The walk of a reader through a reading. -/
structure Walk where
  /-- The document. -/
  doc : Doc
  /-- The reading, the obligations of the document and its paragraphs. -/
  frame : Frame
  /-- The profile of the reader that the checks assume. -/
  profile : Profile
  /-- The units of the reading in the order of the text, each with the state after it. -/
  steps : List (TextUnit × RState)
  /-- The ids of the obligations that rest on a syntax annotation: the document with no
  annotation raises no obligation with these ids. -/
  bySyntax : List String := []
  /-- The verdicts of the logic for the steps of the map (the specification, section 11.2):
  those of tier T4 for the forms of the reading and the runs of proof files that the server
  has. -/
  verdicts : Arg.Verdicts := {}
  /-- The commitments of the author, if the logic refutes them: those of tier T4 for the
  forms of the reading. -/
  clash : Option Clash := none

namespace Walk

/-- The walk of a reader with the profile `profile` through the reading of a frame. `doc`
is the document of the frame, and `bySyntax` has the ids of its obligations that rest on a
syntax annotation. -/
def of (doc : Doc) (frame : Frame) (profile : Profile) (bySyntax : List String := []) : Walk :=
  { doc, frame, profile, bySyntax, steps := frame.units.zip ((trace frame).map (·.2)) }

/-- The readers of the syntax annotations that some obligations rest on: for each obligation
that only a syntax annotation raises, the reader of the annotation in force for its
paragraph. -/
def annotators (walk : Walk) (obligations : List Obligation) : List String :=
  Oblig.annotators walk.doc walk.bySyntax obligations

/-- The state of the reader at the end of the reading. -/
def last (walk : Walk) : RState := (walk.steps.getLast?.map (·.2)).getD {}

/-- The state of the reader at some words: the state after the last unit that starts at the
first of these words, or before it. A unit that starts at the words has them, so the state
has what this unit does. Words before each unit have the empty state. -/
def stateAt (walk : Walk) (place : Place) : RState :=
  let started := walk.steps.takeWhile fun (unit, _) =>
    !place.startsBefore walk.frame.order unit.place
  (started.getLast?.map (·.2)).getD {}

/-- A finding of a check of the coherence of a text: it rests on the reading of the walk and
on the syntax annotations of the readers `annotators`, and it has the repairs of its check.
The reader of the reading is the first of its readers, and the other readers are in the
order of their names. -/
def fault (walk : Walk) (check : String) (severity : Severity) (place : Option Place)
    (message : String) (evidence : List (String × Datum) := [])
    (annotators : List String := []) : Finding :=
  let reader := walk.frame.reading.reader.id
  { check, severity, place, message, evidence
    repairs := repairsOf check
    readers := reader :: sortBy (· < ·) (annotators.eraseDups.filter (· != reader)) }

end Walk

end Baroco.State
