import Baroco.Doc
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
has the repairs of its check (`Baroco.State.Repairs`).
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Read
open Baroco.Report

/-- The walk of a reader through a reading. -/
structure Walk where
  /-- The document. -/
  doc : Doc
  /-- The profile, the reading, the obligations of the document and its paragraphs. -/
  frame : Frame
  /-- The units of the reading in the order of the text, each with the state after it. -/
  steps : List (TextUnit × RState)

namespace Walk

/-- The walk through the reading of a frame. `doc` is the document of the frame. -/
def of (doc : Doc) (frame : Frame) : Walk :=
  { doc, frame, steps := frame.units.zip ((trace frame).map (·.2)) }

/-- The state of the reader at the end of the reading. -/
def last (walk : Walk) : RState := (walk.steps.getLast?.map (·.2)).getD {}

/-- The state of the reader at some words: the state after the last unit that starts at the
first of these words, or before it. A unit that starts at the words has them, so the state
has what this unit does. Words before each unit have the empty state. -/
def stateAt (walk : Walk) (place : Place) : RState :=
  let started := walk.steps.takeWhile fun (unit, _) =>
    !place.startsBefore walk.frame.order unit.place
  (started.getLast?.map (·.2)).getD {}

/-- A finding of a check of the coherence of a text: it rests on the reading of the walk,
and it has the repairs of its check. -/
def fault (walk : Walk) (check : String) (severity : Severity) (place : Option Place)
    (message : String) (evidence : List (String × Datum) := []) : Finding :=
  { check, severity, place, message, evidence
    repairs := repairsOf check
    readers := [walk.frame.reading.reader.id] }

end Walk

end Baroco.State
