import Baroco.Read.Reading
import Baroco.State.Profile

/-!
# Reader state

A reader takes in a text from its first unit to its last. The reader's state at a given place
records what the reader holds at that point:

* the technical terms that the text has defined;
* the chains that the text has introduced: the things a later word can refer to;
* the commitments: who takes which proposition to be true or false, and on what ground;
* the open suppositions, innermost first;
* the questions that the text has asked and not yet answered;
* the promises that the text has made and not yet kept;
* the objections that the author has not yet replied to.

Questions and promises are tracked by the id of their obligation, not by unit. An obligation
is more precise: one unit can make two promises, and the answer to each obligation says where
the text keeps it.

A commitment also records its unit, so that a finding about it can point at words.
-/

namespace Baroco.State

open Baroco.Read

/-- A commitment: a holder takes a proposition to be true or false, on some ground. -/
structure Commit where
  /-- Who is committed. -/
  holder : Holder
  /-- Id of the proposition. -/
  prop : String
  /-- Whether the holder takes the proposition to be true; `false` for a denial. -/
  polarity : Bool
  /-- Why a reader can take the commitment as established. -/
  ground : Ground
  /-- Id of the unit that makes the commitment. -/
  unit : String
  deriving DecidableEq, Repr

/-- The state of a reader after some units of a text. -/
structure RState where
  /-- Keys of the technical terms that the text has defined. -/
  defined : List String := []
  /-- Ids of the chains that the text has introduced. -/
  chains : List String := []
  /-- Commitments, in text order. -/
  commits : List Commit := []
  /-- Unit ids of the open suppositions, innermost first. -/
  path : List String := []
  /-- Obligation ids of the questions that the text has asked and not yet answered. -/
  questions : List String := []
  /-- Obligation ids of the promises that the text has made and not yet kept. -/
  promises : List String := []
  /-- Objections the author has not replied to, as pairs of the proposition the objection is
  against and the id of the unit that states it. -/
  objections : List (String × String) := []
  deriving DecidableEq, Repr

/-- Field by field, the items of `state` that `other` lacks. Called on the state after a unit,
with the state before it as `other`, it returns what the unit added; called the other way
round, it returns what the unit removed. -/
def RState.without (state other : RState) : RState where
  defined := state.defined.filter (!other.defined.contains ·)
  chains := state.chains.filter (!other.chains.contains ·)
  commits := state.commits.filter (!other.commits.contains ·)
  path := state.path.filter (!other.path.contains ·)
  questions := state.questions.filter (!other.questions.contains ·)
  promises := state.promises.filter (!other.promises.contains ·)
  objections := state.objections.filter (!other.objections.contains ·)

end Baroco.State
