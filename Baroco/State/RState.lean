import Baroco.Read.Reading
import Baroco.State.Profile

/-!
# The state of a reader

A reader takes a text in from its first unit to its last one. The state of
the reader at a place says what the reader has at that place (the
specification, section 10.1):

* the technical terms that the text has defined;
* the chains that the text has introduced: the things that a later word can
  refer to;
* the commitments: who takes which proposition to be so, or to be not so, and
  on which ground;
* the suppositions that are open, the innermost first;
* the questions that the text has asked and not answered;
* the promises that the text has made and not kept;
* the objections that the author has not replied to.

A question and a promise are in the state by the id of their obligation. The
specification names a unit for each. An obligation is more exact: one unit
can make two promises, and the answer to the obligation says where the text
keeps each of them.

A commitment has its unit too, so that a finding about it has words.
-/

namespace Baroco.State

open Baroco.Read

/-- A commitment: a holder takes a proposition to be so, or to be not so, on a ground. -/
structure Commit where
  /-- Who is committed. -/
  holder : Holder
  /-- The proposition, by its id. -/
  prop : String
  /-- Does the holder take the proposition to be so? A denial has `false`. -/
  polarity : Bool
  /-- Why a reader can take the commitment as established. -/
  ground : Ground
  /-- The unit that makes the commitment, by its id. -/
  unit : String
  deriving DecidableEq, Repr

/-- The state of a reader after some units of a text. -/
structure RState where
  /-- The technical terms that the text has defined, each by its key. -/
  defined : List String := []
  /-- The chains that the text has introduced, each by its id. -/
  chains : List String := []
  /-- The commitments, in the order of the text. -/
  commits : List Commit := []
  /-- The suppositions that are open, the innermost first: each the id of its unit. -/
  path : List String := []
  /-- The questions that the text has asked and not answered: each the id of its
  obligation. -/
  questions : List String := []
  /-- The promises that the text has made and not kept: each the id of its obligation. -/
  promises : List String := []
  /-- The objections with no reply of the author: the proposition that an objection is
  against, and the unit that states the objection. -/
  objections : List (String × String) := []
  deriving DecidableEq, Repr

/-- The items of a state that another state does not have, for each field. With the state
before a unit as the other state, the result is what the unit added to the state after it.
In the other direction, the result is what the unit removed. -/
def RState.without (state other : RState) : RState where
  defined := state.defined.filter (!other.defined.contains ·)
  chains := state.chains.filter (!other.chains.contains ·)
  commits := state.commits.filter (!other.commits.contains ·)
  path := state.path.filter (!other.path.contains ·)
  questions := state.questions.filter (!other.questions.contains ·)
  promises := state.promises.filter (!other.promises.contains ·)
  objections := state.objections.filter (!other.objections.contains ·)

end Baroco.State
