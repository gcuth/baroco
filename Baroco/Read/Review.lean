import Baroco.Sort

/-!
# The reviews of the forms of another reader

A form can say more than its sentence says, or less. In the round-trip
review, a reader who did not write a form sees the words of the text and the
form in controlled English, and answers one question: do the two say one
thing (the specification, section 11.8)? A review is such an answer. It is a
part of the reading of the reviewer, about the form of a proposition of
another reader.

A review has the form in words that the reviewer read. A later form of the
proposition has other words, so the checks can see that a review is for a
form that the proposition does not have any more.
-/

namespace Baroco.Read

/-- The answer of a reviewer: what the form says, next to the words of the text. -/
inductive ReviewAnswer where
  /-- The form says what the words say. -/
  | same
  /-- The form says more than the words say. -/
  | more
  /-- The form says less than the words say. -/
  | less
  /-- The form says another thing. -/
  | different
  deriving DecidableEq, Repr

namespace ReviewAnswer

/-- Each answer, in the order of the specification. -/
def all : List ReviewAnswer := [.same, .more, .less, .different]

/-- The name of an answer on the wire. -/
def name : ReviewAnswer → String
  | .same => "same"
  | .more => "more"
  | .less => "less"
  | .different => "different"

/-- The answer with the name `name`. -/
def parse (name : String) : Option ReviewAnswer := all.find? (·.name == name)

end ReviewAnswer

/-- A review of the form of a proposition of another reader. -/
structure Review where
  /-- The reader whose form the review is about. -/
  reader : String
  /-- The proposition. -/
  prop : String
  /-- The form in controlled English, as the reviewer read it. -/
  say : String
  /-- The answer. -/
  answer : ReviewAnswer
  /-- What the reviewer says about the answer, in some words. -/
  note : String := ""
  deriving DecidableEq, Repr

/-- The stored reviews with the reviews of a call, in the order of the readers and then of
the propositions. A review of the call takes the place of the stored review of the same
proposition of the same reader. -/
def mergedReviews (stored sent : List Review) : List Review :=
  let isSent (review : Review) : Bool :=
    sent.any fun other => other.reader == review.reader && other.prop == review.prop
  sortBy (fun first second =>
      first.reader < second.reader || (first.reader == second.reader && first.prop < second.prop))
    (stored.filter (!isSent ·) ++ sent)

end Baroco.Read
