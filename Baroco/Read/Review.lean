import Baroco.Sort

/-!
# Reviews of forms

A form can say more than its sentence, or less. In the round-trip review, a
reader who did not write a form sees the words of the text next to the form
rendered in controlled English, and answers one question: do both say the same
thing? A review records that answer. It belongs to the reviewer's reading and
concerns the form of a proposition in another reader's reading.

A review keeps the controlled-English text that the reviewer read. If the
proposition later gets a new form, that text no longer matches, so the checks
can tell that the review is about a form the proposition no longer has.
-/

namespace Baroco.Read

/-- A reviewer's answer: what the form says compared with the words of the text. -/
inductive ReviewAnswer where
  /-- The form says what the words say. -/
  | same
  /-- The form says more than the words say. -/
  | more
  /-- The form says less than the words say. -/
  | less
  /-- The form says something else. -/
  | different
  deriving DecidableEq, Repr

namespace ReviewAnswer

/-- Every answer. -/
def all : List ReviewAnswer := [.same, .more, .less, .different]

/-- Wire name of an answer. -/
def name : ReviewAnswer → String
  | .same => "same"
  | .more => "more"
  | .less => "less"
  | .different => "different"

/-- Parses a wire name into an answer. -/
def parse (name : String) : Option ReviewAnswer := all.find? (·.name == name)

end ReviewAnswer

/-- A review of the form of a proposition in another reader's reading. -/
structure Review where
  /-- The reader whose form is under review. -/
  reader : String
  /-- Id of the proposition. -/
  prop : String
  /-- The form in controlled English, as the reviewer read it. -/
  say : String
  /-- The reviewer's answer. -/
  answer : ReviewAnswer
  /-- A short free-text comment on the answer. -/
  note : String := ""
  deriving DecidableEq, Repr

/-- Merges the reviews of a call into the stored reviews, sorted by reader and then by
proposition. A review in the call replaces any stored review of the same reader's
proposition. -/
def mergedReviews (stored sent : List Review) : List Review :=
  let isSent (review : Review) : Bool :=
    sent.any fun other => other.reader == review.reader && other.prop == review.prop
  sortBy (fun first second =>
      first.reader < second.reader || (first.reader == second.reader && first.prop < second.prop))
    (stored.filter (!isSent ·) ++ sent)

end Baroco.Read
