import Baroco.Logic.Say
import Baroco.State.Step
import Baroco.Validity.Steps

/-!
# Forms in words

A form can say more or less than its sentence. A reader who did not write the form can spot
this when shown the words of the text beside the form rendered in words: this is the round-trip
review. `renderingsOf` renders every form of a reading in controlled English
(`Baroco.Logic.say`), together with the units that express its proposition. The wording comes
only from the form and the signature's templates. The proposition's gloss takes no part, so a
gloss cannot hide what the form says.

Another reader records its review answers in the `reviews` section of its own reading
(`Baroco.Read.Review`). `reviewsOf` collects the reviews of a reading's forms. A review keeps
the words that its reviewer read, and it is current if those words match the proposition's
present form.
-/

namespace Baroco.Validity

open Baroco.Read

/-- A proposition's form in words, with the units that express the proposition. -/
structure Rendering where
  /-- The proposition. -/
  prop : String
  /-- The form in controlled English. -/
  say : String
  /-- The units that express the proposition, in text order. -/
  units : List TextUnit
  deriving DecidableEq, Repr

/-- Renders every proposition of a reading that has a form. Propositions come in the text
order of their first units; a proposition that no unit expresses comes after the others, in
the order of the forms. -/
def renderingsOf (doc : Doc) (reading : Reading) : List Rendering :=
  let frame : State.Frame := { reading, obligations := [], order := doc.blocks.map (·.id) }
  let units := frame.units
  let stated := (units.flatMap (·.props)).eraseDups
  let props := stated ++ (reading.forms.props.map (·.prop)).filter (!stated.contains ·)
  props.filterMap fun prop =>
    (formOf? reading prop).map fun form =>
      { prop, say := Logic.say reading.forms.sig form
        units := units.filter (·.props.contains prop) }

/-- Another reader's review of a form in a reading. -/
structure Reviewed where
  /-- The reader who wrote the review. -/
  reviewer : String
  /-- The review. -/
  review : Review
  /-- Whether the review is of the proposition's present form, that is, whether the words that
  the reviewer read are the words of that form. -/
  current : Bool
  deriving DecidableEq, Repr

/-- Collects the reviews of a reading's forms from the other readers' readings `others`, in
the order of those readers. `renderings` holds the reading's forms in words. -/
def reviewsOf (reading : Reading) (renderings : List Rendering) (others : List Reading) :
    List Reviewed :=
  others.flatMap fun other =>
    (other.reviews.filter (·.reader == reading.reader.id)).map fun review =>
      { reviewer := other.reader.id, review
        current := renderings.any fun rendering =>
          rendering.prop == review.prop && rendering.say == review.say }

end Baroco.Validity
