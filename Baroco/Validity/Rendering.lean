import Baroco.Logic.Say
import Baroco.State.Step
import Baroco.Validity.Steps

/-!
# The forms of a reading in words

A form can say more than its sentence says, or less. A reader who did not
write the form can see this, if the reader has the words of the text and the
form in words (the specification, section 11.8, the round-trip review).
`renderingsOf` gives each form of a reading in controlled English
(`Baroco.Logic.say`), with the units that express its proposition. The words
come from the form and from the templates of the signature only: the gloss
of the proposition takes no part, so a gloss cannot hide what the form says.
-/

namespace Baroco.Validity

open Baroco.Read

/-- The form of a proposition in words, with the units that express the proposition. -/
structure Rendering where
  /-- The proposition. -/
  prop : String
  /-- The form in controlled English. -/
  say : String
  /-- The units that express the proposition, in the order of the text. -/
  units : List TextUnit
  deriving DecidableEq, Repr

/-- The rendering of each proposition of a reading that has a form. The propositions are in
the order of the text of their first units, and a proposition that no unit expresses is
after the other ones, in the order of the forms. -/
def renderingsOf (doc : Doc) (reading : Reading) : List Rendering :=
  let frame : State.Frame := { reading, obligations := [], order := doc.blocks.map (·.id) }
  let units := frame.units
  let stated := (units.flatMap (·.props)).eraseDups
  let props := stated ++ (reading.forms.props.map (·.prop)).filter (!stated.contains ·)
  props.filterMap fun prop =>
    (formOf? reading prop).map fun form =>
      { prop, say := Logic.say reading.forms.sig form
        units := units.filter (·.props.contains prop) }

end Baroco.Validity
