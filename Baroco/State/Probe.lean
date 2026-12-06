import Baroco.Counted
import Baroco.State.Walk

/-!
# Background probe

A profile lists its reader's background terms: the technical terms the reader knows before
reading the text. The probe works out which of them the text actually needs. It removes one
term from the profile, runs the checks again, and looks for a finding that was not there
before. A term that produces such a finding is one the text uses without defining it in time,
so the reader must bring it.

`READ-BACKGROUND` is a note about the document as a whole, not a fault: it lists the terms
that the text needs, in the order of their first uses. It shows the author what the text asks
of its reader.

The probe takes the checks as a function, so it needs no list of them. Only a background term
that the document uses can be one the text needs. The reader's states do not depend on the
profile, so the probe reuses the steps of the walk.
-/

namespace Baroco.State

open Baroco.Report

/-- The same walk for a reader who does not know `term`: the term is removed from the
background of the profile. -/
def Walk.unknowing (walk : Walk) (term : String) : Walk :=
  { walk with
    profile := { walk.profile with background := walk.profile.background.filter (· != term) } }

/-- Background terms of the profile that the text needs, in the order of their first uses:
removing such a term from the profile makes `findings` report a finding that it does not
report otherwise. -/
def neededBackground (findings : Walk → List Finding) (walk : Walk) : List String :=
  let base := findings walk
  let used := (walk.frame.obligations.filterMap (·.origin.termKey)).eraseDups.filter
    walk.profile.background.contains
  used.filter fun term => (findings (walk.unknowing term)).any (!base.contains ·)

/-- The `READ-BACKGROUND` finding: the background terms that the text needs, if it needs at
least one. `findings` computes the findings of the other checks for a walk. -/
def backgroundFindings (findings : Walk → List Finding) (walk : Walk) : List Finding :=
  match neededBackground findings walk with
  | [] => []
  | terms =>
    [walk.fault "READ-BACKGROUND" .note none
      (s!"The text needs {if terms.length == 1 then "this background term" else "these background terms"} " ++
       s!"of the profile {walk.profile.name}: {quoted terms}. A reader who does not " ++
       "know such a term has a finding at its first use.")
      [("terms", .texts terms)]]

end Baroco.State
