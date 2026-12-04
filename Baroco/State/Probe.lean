import Baroco.Counted
import Baroco.State.Walk

/-!
# The background probe

A profile has the background terms of its reader: the technical terms that
the reader knows before the text. The probe says which of them the text
needs (the specification, section 10.2): it takes one term out of the
profile, runs the checks again, and looks for a finding that was not there.
A term with such a finding is a term that the text uses and does not define
in time, so the reader must bring it.

`READ-BACKGROUND` is a note about the document as a whole, and no fault: it
lists the terms that the text needs, in the order of their first uses. An
author reads it to see what the text asks of its reader.

The probe reads the checks as a function, so it has no list of them. Only a
background term that the document uses can be a term that the text needs.
The states of the reader do not depend on the profile, so the probe keeps
the steps of the walk.
-/

namespace Baroco.State

open Baroco.Report

/-- The walk for a reader who does not know a term: the profile has the other background
terms. -/
def Walk.unknowing (walk : Walk) (term : String) : Walk :=
  let profile := walk.frame.profile
  { walk with
    frame := { walk.frame with
      profile := { profile with background := profile.background.filter (· != term) } } }

/-- The background terms of the profile that the text needs, in the order of their first
uses: without such a term in the profile, the checks `findings` give a finding that they do
not give with it. -/
def neededBackground (findings : Walk → List Finding) (walk : Walk) : List String :=
  let base := findings walk
  let used := (walk.frame.obligations.filterMap (·.origin.termKey)).eraseDups.filter
    walk.frame.profile.background.contains
  used.filter fun term => (findings (walk.unknowing term)).any (!base.contains ·)

/-- The finding of `READ-BACKGROUND`: the background terms that the text needs, if it needs
one at least. `findings` gives the findings of the other checks for a walk. -/
def backgroundFindings (findings : Walk → List Finding) (walk : Walk) : List Finding :=
  match neededBackground findings walk with
  | [] => []
  | terms =>
    [walk.fault "READ-BACKGROUND" .note none
      (s!"The text needs {if terms.length == 1 then "this background term" else "these background terms"} " ++
       s!"of the profile {walk.frame.profile.name}: {quoted terms}. A reader who does not " ++
       "know such a term has a finding at its first use.")
      [("terms", .texts terms)]]

end Baroco.State
