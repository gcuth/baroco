import Baroco.Read.Comparison
import Baroco.State.Step

/-!
# The state of a reader as text

A tool gives the state of a reader as structured content and as text. The
text has a list for each field of the state, and a list of what a unit
changed. An item of a list has what a reader of the text needs to find it: a
proposition has its gloss, a unit and an obligation have their words, and a
commitment has its ground and the verdict of the profile on it.

A list of the text has its last items only, if it has more than
`shownItems`: the structured content has each item.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Oblig
open Baroco.Read

/-- The largest number of items of one list of a state that a text shows. -/
def shownItems : Nat := 30

/-- The lines of a list: its title with the number of its items, and then its last
items. -/
def listed (title : String) (items : List String) : List String :=
  let count :=
    if items.length > shownItems then s!"{items.length}. The last {shownItems}:"
    else if items.isEmpty then "none." else s!"{items.length}."
  s!"{title}: {count}" :: (items.drop (items.length - shownItems)).map (s!"- {·}")

/-- A proposition as text: its id and its gloss. A proposition that the map does not have
has its id only. -/
def propText (frame : Frame) (prop : String) : String := frame.reading.map.propText prop

/-- A commitment as text: its unit, its holder, its proposition, its ground, and the verdict
of the profile if the profile does not accept the ground. A denial has the word `not` before
its proposition. -/
def commitText (frame : Frame) (profile : Profile) (commit : Commit) : String :=
  let ground := match commit.ground with
    | .argued step => s!"argued by {step}"
    | other => other.name
  let verdict := if profile.accepts commit.ground then "" else ", not accepted"
  let denial := if commit.polarity then "" else "not "
  s!"{commit.unit} {commit.holder.name}: {denial}{propText frame commit.prop} ({ground}{verdict})"

/-- A question or a promise as text: the id and the words of its obligation. A promise has
what the text promises after them, if the reader said it. -/
private def obligationText (blocks : List Block) (frame : Frame) (id : String) : String :=
  match frame.obligations.find? (·.id == id) with
  | some obligation =>
    let gloss := match frame.answer obligation with
      | some (.promise gloss _) => gloss
      | _ => ""
    s!"{id} {placeText blocks ⟨obligation.para, obligation.span⟩}" ++
      (if gloss.isEmpty then "" else s!": {gloss}")
  | none => id

/-- The items of each field of a state as text, in the order of the fields: the name of an
item of the field, the title of the list of the field, and the items. -/
private def fields (blocks : List Block) (frame : Frame) (profile : Profile) (state : RState) :
    List (String × String × List String) :=
  let chain (id : String) : String :=
    id ++ (((frame.reading.chains.find? (·.id == id)).map fun found => s!" \"{found.label}\"").getD "")
  let unit (id : String) : String :=
    id ++ (((frame.reading.units.find? (·.id == id)).map fun found =>
      s!" {placeText blocks found.place}").getD "")
  [("term", "Defined terms", state.defined),
   ("chain", "Chains", state.chains.map chain),
   ("commitment", "Commitments", state.commits.map (commitText frame profile)),
   ("supposition", "Open suppositions", state.path.map unit),
   ("question", "Open questions", state.questions.map (obligationText blocks frame)),
   ("promise", "Open promises", state.promises.map (obligationText blocks frame)),
   ("objection", "Objections with no reply", state.objections.map fun (prop, stated) =>
      s!"to {propText frame prop} from {stated}")]

/-- The lines of what a unit added to a state, or of what it removed: one list of the items
of each field, each with the name of its sort. -/
def changeLines (title : String) (blocks : List Block) (frame : Frame) (profile : Profile)
    (change : RState) : List String :=
  listed title <| (fields blocks frame profile change).flatMap fun (name, _, items) =>
    items.map (s!"{name} {·}")

/-- The lines of a state: the list of each field. -/
def stateLines (blocks : List Block) (frame : Frame) (profile : Profile) (state : RState) :
    List String :=
  (fields blocks frame profile state).flatMap fun (_, title, items) => listed title items

end Baroco.State
