import Baroco.Read.Comparison
import Baroco.State.Step

/-!
# Rendering reader state

A tool returns a reader's state both as structured content and as text. The text has one list
per field of the state, plus a list of what a unit changed. Each item carries what a reader of
the text needs to locate it: a proposition shows its gloss, a unit or an obligation shows its
words, and a commitment shows its ground and whether the profile accepts it.

A list longer than `shownItems` shows only its last items in the text; the structured content
keeps every item.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Oblig
open Baroco.Read

/-- Most items that the text shows for one list of a state. -/
def shownItems : Nat := 30

/-- Renders a list as lines: its title with its item count, then its last items (at most
`shownItems`). -/
def listed (title : String) (items : List String) : List String :=
  let count :=
    if items.length > shownItems then s!"{items.length}. The last {shownItems}:"
    else if items.isEmpty then "none." else s!"{items.length}."
  s!"{title}: {count}" :: (items.drop (items.length - shownItems)).map (s!"- {·}")

/-- Renders a proposition as its id and gloss, or as the bare id if the map does not contain
it. -/
def propText (frame : Frame) (prop : String) : String := frame.reading.map.propText prop

/-- Renders a commitment as its unit, holder, proposition and ground, noting when the profile
does not accept the ground. A denial puts `not` before its proposition. -/
def commitText (frame : Frame) (profile : Profile) (commit : Commit) : String :=
  let ground := match commit.ground with
    | .argued step => s!"argued by {step}"
    | other => other.name
  let verdict := if profile.accepts commit.ground then "" else ", not accepted"
  let denial := if commit.polarity then "" else "not "
  s!"{commit.unit} {commit.holder.name}: {denial}{propText frame commit.prop} ({ground}{verdict})"

/-- Renders a question or promise as the id and words of its obligation, followed for a
promise by what the text promises, if the reader gave it. -/
private def obligationText (blocks : List Block) (frame : Frame) (id : String) : String :=
  match frame.obligations.find? (·.id == id) with
  | some obligation =>
    let gloss := match frame.answer obligation with
      | some (.promise gloss _) => gloss
      | _ => ""
    s!"{id} {placeText blocks ⟨obligation.para, obligation.span⟩}" ++
      (if gloss.isEmpty then "" else s!": {gloss}")
  | none => id

/-- Renders each field of a state, in field order, as the name of one of its items, the title
of its list, and the rendered items. -/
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

/-- Renders what a unit added to or removed from a state as a single list, each item prefixed
with the name of its field. -/
def changeLines (title : String) (blocks : List Block) (frame : Frame) (profile : Profile)
    (change : RState) : List String :=
  listed title <| (fields blocks frame profile change).flatMap fun (name, _, items) =>
    items.map (s!"{name} {·}")

/-- Renders a state as one list per field. -/
def stateLines (blocks : List Block) (frame : Frame) (profile : Profile) (state : RState) :
    List String :=
  (fields blocks frame profile state).flatMap fun (_, title, items) => listed title items

end Baroco.State
