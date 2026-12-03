import Baroco.State.Render
import Baroco.State.Walk

/-!
# The checks of the claims

A claim of the author is a proposition that the author asserts: a unit of
the author with the force `assert`, in no supposition, expresses it. The
checks (the specification, section 10.2):

* `READ-CLAIM-BARE`: the author asserts a proposition and gives no ground
  for it, and the profile does not accept a claim on the word of the author.
  It is a warning for the thesis and for a premise of a step, and a note for
  each other claim.
* `READ-THESIS-NONE`, a warning: the reader named no thesis.
* `READ-ORPHAN`, a note: a claim with no ground and with no role in the
  argument map. It supports nothing, nothing supports it, and it is not the
  thesis.

A proposition has a ground if one commitment of the author to it has another
ground than the word of the author or a supposition: a definition, an
argument, a source, an example, or what people in general hold
(`Baroco.State.Step`). A denial, an example and a concession are no claims of
these checks, and neither is the view of another holder.

The thesis is the thesis of the map, and each proposition that the thesis
unit of the gist expresses.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Read
open Baroco.Report

namespace Walk

/-- The propositions of the thesis: the thesis of the map, and the propositions that the
thesis unit of the gist expresses. -/
def thesisProps (walk : Walk) : List String :=
  let reading := walk.frame.reading
  let ofGist := ((reading.gist.bind (·.thesis)).bind fun id =>
    (reading.units.find? (·.id == id)).map (·.props)).getD []
  reading.map.thesis.toList ++ ofGist

/-- The claims of the author with no ground, in the order of the text: each proposition that
the author asserts on the word of the author only, with the first unit that asserts it. No
commitment of the author to such a proposition has another ground than this word or a
supposition. -/
def bareClaims (walk : Walk) : List (String × TextUnit) :=
  let own := walk.last.commits.filter fun commit => commit.holder == .author && commit.polarity
  let isBare (prop : String) : Bool :=
    (own.filter (·.prop == prop)).all fun commit =>
      commit.ground == .bare || commit.ground == .supposed
  let asserted := own.filterMap fun commit =>
    match walk.steps.find? (·.1.id == commit.unit) with
    | some (unit, _) =>
      if commit.ground == .bare && unit.force == .assert then some (commit.prop, unit) else none
    | none => none
  asserted.filter fun (prop, unit) =>
    isBare prop && (asserted.find? (·.1 == prop)).any (·.2.id == unit.id)

end Walk

/-- The findings of `READ-CLAIM-BARE`: a claim with no ground, for a profile that does not
accept a claim on the word of the author. -/
def bareFindings (walk : Walk) : List Finding :=
  if walk.frame.profile.acceptsBare then [] else
    let steps := walk.frame.reading.map.steps
    walk.bareClaims.map fun (prop, unit) =>
      let role :=
        if walk.thesisProps.contains prop then some " The claim is the thesis."
        else (steps.find? (·.prems.contains prop)).map fun step =>
          s!" The claim is a premise of the step {step.id}."
      walk.fault "READ-CLAIM-BARE" (if role.isSome then .warn else .note) (some unit.place)
        (s!"The author asserts {propText walk.frame prop} and gives no ground for it, and " ++
         s!"the profile {walk.frame.profile.name} does not accept a claim on the word of the " ++
         s!"author.{role.getD ""}")
        [("prop", .text prop)]

/-- The findings of `READ-ORPHAN`: a claim with no ground that is in no step of the map and
is not the thesis. -/
def orphanFindings (walk : Walk) : List Finding :=
  let steps := walk.frame.reading.map.steps
  walk.bareClaims.filterMap fun (prop, unit) =>
    if walk.thesisProps.contains prop ||
        steps.any (fun step => step.concl == prop || step.prems.contains prop) then none
    else
      some <| walk.fault "READ-ORPHAN" .note (some unit.place)
        (s!"The claim {propText walk.frame prop} supports nothing in the map, nothing " ++
         "supports it, and it is not the thesis.")
        [("prop", .text prop)]

/-- The findings of `READ-THESIS-NONE`: the reader gave a gist or a map, and neither names a
thesis. A reading with no gist and no map says nothing about the thesis. -/
def thesisFindings (walk : Walk) : List Finding :=
  let reading := walk.frame.reading
  let isNamed := (reading.gist.bind (·.thesis)).isSome || reading.map.thesis.isSome
  if isNamed || (reading.gist.isNone && reading.map.isEmpty) then []
  else
    [walk.fault "READ-THESIS-NONE" .warn none
      "The reader named no thesis of the text: the gist and the map of the reading have none."]

/-- The findings of the checks of the claims. -/
def claimFindings (walk : Walk) : List Finding :=
  bareFindings walk ++ orphanFindings walk ++ thesisFindings walk

end Baroco.State
