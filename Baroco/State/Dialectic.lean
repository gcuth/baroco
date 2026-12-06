import Baroco.State.Render
import Baroco.State.Walk

/-!
# The checks of the dialectic

A text gives views of other holders, and it answers them. The checks (the
specification, section 10.2):

* `READ-OBJ-OPEN`, a warning: an objection with no reply. An objection is an
  attack of a step of an opponent on a step of the author. The author
  replies with an attack on the step of the objection, or with a concession
  of its conclusion (`Baroco.State.Step`). The check reads the objections of
  the state at the end of the text.
* `READ-ATTR-UNCLEAR`, a warning: a unit that gives the view of another
  holder, where the reader cannot tell if the author holds this view.
* `READ-COMMIT-CLASH`, an error: the logic refutes the commitments of the
  author that have a form, or the author is committed to a proposition
  and to its denial. A commitment under a supposition is no commitment
  outright, so it takes no part in this check.

The specification gives a second case to the second check: an extent that
readers contest. This case is a finding of the comparisons (`DIFF-ATTR`).
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Read
open Baroco.Report

/-- The findings of `READ-OBJ-OPEN`: each objection that is open at the end of the text, at
the unit that states it. -/
def objectionFindings (walk : Walk) : List Finding :=
  walk.last.objections.map fun (prop, stated) =>
    let unit := walk.frame.reading.units.find? (·.id == stated)
    walk.fault "READ-OBJ-OPEN" .warn (unit.map (·.place))
      (s!"The unit {stated} states an objection to {propText walk.frame prop}, and the author " ++
       "gives no reply to it.")
      [("unit", .text stated), ("prop", .text prop)]

/-- The findings of `READ-ATTR-UNCLEAR`: a unit with the force `report` whose answer to the
question "does the author hold the view?" is `unclear`. -/
def unclearFindings (walk : Walk) : List Finding :=
  (walk.steps.map (·.1)).filterMap fun unit =>
    if unit.force == .report && unit.endorse == some .unclear then
      some <| walk.fault "READ-ATTR-UNCLEAR" .warn (some unit.place)
        (s!"The text gives a view of {unit.holder.name} here, and the reader cannot tell if " ++
         "the author holds this view.")
        [("unit", .text unit.id)]
    else none

/-- The finding of `READ-COMMIT-CLASH` for commitments of the author that the logic refutes:
no situation makes each of their forms true. The finding is at the last unit that makes one
of these commitments. For commitments with a modal form, the message has the frame conditions
that the answer assumes. -/
private def refutedFinding (walk : Walk) (own : List Commit) (clash : Clash) : Finding :=
  let made := own.filter fun commit => clash.claims.contains (commit.prop, commit.polarity)
  let last := ((walk.steps.map (·.1)).filter fun unit => made.any (·.unit == unit.id)).getLast?
  let asserted := (clash.claims.filter (·.2)).map (·.1)
  let denied := (clash.claims.filter (!·.2)).map (·.1)
  let said (verb : String) (props : List String) : List String :=
    if props.isEmpty then [] else [s!"{verb} {joined (props.map (propText walk.frame))}"]
  walk.fault "READ-COMMIT-CLASH" .error (last.map (·.place))
    ("The forms of the commitments of the author are inconsistent: no situation makes each " ++
     s!"of them true. The author {", and ".intercalate (said "asserts" asserted ++
       said "denies" denied)}." ++
     (match clash.frames.map fun (name, frame) => s!"{frame} for the modality {name}" with
      | [] => ""
      | [only] => s!" The answer assumes the frame condition {only}."
      | more => s!" The answer assumes these frame conditions: {joined more}."))
    ([("props", .texts asserted), ("denied", .texts denied), ("by", .text clash.how)] ++
     (if clash.frames.isEmpty then [] else
       [("frames", .texts (clash.frames.map fun (name, frame) => s!"{name} {frame}"))]))

/-- The findings of `READ-COMMIT-CLASH`: a proposition that the author takes to be so and to
be not so, each outside a supposition. There is one finding for a proposition, at the later
one of the first unit that asserts it and the first unit that denies it. A reading with no
such proposition has one finding if the logic refutes the commitments of the author that
have a form (`Walk.clash`). -/
def clashFindings (walk : Walk) : List Finding :=
  let own := walk.last.commits.filter fun commit =>
    commit.holder == .author && commit.ground != .supposed
  let props := ((own.filter (·.polarity)).map (·.prop)).eraseDups
  let plain := clashesOf walk own props
  if plain.isEmpty then (walk.clash.map (refutedFinding walk own)).toList else plain
where
  /-- The findings for a proposition and its denial. -/
  clashesOf (walk : Walk) (own : List Commit) (props : List String) : List Finding :=
    props.filterMap fun prop =>
      match own.find? (fun commit => commit.prop == prop && commit.polarity),
            own.find? (fun commit => commit.prop == prop && !commit.polarity) with
      | some asserts, some denies =>
        let later := ((walk.steps.map (·.1)).filter fun unit =>
          unit.id == asserts.unit || unit.id == denies.unit).getLast?
        some <| walk.fault "READ-COMMIT-CLASH" .error (later.map (·.place))
          (s!"The author is committed to {propText walk.frame prop} and to its denial: the " ++
           s!"unit {asserts.unit} asserts it, and the unit {denies.unit} denies it.")
          [("prop", .text prop), ("asserts", .text asserts.unit), ("denies", .text denies.unit)]
      | _, _ => none

/-- The findings of the checks of the dialectic. -/
def dialecticFindings (walk : Walk) : List Finding :=
  objectionFindings walk ++ unclearFindings walk ++ clashFindings walk

end Baroco.State
