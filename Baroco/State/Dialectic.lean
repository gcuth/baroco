import Baroco.State.Render
import Baroco.State.Walk

/-!
# Dialectic checks

A text presents the views of other holders and answers them. The checks:

* `READ-OBJ-OPEN`, a warning: an objection with no reply. An objection is an attack by an
  opponent's step on a step of the author. The author replies by attacking the objecting step
  or by conceding its conclusion (`Baroco.State.Step`). The check looks at the objections
  still in the state at the end of the text.
* `READ-ATTR-UNCLEAR`, a warning: a unit that reports another holder's view, where the reader
  cannot tell whether the author holds that view.
* `READ-COMMIT-CLASH`, an error: the logic refutes the author's commitments that have a form,
  or the author is committed to both a proposition and its denial. A commitment under a
  supposition is not a commitment outright, so it takes no part in this check.

A reported view whose extent readers dispute is reported by the comparisons (`DIFF-ATTR`),
not here.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Read
open Baroco.Report

/-- Findings of `READ-OBJ-OPEN`: every objection still open at the end of the text, at the
unit that states it. -/
def objectionFindings (walk : Walk) : List Finding :=
  walk.last.objections.map fun (prop, stated) =>
    let unit := walk.frame.reading.units.find? (·.id == stated)
    walk.fault "READ-OBJ-OPEN" .warn (unit.map (·.place))
      (s!"The unit {stated} states an objection to {propText walk.frame prop}, and the author " ++
       "gives no reply to it.")
      [("unit", .text stated), ("prop", .text prop)]

/-- Findings of `READ-ATTR-UNCLEAR`: a unit with the force `report` whose answer to whether the
author holds the view is `unclear`. -/
def unclearFindings (walk : Walk) : List Finding :=
  (walk.steps.map (·.1)).filterMap fun unit =>
    if unit.force == .report && unit.endorse == some .unclear then
      some <| walk.fault "READ-ATTR-UNCLEAR" .warn (some unit.place)
        (s!"The text gives a view of {unit.holder.name} here, and the reader cannot tell if " ++
         "the author holds this view.")
        [("unit", .text unit.id)]
    else none

/-- The `READ-COMMIT-CLASH` finding for commitments of the author that the logic refutes: no
situation makes all of their forms true. It is placed at the last unit that makes one of these
commitments. For commitments with a modal form, the message lists the frame conditions that
the result assumes. -/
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

/-- Findings of `READ-COMMIT-CLASH`: a proposition that the author both asserts and denies,
outside any supposition. There is one finding per proposition, at whichever comes later of
the first unit that asserts it and the first unit that denies it. A reading with no such
proposition gets a single finding if the logic refutes the author's commitments that have a
form (`Walk.clash`). -/
def clashFindings (walk : Walk) : List Finding :=
  let own := walk.last.commits.filter fun commit =>
    commit.holder == .author && commit.ground != .supposed
  let props := ((own.filter (·.polarity)).map (·.prop)).eraseDups
  let plain := clashesOf walk own props
  if plain.isEmpty then (walk.clash.map (refutedFinding walk own)).toList else plain
where
  /-- Findings for the propositions that the author both asserts and denies. -/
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

/-- Findings of all dialectic checks. -/
def dialecticFindings (walk : Walk) : List Finding :=
  objectionFindings walk ++ unclearFindings walk ++ clashFindings walk

end Baroco.State
