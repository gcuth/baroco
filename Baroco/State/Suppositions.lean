import Baroco.Read.Comparison
import Baroco.State.Render
import Baroco.State.Walk

/-!
# Supposition checks

A unit with the force `suppose` opens a context. What the text says inside that context holds
only under the supposition. The text puts the supposition to use when a step outside the
context draws a conclusion from something inside it: the conditional that the supposition
supports, or the denial of the supposition. The checks:

* `READ-SUPP-OPEN`, a warning: no step outside a supposition draws a conclusion from it, or
  the supposition is still open at the end of the text.
* `READ-SUPP-LEAK`, an error: outside a supposition, the author asserts a proposition that the
  text has only inside it.

A proposition is inside a supposition if the supposition's own unit expresses it, if a unit
in its context expresses it, or if a step in its context concludes it. A context nested in
the context of a supposition is inside the supposition too.

A reading that gives no propositions to the units of a supposition says nothing about what
the supposition supports. Such a supposition is reported only if it is still open at the end
of the text.

A proposition that a step with at least one premise concludes outside the supposition has a
ground there, and so does a proposition with an example. The author may assert such a
proposition outside the supposition.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Read
open Baroco.Report

namespace Walk

/-- Units with the force `suppose`, in text order. -/
def suppositions (walk : Walk) : List TextUnit :=
  (walk.steps.map (·.1)).filter (·.force == .suppose)

/-- Whether a unit is inside a supposition: it is the supposition's own unit, or a unit in its
context. -/
def holdsIn (walk : Walk) (supposition : TextUnit) (unit : TextUnit) : Bool :=
  (pathAt walk.frame unit).contains supposition.id

/-- Whether a step is in the context of a supposition. -/
def drawnIn (walk : Walk) (supposition : TextUnit) (step : Arg.Step) : Bool :=
  (pathOf walk.frame step.ctx).contains supposition.id

/-- Propositions that the text has inside a supposition: those of its own unit and of the
units in its context, and the conclusions of the steps in its context. -/
def inside (walk : Walk) (supposition : TextUnit) : List String :=
  (((walk.steps.map (·.1)).filter (walk.holdsIn supposition)).flatMap (·.props) ++
    ((walk.frame.reading.map.steps.filter (walk.drawnIn supposition)).map (·.concl))).eraseDups

end Walk

/-- Findings of `READ-SUPP-OPEN`: a supposition that is still open at the end of the text, or
from which no step outside its context draws a conclusion. -/
def undischargedFindings (walk : Walk) : List Finding :=
  walk.suppositions.filterMap fun supposition =>
    let inside := walk.inside supposition
    let isUsed := walk.frame.reading.map.steps.any fun step =>
      !walk.drawnIn supposition step && step.prems.any inside.contains
    let fault (reason : String) : Option Finding :=
      some <| walk.fault "READ-SUPP-OPEN" .warn (some supposition.place)
        s!"The text supposes this, and {reason}." [("unit", .text supposition.id)]
    if walk.last.path.contains supposition.id then
      fault "the supposition is open at the end of the text"
    else if inside.isEmpty || isUsed then none
    else fault "no step outside the supposition draws a conclusion from it"

/-- Findings of `READ-SUPP-LEAK`: a unit of the author, after a supposition and outside it,
that asserts a proposition the text has only inside the supposition. There is one finding per
supposition and proposition, at the first such unit. -/
def leakFindings (walk : Walk) : List Finding :=
  walk.suppositions.flatMap fun supposition =>
    let hasGround (prop : String) : Bool :=
      isExemplified walk.frame prop || walk.frame.reading.map.steps.any fun step =>
        step.concl == prop && !step.prems.isEmpty && !walk.drawnIn supposition step
    let outside := (walk.steps.map (·.1)).filter fun unit =>
      unit.force == .assert && unit.holder == .author && !walk.holdsIn supposition unit &&
        walk.frame.isBefore supposition unit
    (walk.inside supposition).filterMap fun prop =>
      if hasGround prop then none else
        (outside.find? (·.props.contains prop)).map fun unit =>
          walk.fault "READ-SUPP-LEAK" .error (some unit.place)
            (s!"The author asserts {propText walk.frame prop} here, outside the supposition " ++
             s!"of the unit {supposition.id}, and the text has it only inside that " ++
             s!"supposition: {placeText walk.doc.blocks supposition.place}.")
            [("unit", .text supposition.id), ("prop", .text prop)]

/-- Findings of all supposition checks. -/
def suppositionFindings (walk : Walk) : List Finding :=
  undischargedFindings walk ++ leakFindings walk

end Baroco.State
