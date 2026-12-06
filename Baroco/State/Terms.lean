import Baroco.Circle
import Baroco.Oblig.Gen
import Baroco.Read.Comparison
import Baroco.State.Walk

/-!
# Technical-term checks

A technical term is a word with the register `technical` in the lexicon. A `TERM` obligation
sits at the first use of each term, and at every use of a term with senses. A reading answers
it with the unit that defines the term, with a sense, or by saying that the text takes the
term as known.

The checks:

* `READ-TERM-UNDEF`, an error: the text uses a term that the profile's reader does not know,
  and no unit defines it.
* `READ-TERM-LATE`, a warning: the text uses such a term, and a unit defines it only after
  this use.
* `READ-TERM-CIRC`, an error: definitions form a cycle. A definition uses a term if the words
  of its unit contain the term.
* `READ-TERM-REDEF`, a warning: two units define the same term differently.

The first two checks look at one use of each term: the first use whose answer is a
definition, a sense, or that the term is known. A term is defined at a use if the reader's
state at the words of the use contains it. A defining unit is in time if it starts at or before
the first word of the use; a unit that starts later is late, even in the same sentence. A
reader who knows a term needs no definition, so these two checks report nothing for a
background term of the profile.

A finding rests on the reading. It also rests on a syntax annotation if the check used
something that only the annotation provides: the obligation of a use or a definition that the
unannotated document does not raise or, for a cycle, the lemmas of a definition's words.

A definition is compared by its gloss: the glosses of the propositions that its unit
expresses, or the keys of the unit's words if it expresses none.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report

namespace Walk

/-- `TERM` obligations of the document, each with the key of its term. -/
private def termObligations (walk : Walk) : List (String × Obligation) :=
  walk.frame.obligations.filterMap fun obligation =>
    obligation.origin.termKey.map (·, obligation)

/-- Obligations of a term that the reading answers with a definition, each with the id of the
defining unit. -/
private def defining (walk : Walk) (term : String) : List (Obligation × String) :=
  (termObligations walk).filterMap fun (key, obligation) =>
    match walk.frame.answer obligation with
    | some (.defined id) => if key == term then some (obligation, id) else none
    | _ => none

/-- Units that define a term, in text order: every unit that the reading names as the term's
definition in answer to one of its obligations. -/
def definitions (walk : Walk) (term : String) : List TextUnit :=
  let named := (defining walk term).map (·.2)
  (walk.steps.map (·.1)).filter fun unit => named.contains unit.id

/-- Readers of the syntax annotations that some definitions rest on: the annotations behind
the obligations of `terms` whose answers name one of `units`. -/
private def definers (walk : Walk) (terms : List String) (units : List TextUnit) :
    List String :=
  walk.annotators <| (terms.flatMap (defining walk)).filterMap fun (obligation, id) =>
    if units.any (·.id == id) then some obligation else none

/-- The use of each term that the first two checks look at: the first obligation of the term
that the reading answers with a definition, a sense, or that the term is known. Terms are in
the order of these uses. -/
def uses (walk : Walk) : List (String × Obligation) :=
  let answered := (termObligations walk).filter fun (_, obligation) =>
    match walk.frame.answer obligation with
    | some (.defined _) | some .background | some (.sense _) => true
    | _ => false
  answered.filter fun (term, obligation) =>
    (answered.find? (·.1 == term)).any (·.2.id == obligation.id)

end Walk

/-- Findings of `READ-TERM-UNDEF` and `READ-TERM-LATE`: a term that the profile's reader does
not know and that the text has not defined by its first use. -/
def useFindings (walk : Walk) : List Finding :=
  walk.uses.filterMap fun (term, obligation) =>
    let place : Place := ⟨obligation.para, obligation.span⟩
    if walk.profile.knows term || (walk.stateAt place).defined.contains term then none
    else match walk.definitions term with
      | unit :: _ =>
        some <| walk.fault "READ-TERM-LATE" .warn (some place)
          (s!"The text uses the term \"{term}\" here, and it defines the term later, in the " ++
           s!"unit {unit.id}: {placeText walk.doc.blocks unit.place}.")
          [("term", .text term), ("unit", .text unit.id)]
          (walk.annotators [obligation] ++ walk.definers [term] [unit]).eraseDups
      | [] =>
        some <| walk.fault "READ-TERM-UNDEF" .error (some place)
          (s!"The text uses the term \"{term}\" and does not define it, and the term is not " ++
           s!"in the background of the profile {walk.profile.name}.")
          [("term", .text term)] (walk.annotators [obligation])

/-- Terms that the text defines, in the order of their first definitions, each with the terms
its definitions use: the technical terms in the words of its defining units, excluding the
term itself and any term that the text does not define. -/
private def definedTerms (walk : Walk) : List (String × List String) :=
  let terms := (walk.frame.obligations.filterMap (·.origin.termKey)).eraseDups.filter
    fun term => !(walk.definitions term).isEmpty
  let inOrder := walk.steps.flatMap fun (unit, _) =>
    terms.filter fun term => (walk.definitions term).head?.any (·.id == unit.id)
  inOrder.map fun term =>
    (term, ((walk.definitions term).flatMap fun unit => termsOf walk.doc unit.place).eraseDups.filter
      fun used => used != term && terms.contains used)

/-- Findings of `READ-TERM-CIRC`: one for each set of terms whose definitions lead to each
other (see `circles`), at the first definition of the first term in the set. -/
def circleFindings (walk : Walk) : List Finding :=
  (circles (definedTerms walk)).filterMap fun circle =>
    (circle.head?.bind fun term => (walk.definitions term).head?).map fun unit =>
      let units := circle.flatMap walk.definitions
      walk.fault "READ-TERM-CIRC" .error (some unit.place)
        (s!"The definitions of the terms {quoted circle} form a circle: the definition of " ++
         "each term uses another term of the circle.")
        [("terms", .texts circle)]
        (walk.definers circle units ++
          units.filterMap fun found => walk.doc.readerOf found.place.para).eraseDups

/-- Gloss of a unit's definition: the glosses of the propositions it expresses, or the keys of
its words if it expresses no proposition of the map. -/
private def glossOf (walk : Walk) (unit : TextUnit) : List String :=
  match unit.props.filterMap fun prop => (walk.frame.reading.map.prop? prop).map (·.gloss) with
  | [] =>
    ((walk.doc.paras.find? (·.block.id == unit.place.para)).map fun para =>
      (para.words.filter fun word =>
        unit.place.span.start ≤ word.index && word.index < unit.place.span.stop).map
        (·.key)).getD []
  | glosses => glosses

/-- Findings of `READ-TERM-REDEF`: a unit that defines a term again, with a gloss that differs
from that of the term's first definition. -/
def redefFindings (walk : Walk) : List Finding :=
  (definedTerms walk).flatMap fun (term, _) =>
    match walk.definitions term with
    | first :: rest =>
      rest.filterMap fun unit =>
        if glossOf walk unit == glossOf walk first then none else
          some <| walk.fault "READ-TERM-REDEF" .warn (some unit.place)
            (s!"The unit {unit.id} defines the term \"{term}\" again, and its definition is " ++
             s!"not that of the unit {first.id}: {placeText walk.doc.blocks first.place}.")
            [("term", .text term), ("first", .text first.id), ("second", .text unit.id)]
            (walk.definers [term] [first, unit])
    | [] => []

/-- Findings of all technical-term checks. -/
def termFindings (walk : Walk) : List Finding :=
  useFindings walk ++ circleFindings walk ++ redefFindings walk

end Baroco.State
