import Baroco.Oblig.Gen
import Baroco.Read.Comparison
import Baroco.State.Walk

/-!
# The checks of the technical terms

A technical term is a word with the register `technical` in the lexicon. An
obligation of the kind `TERM` is at the first use of a term, and at each use
of a term with senses. A reading answers it with the unit that defines the
term, with a sense, or with the fact that the text takes the term as known.

The checks (the specification, section 10.2):

* `READ-TERM-UNDEF`, an error: the text uses a term that the reader of the
  profile does not know, and no unit defines it.
* `READ-TERM-LATE`, a warning: the text uses such a term, and a unit defines
  it after this use.
* `READ-TERM-CIRC`, an error: definitions form a circle. A definition uses a
  term if the words of its unit have the term.
* `READ-TERM-REDEF`, a warning: two units define one term, and their
  definitions are not the same.

The first two checks read one use of each term: the first use with an answer
that is a definition, a sense or the fact that the term is known. A term is
defined at a use if the state of the reader at the words of the use has the
term. A unit that defines a term in the sentence of its first use is in time.
A reader who knows a term needs no definition: these two checks give nothing
for a background term of the profile.

A finding rests on the reading. It rests on a syntax annotation too if the
check read what only the annotation gives: the obligation of a use or of a
definition that the document with no annotation does not raise, or, for a
circle, the lemmas of the words of a definition.

The forms of logic come with a later milestone. Until then, the definition
of a unit is its gloss: the glosses of the propositions that the unit
expresses, or the words of the unit if it expresses none.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report

namespace Walk

/-- The obligations of the kind `TERM` of the document, each with the key of its term. -/
private def termObligations (walk : Walk) : List (String × Obligation) :=
  walk.frame.obligations.filterMap fun obligation =>
    obligation.origin.termKey.map (·, obligation)

/-- The obligations of a term that the reading answers with a definition, each with the id
of the unit of the answer. -/
private def defining (walk : Walk) (term : String) : List (Obligation × String) :=
  (termObligations walk).filterMap fun (key, obligation) =>
    match walk.frame.answer obligation with
    | some (.defined id) => if key == term then some (obligation, id) else none
    | _ => none

/-- The units that define a term, in the order of the text: each unit that the reading
names as the definition of the term, in the answer to one of its obligations. -/
def definitions (walk : Walk) (term : String) : List TextUnit :=
  let named := (defining walk term).map (·.2)
  (walk.steps.map (·.1)).filter fun unit => named.contains unit.id

/-- The readers of the syntax annotations that the definitions of some terms rest on: the
obligations whose answers name the units `units` rest on them. -/
private def definers (walk : Walk) (terms : List String) (units : List TextUnit) :
    List String :=
  walk.annotators <| (terms.flatMap (defining walk)).filterMap fun (obligation, id) =>
    if units.any (·.id == id) then some obligation else none

/-- The use of each term that the first two checks read: the first obligation of the term
that the reading answers with a definition, with a sense, or with the fact that the term is
known. The terms are in the order of these uses. -/
def uses (walk : Walk) : List (String × Obligation) :=
  let answered := (termObligations walk).filter fun (_, obligation) =>
    match walk.frame.answer obligation with
    | some (.defined _) | some .background | some (.sense _) => true
    | _ => false
  answered.filter fun (term, obligation) =>
    (answered.find? (·.1 == term)).any (·.2.id == obligation.id)

end Walk

/-- The findings of `READ-TERM-UNDEF` and `READ-TERM-LATE`: a term that the reader of the
profile does not know, and that the text has not defined at its first use. -/
def useFindings (walk : Walk) : List Finding :=
  walk.uses.filterMap fun (term, obligation) =>
    let place : Place := ⟨obligation.para, obligation.span⟩
    if walk.frame.profile.knows term || (walk.stateAt place).defined.contains term then none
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
           s!"in the background of the profile {walk.frame.profile.name}.")
          [("term", .text term)] (walk.annotators [obligation])

/-- The terms that the text defines, in the order of their first definitions, each with the
terms that its definitions use: the technical terms in the words of its defining units,
without the term itself and without a term that the text does not define. -/
private def definedTerms (walk : Walk) : List (String × List String) :=
  let terms := (walk.frame.obligations.filterMap (·.origin.termKey)).eraseDups.filter
    fun term => !(walk.definitions term).isEmpty
  let inOrder := walk.steps.flatMap fun (unit, _) =>
    terms.filter fun term => (walk.definitions term).head?.any (·.id == unit.id)
  inOrder.map fun term =>
    (term, ((walk.definitions term).flatMap fun unit => termsOf walk.doc unit.place).eraseDups.filter
      fun used => used != term && terms.contains used)

/-- The terms that the terms `found` lead to along the uses of the definitions, with these
terms. `fuel` is not smaller than the number of the terms. -/
private def reach (uses : List (String × List String)) : Nat → List String → List String
  | 0, found => found
  | fuel + 1, found =>
    let next := ((found.flatMap fun term => (uses.lookup term).getD []).filter
      (!found.contains ·)).eraseDups
    if next.isEmpty then found else reach uses fuel (found ++ next)

/-- Some terms in a message: `"a" and "b"`, or `"a", "b" and "c"`. -/
private def named (terms : List String) : String :=
  match (terms.map fun term => s!"\"{term}\"").reverse with
  | [] => ""
  | [only] => only
  | last :: before => s!"{", ".intercalate before.reverse} and {last}"

/-- The findings of `READ-TERM-CIRC`: one for each set of terms whose definitions lead to
each other, at the first of these definitions. -/
def circleFindings (walk : Walk) : List Finding :=
  let uses := definedTerms walk
  let reached (term : String) : List String :=
    reach uses uses.length ((uses.lookup term).getD [])
  uses.filterMap fun (term, _) =>
    let circle := (uses.map (·.1)).filter fun other =>
      (reached term).contains other && (reached other).contains term
    match (walk.definitions term).head? with
    | some unit =>
      if circle.head? != some term then none else
        let units := circle.flatMap walk.definitions
        some <| walk.fault "READ-TERM-CIRC" .error (some unit.place)
          (s!"The definitions of the terms {named circle} form a circle: the definition of " ++
           "each term uses another term of the circle.")
          [("terms", .texts circle)]
          (walk.definers circle units ++
            units.filterMap fun found => walk.doc.readerOf found.place.para).eraseDups
    | none => none

/-- The gloss of the definition of a unit: the glosses of the propositions that the unit
expresses, or the keys of its words if it expresses no proposition of the map. -/
private def glossOf (walk : Walk) (unit : TextUnit) : List String :=
  match unit.props.filterMap fun prop => (walk.frame.reading.map.prop? prop).map (·.gloss) with
  | [] =>
    ((walk.doc.paras.find? (·.block.id == unit.place.para)).map fun para =>
      (para.words.filter fun word =>
        unit.place.span.start ≤ word.index && word.index < unit.place.span.stop).map
        (·.key)).getD []
  | glosses => glosses

/-- The findings of `READ-TERM-REDEF`: a unit that defines a term again, with another gloss
than the first definition of the term. -/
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

/-- The findings of the checks of the technical terms. -/
def termFindings (walk : Walk) : List Finding :=
  useFindings walk ++ circleFindings walk ++ redefFindings walk

end Baroco.State
