import Baroco.Sort
import Baroco.Style.Rule

/-!
# Unit detectors

Four rules find a pattern in what the units of a text do: a point the text makes again and
again, a signpost at every turn, a point the text grants and then drops, and a run of
analogies. Only a reader can say what a unit does, so the detectors in this module read a
reader's view (`Doc.readBy`): the force of each unit, the propositions it expresses, and the
steps of the argument map. They return no hits for a document without a reading.

Units are read in text order: paragraph by paragraph, and by first word within a paragraph.

* `STY-C03`, point restated. More than three units assert the same proposition outside the
  first and last paragraphs of the document. An introduction and a conclusion state the
  point of a text, so their units do not count. The hits are the units after the third.
* `STY-C04`, signposting at every level. A unit with the force `meta` says something about
  the text. Every such unit is a hit, and the rule's budget permits some of them. A
  paragraph that both previews what the text does later (a unit with the force `promise`)
  and recaps what it said (a unit with the force `recall`) is a hit that the budget does not
  count.
* `STY-C05`, concession dismissed. The author grants a point (a unit with the force
  `concede`), the next unit asserts something, and no step of the map replies. A step
  replies if the granted point is one of its premises, if it attacks a step that has the
  point as a premise or conclusion, or if the assertion takes part in it: the text then
  reasons from the point, against what the point is held to show, or for the claim it sets
  against the point. The rule needs a map with at least one step, and both units must
  express a proposition; with less, a reading does not show that the text gives no reply.
* `STY-C06`, stacked analogies. Three or more consecutive units of one paragraph have the
  force `exemplify`, and each expresses a premise of a step with the scheme `analogy`.

A reading also refines the word rules about what the author asserts (`asserted`): the
estimative rules `STY-E01` and `STY-E04`. For a reader, a hit of such a rule stays only if
the unit of its first word is an assertion by the author. The word `might` in a view that
the text reports, in a question or in a supposition is not the author's estimate.
-/

namespace Baroco.Style

open Baroco.Source
open Baroco.Read

/-- The units of a reading in text order: paragraph by paragraph, then by first word. Units
with the same first word keep their order in the reading. -/
def unitsInOrder (doc : Doc) (reading : Reading) : List TextUnit :=
  doc.paras.flatMap fun para =>
    sortBy (fun first second => first.place.span.start < second.place.span.start)
      (reading.units.filter (·.place.para == para.block.id))

/-- The unit of some words in a reading: the shortest unit that contains their first word.
Between units of equal length, the first in the reading wins. Words outside every unit have
no unit. -/
def unitAt (reading : Reading) (place : Place) : Option TextUnit :=
  let length (unit : TextUnit) : Nat := unit.place.span.stop - unit.place.span.start
  (reading.units.filter fun unit =>
    unit.place.para == place.para && unit.place.span.start ≤ place.span.start &&
      place.span.start < unit.place.span.stop).foldl
    (fun found unit => match found with
      | some shortest => if length unit < length shortest then some unit else found
      | none => some unit)
    none

/-- Restricts a detector to what the author asserts, in a reader's view: a hit stays if the
unit of its first word has the force `assert` and the author holds it. A hit on a word
outside every unit stays too, because the reading says nothing about that word. Without a
reading, every hit stays. -/
def asserted (detect : Doc → List Hit) (doc : Doc) : List Hit :=
  match doc.reading with
  | none => detect doc
  | some reading =>
    (detect doc).filter fun hit =>
      (unitAt reading ⟨hit.para, hit.span⟩).all fun unit =>
        unit.force == .assert && unit.holder == .author

/-- A hit on the words of a unit. -/
private def hitAt (unit : TextUnit) (why : String) : Hit :=
  { para := unit.place.para, span := unit.place.span, why }

/-- For units in one paragraph, the span from the first word of the first unit to the last
word of whichever unit ends last. -/
private def spanOf (first : TextUnit) (rest : List TextUnit) : Span :=
  ⟨first.place.span.start,
   rest.foldl (fun stop unit => max stop unit.place.span.stop) first.place.span.stop⟩

/-! ## STY-C03: point restated -/

/-- Maximum number of units that can assert the same proposition outside the first and last
paragraphs without a hit. -/
def restatedLimit : Nat := 3

/-- Hits for a restated point, in a reader's view: every unit with the force `assert` after
the first `restatedLimit` units that assert the same proposition. Units in the first and
last blocks of kind `para` do not count. A unit that asserts two such propositions yields
two hits. -/
def restated (doc : Doc) : List Hit :=
  match doc.reading with
  | none => []
  | some reading =>
    let paras := (doc.paras.filter (·.block.kind == .para)).map (·.block.id)
    let ends := paras.head?.toList ++ paras.getLast?.toList
    let asserting := (unitsInOrder doc reading).filter fun unit =>
      unit.force == .assert && !ends.contains unit.place.para
    (asserting.flatMap (·.props)).eraseDups.flatMap fun prop =>
      ((asserting.filter (·.props.contains prop)).drop restatedLimit).map fun unit =>
        hitAt unit <|
          s!"more than {restatedLimit} units assert the proposition {prop} outside the first " ++
          "paragraph and the last paragraph"

/-! ## STY-C04: signposting at every level -/

/-- Reason for the hit on a unit about the text. -/
def signpost : String := "a unit about the text"

/-- Reason for the hit on a paragraph with both a preview and a recap. -/
def previewAndRecap : String :=
  "the paragraph says what the text does later, and it brings back what the text said"

/-- Hits for signposting, in a reader's view: every unit with the force `meta`, and every
paragraph with both a `promise` unit and a `recall` unit. The hit for such a paragraph spans
from the first of these units to the last, and has a severity of its own, so the rule's
budget does not count it. -/
def signposts (doc : Doc) : List Hit :=
  match doc.reading with
  | none => []
  | some reading =>
    let units := unitsInOrder doc reading
    ((units.filter (·.force == .metatext)).map (hitAt · signpost)) ++
    doc.paras.filterMap fun para =>
      let own := units.filter fun unit =>
        unit.place.para == para.block.id && (unit.force == .promise || unit.force == .recall)
      match own with
      | first :: rest =>
        if own.any (·.force == .promise) && own.any (·.force == .recall) then
          some { para := para.block.id, span := spanOf first rest, why := previewAndRecap
                 severity := some .warn }
        else none
      | [] => none

/-! ## STY-C05: concession dismissed -/

/-- Reason for the hit on a point that the text grants and then drops. -/
def noReply : String :=
  "the text grants the point and then asserts something, and no step of the map replies"

/-- Whether one of the propositions is a premise or the conclusion of the step. -/
private def takesPart (props : List String) (step : Arg.Step) : Bool :=
  props.any fun prop => step.prems.contains prop || step.concl == prop

/-- Hits for a dismissed concession, in the view of a reader whose map has at least one step:
an author's unit with the force `concede`, followed by an assertion of the author, where both
express a proposition and no step replies. A step replies if a granted proposition is one of
its premises, if it attacks a step in which such a proposition takes part, or if a
proposition of the assertion takes part in it. The hit is the unit that grants the point. -/
def dismissed (doc : Doc) : List Hit :=
  match doc.reading with
  | none => []
  | some reading =>
    let map := reading.map
    let units := unitsInOrder doc reading
    (units.zip (units.drop 1)).filterMap fun (granted, next) =>
      let replies (step : Arg.Step) : Bool :=
        granted.props.any step.prems.contains ||
        (map.attacks.any fun attack =>
          attack.src == step.id && (map.step? attack.tgt).any (takesPart granted.props)) ||
        takesPart next.props step
      if granted.force == .concede && granted.holder == .author &&
          next.force == .assert && next.holder == .author &&
          !granted.props.isEmpty && !next.props.isEmpty &&
          !map.steps.isEmpty && !map.steps.any replies
      then some (hitAt granted noReply) else none

/-! ## STY-C06: stacked analogies -/

/-- Minimum number of consecutive analogies that make a hit. -/
def analogyRun : Nat := 3

/-- Hits for stacked analogies, in a reader's view: at least `analogyRun` consecutive units of
one paragraph, each with the force `exemplify` and expressing a premise of a step with the
scheme `analogy`. The hit spans from the first of these units to the last. -/
def stackedAnalogies (doc : Doc) : List Hit :=
  match doc.reading with
  | none => []
  | some reading =>
    let premises := (reading.map.steps.filter (·.scheme == some .analogy)).flatMap (·.prems)
    let isAnalogy (unit : TextUnit) : Bool :=
      unit.force == .exemplify && unit.props.any premises.contains
    doc.paras.flatMap fun para =>
      let units := (unitsInOrder doc reading).filter (·.place.para == para.block.id)
      (units.splitBy fun first second => isAnalogy first == isAnalogy second).filterMap fun run =>
        match run with
        | first :: rest =>
          if isAnalogy first && analogyRun ≤ run.length then
            some { para := para.block.id, span := spanOf first rest
                   why := s!"{analogyRun} analogies or more in a row" }
          else none
        | [] => none

end Baroco.Style
