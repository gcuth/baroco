import Baroco.Sort
import Baroco.Style.Rule

/-!
# Detectors that read the units of a reading

Four rules of the specification, appendix A, find a pattern in what the
units of a text do: a point that the text says again and again, a signpost at
each turn, a point that the text grants and then leaves, and a row of
analogies. Only a reader can say what a unit does, so a detector of this
module reads the view of a reader (`Doc.readBy`): the force of each unit, the
propositions that it expresses, and the steps of the argument map. It gives
no hit for a document with no reading.

The units are read in the order of the text: by the paragraphs of the
document, and in a paragraph by the first word.

* `STY-C03`, point restated. More than three units assert one proposition
  outside the first paragraph and the last paragraph of the document. An
  introduction and a conclusion say the point of a text, so their units do
  not count. The hits are the units after the third one.
* `STY-C04`, signposting at every level. A unit with the force `meta` says
  something about the text. Each such unit is a hit, and the budget of the
  rule permits some of them. A paragraph that says what the text does later
  (a unit with the force `promise`) and brings back what the text said (a
  unit with the force `recall`) is a hit that the budget does not count.
* `STY-C05`, concession dismissed. The author grants a point (a unit with
  the force `concede`), and the next unit asserts something. No step of the
  map replies. A step replies if the point that the text grants is one of
  its premises, if it attacks a step that has this point as a premise or as
  its conclusion, or if the assertion takes part in it: then the text
  reasons from the point, against what the point is held to show, or for the
  claim that it puts against the point. The rule reads a map with a step,
  and two units that each express a proposition: with less, a reading does
  not say that the text gives no reply.
* `STY-C06`, stacked analogies. Three units or more in a row of one
  paragraph have the force `exemplify`, and each of them expresses a premise
  of a step with the scheme `analogy`.

A reading refines a rule of words that is about what the author asserts
(`asserted`): the rules `STY-E01` and `STY-E04` of the estimative words. For
a reader, a hit of such a rule stays only if the unit of its first word is
an assertion of the author. The word `might` in a view that the text
reports, in a question or in a supposition is no estimate of the author.
-/

namespace Baroco.Style

open Baroco.Source
open Baroco.Read

/-- The units of a reading in the order of the text of a document: by the paragraphs of the
document, and in a paragraph by the first word. Two units with one first word keep the order
of the reading. -/
def unitsInOrder (doc : Doc) (reading : Reading) : List TextUnit :=
  doc.paras.flatMap fun para =>
    sortBy (fun first second => first.place.span.start < second.place.span.start)
      (reading.units.filter (·.place.para == para.block.id))

/-- The unit of some words in a reading: the shortest unit that has the first word. Of two
such units with one length, it is the first one in the reading. Words in no unit have
none. -/
def unitAt (reading : Reading) (place : Place) : Option TextUnit :=
  let length (unit : TextUnit) : Nat := unit.place.span.stop - unit.place.span.start
  (reading.units.filter fun unit =>
    unit.place.para == place.para && unit.place.span.start ≤ place.span.start &&
      place.span.start < unit.place.span.stop).foldl
    (fun found unit => match found with
      | some shortest => if length unit < length shortest then some unit else found
      | none => some unit)
    none

/-- The hits of a detector in what the author asserts, in the view of a reader: a hit stays
if the unit of its first word has the force `assert` and the author holds it. A hit at a
word of no unit stays too, because the reading says nothing about the word. A document with
no reading keeps each hit. -/
def asserted (detect : Doc → List Hit) (doc : Doc) : List Hit :=
  match doc.reading with
  | none => detect doc
  | some reading =>
    (detect doc).filter fun hit =>
      (unitAt reading ⟨hit.para, hit.span⟩).all fun unit =>
        unit.force == .assert && unit.holder == .author

/-- The hit of a rule at the words of a unit. -/
private def hitAt (unit : TextUnit) (why : String) : Hit :=
  { para := unit.place.para, span := unit.place.span, why }

/-- The words from the first word of the first of some units of one paragraph to the last
word of the unit that ends last. -/
private def spanOf (first : TextUnit) (rest : List TextUnit) : Span :=
  ⟨first.place.span.start,
   rest.foldl (fun stop unit => max stop unit.place.span.stop) first.place.span.stop⟩

/-! ## STY-C03: point restated -/

/-- The largest number of units that assert one proposition outside the first paragraph and
the last paragraph with no hit. -/
def restatedLimit : Nat := 3

/-- The hits of a point restated, in the view of a reader: each unit with the force `assert`
after the first `restatedLimit` units that assert one proposition. The units of the first
block and of the last block of the kind `para` do not count. A unit that asserts two such
propositions is two hits. -/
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

/-- The reason of the hit of a unit about the text. -/
def signpost : String := "a unit about the text"

/-- The reason of the hit of a paragraph with a preview and a recap. -/
def previewAndRecap : String :=
  "the paragraph says what the text does later, and it brings back what the text said"

/-- The hits of signposting, in the view of a reader: each unit with the force `meta`, and
each paragraph with a unit of the force `promise` and a unit of the force `recall`. The hit
of such a paragraph has the words from the first of these units to the last one, and it has
a reaction of its own, so the budget of the rule does not count it. -/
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

/-- The reason of the hit of a point that the text grants and then leaves. -/
def noReply : String :=
  "the text grants the point and then asserts something, and no step of the map replies"

/-- Does a step have one of some propositions as a premise or as its conclusion? -/
private def takesPart (props : List String) (step : Arg.Step) : Bool :=
  props.any fun prop => step.prems.contains prop || step.concl == prop

/-- The hits of a concession dismissed, in the view of a reader whose map has a step: a unit
of the author with the force `concede`, where the next unit is an assertion of the author,
each of the two expresses a proposition, and no step replies. A step replies if a
proposition that the text grants is one of its premises, if it attacks a step in which such
a proposition takes part, or if a proposition of the assertion takes part in it. The hit is
the unit that grants the point. -/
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

/-- The smallest number of analogies in a row that is a hit. -/
def analogyRun : Nat := 3

/-- The hits of stacked analogies, in the view of a reader: `analogyRun` units or more in a
row of one paragraph, where each unit has the force `exemplify` and expresses a premise of a
step with the scheme `analogy`. The hit has the words from the first of these units to the
last one. -/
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
