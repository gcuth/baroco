import Baroco.Read.Reading
import Baroco.Read.Unit

/-!
# Comparing two readings

Two readers answer the same obligations. The comparison reports where their
answers agree, by kind:

* `REF`: both answers give the same type that names no words (`expletive` or
  `generic`), or the words both answers depend on share at least one word.
  For a chain, those words are the chain's nearest mention before the
  obligation's word, or nearest after it for a cataphoric reference. For a
  bound word they are the antecedent, and for a word that points at the
  discourse they are that stretch of discourse.
* `CONN`: both answers give the same relation.
* `ATTR`: both answers give the same holder and endorsement, and the extents
  share at least 0.8 of the longer extent.
* `QUEST`: both answers give the same type: an open question or a rhetorical
  one.
* `SCOPE`: both answers give the same order of the same items.
* `MODAL`: both answers give the same kind of modality.

A reason for no answer agrees only with the same reason, never with an
answer. The kinds `STANCE`, `PROM`, `BACK`, `QUANT`, `NEGC`, `TERM`, `DEF`,
`CMP`, `EX`, `QUOTE`, `CITE` and `RANGE` have no agreement rule, so their
answers are not compared.

An obligation is contested if the answers disagree or either has a live
alternative: a reader who names a second reading that a careful reader could
take is saying that the text is open at that place.

The agreement rate for a kind is the number of obligations with agreeing
answers out of those that both readers answer.

The structure of the readings is compared too:

* Units: two units align if they share at least half of the longer one.
  Aligned units agree if they have the same force and holder. Only the
  paragraphs that both readers cover are compared. Readers can cut a sentence
  into units in different ways, so a unit with no aligned partner is counted
  but is not a disagreement.
* Steps: units express propositions, so the conclusion and premises of a step
  sit at the words of units. Two steps from different readers pair up if a
  unit of one conclusion aligns with a unit of the other. A pair agrees if
  their premise sets match the same way: every premise of each step has a
  unit that aligns with a unit of some premise of the other. A premise that no
  unit expresses is not in the text, so it aligns with nothing. A step with no
  partner is left out of the comparison.
* Thesis: both thesis units align, or neither reader can name a thesis.
-/

namespace Baroco.Source

/-- Number of words two spans share. -/
def Span.shared (first second : Span) : Nat :=
  min first.stop second.stop - max first.start second.start

/-- Number of words in a span. -/
def Span.size (span : Span) : Nat := span.stop - span.start

/-- Whether two places share a word. -/
def Place.sharesWord (first second : Place) : Bool :=
  first.para == second.para && first.span.overlaps second.span

/-- Whether two places in the same paragraph share at least `numerator / denominator` of the
longer one. An empty place shares nothing. -/
def Place.sharesPart (numerator denominator : Nat) (first second : Place) : Bool :=
  let longer := max first.span.size second.span.size
  first.para == second.para && longer > 0 &&
    first.span.shared second.span * denominator ≥ longer * numerator

end Baroco.Source

namespace Baroco.Read

open Baroco.Source
open Baroco.Oblig

/-- What an answer to a `REF` obligation says about its word, reduced to what a comparison
needs. -/
inductive RefView where
  /-- The words the word depends on: an antecedent, a stretch of discourse, or the nearest
  mention of a chain. -/
  | words (place : Place)
  /-- A chain with no mention on the antecedent's side of the word, so the text gives no
  antecedent. -/
  | nothing
  /-- The word refers to nothing. -/
  | expletive
  /-- The word refers to no single thing. -/
  | generic
  deriving DecidableEq, Repr

/-- Whether two views of one word agree: the same type that names no words, or words that
share at least one word. -/
def RefView.agrees : RefView → RefView → Bool
  | .words first, .words second => first.sharesWord second
  | .nothing, .nothing | .expletive, .expletive | .generic, .generic => true
  | _, _ => false

/-- The chain mention nearest to a word: the last mention that starts before the word, or,
for a cataphoric reference, the first that starts after it. `order` lists the document's
paragraphs in text order. -/
def nearestMention (order : List ParaId) (mentions : List Place) (word : Place)
    (cataphoric : Bool) : Option Place :=
  let isNearer (candidate best : Place) : Bool :=
    if cataphoric then candidate.startsBefore order best else best.startsBefore order candidate
  let onSide := mentions.filter fun mention =>
    if cataphoric then word.startsBefore order mention else mention.startsBefore order word
  onSide.foldl (init := none) fun best mention =>
    match best with
    | some found => if isNearer mention found then some mention else some found
    | none => some mention

/-- The view of the body of an answer to the `REF` obligation at `word`. A body of another
kind, or one that names a chain the reading lacks, has no view. -/
def refView (order : List ParaId) (reading : Reading) (word : Place) : Body → Option RefView
  | .reference (.chain id) cataphoric =>
    (reading.chains.find? (·.id == id)).map fun chain =>
      match nearestMention order chain.mentions word cataphoric with
      | some place => .words place
      | none => .nothing
  | .reference (.bound ante) _ => some (.words ante)
  | .reference (.discourse words) _ => some (.words words)
  | .reference .expletive _ => some .expletive
  | .reference .generic _ => some .generic
  | _ => none

/-- Name of the relation that the body of a `CONN` answer gives. -/
def relationOf : Body → Option String
  | .inference .. => some Link.inference.name
  | .relation link .. => some link.name
  | .unrelated => some Link.unrelated.name
  | _ => none

/-- Name of the question type that the body of a `QUEST` answer gives. -/
def questionType : Body → Option String
  | .question _ => some "open"
  | .rhetorical _ => some "rhetorical"
  | _ => none

/-- The share of the longer extent that two attribution extents must have in common to
agree: 0.8. -/
def extentShare : Nat × Nat := (4, 5)

/-- Names of the parts in which the bodies of two answers to one obligation differ. Returns
`none` for a kind with no agreement rule, or for a body that does not match the obligation's
kind. `first` and `second` are the readings the bodies come from. -/
def bodyDifferences (order : List ParaId) (first second : Reading) (obligation : Obligation)
    (a b : Body) : Option (List String) :=
  let word : Place := ⟨obligation.para, ⟨obligation.span.start, obligation.span.start + 1⟩⟩
  let part (same : Bool) (name : String) : List String := if same then [] else [name]
  match obligation.kind with
  | .ref =>
    match refView order first word a, refView order second word b with
    | some one, some other => some (part (one.agrees other) "referent")
    | _, _ => none
  | .conn =>
    match relationOf a, relationOf b with
    | some one, some other => some (part (one == other) "relation")
    | _, _ => none
  | .quest =>
    match questionType a, questionType b with
    | some one, some other => some (part (one == other) "type")
    | _, _ => none
  | .attr =>
    match a, b with
    | .attribution holder extent endorse, .attribution holder' extent' endorse' =>
      some (part (holder == holder') "holder" ++ part (endorse == endorse') "endorse" ++
        part (extent.sharesPart extentShare.1 extentShare.2 extent') "extent")
    | _, _ => none
  | .scope =>
    match a, b with
    | .order left, .order right => some (part (left == right) "order")
    | _, _ => none
  | .modal =>
    match a, b with
    | .modality left, .modality right => some (part (left == right) "modality")
    | _, _ => none
  | .unit | .stance | .prom | .back | .quant | .negc | .term | .definite | .cmp | .ex
  | .quote | .cite | .range => none

/-- Whether answers of this kind have an agreement rule. -/
def hasRule : Kind → Bool
  | .ref | .conn | .attr | .quest | .scope | .modal => true
  | .unit | .stance | .prom | .back | .quant | .negc | .term | .definite | .cmp | .ex
  | .quote | .cite | .range => false

/-- Names of the parts in which two answers to one obligation differ; empty if they agree. A
reason for no answer agrees only with the same reason. Returns `none` for a kind with no
agreement rule. -/
def answerDifferences (order : List ParaId) (first second : Reading) (obligation : Obligation)
    (a b : Answer) : Option (List String) :=
  if !hasRule obligation.kind then none
  else match a, b with
    | .na one, .na other => some (if one == other then [] else ["reason"])
    | .na _, .given .. | .given .., .na _ => some ["answer"]
    | .given one _, .given other _ => bodyDifferences order first second obligation one other

/-- Whether an answer has a live alternative. -/
def Answer.hasLiveAlt (answer : Answer) : Bool := answer.alternatives.any (·.status == .live)

/-- Two readers' answers to one obligation, and how they compare. -/
structure Compared where
  /-- The obligation. -/
  obligation : Obligation
  /-- The first reader's answer, if any. -/
  first : Option Answer
  /-- The second reader's answer, if any. -/
  second : Option Answer
  /-- Names of the parts in which the answers differ; empty if they agree. `none` if either
  reader has no answer, or if the kind has no agreement rule. -/
  differ : Option (List String)
  deriving DecidableEq, Repr

namespace Compared

/-- Whether both readers answer the obligation and a rule compares their answers. -/
def isCompared (compared : Compared) : Bool := compared.differ.isSome

/-- Whether the answers agree. -/
def agrees (compared : Compared) : Bool := compared.differ == some []

/-- Whether either answer has a live alternative. -/
def isOpen (compared : Compared) : Bool :=
  (compared.first.any (·.hasLiveAlt)) || (compared.second.any (·.hasLiveAlt))

/-- Whether the obligation is contested: the answers differ, or either has a live
alternative. -/
def isContested (compared : Compared) : Bool :=
  (compared.isCompared && !compared.agrees) || compared.isOpen

end Compared

/-- Compares two readings' answers to `obligations`: one item for every obligation that at
least one reading answers, in the order of `obligations`. `order` lists the document's
paragraphs in text order. -/
def compareAnswers (order : List ParaId) (obligations : List Obligation)
    (first second : Reading) : List Compared :=
  obligations.filterMap fun obligation =>
    let a := first.answers.lookup obligation.key
    let b := second.answers.lookup obligation.key
    if a.isNone && b.isNone then none
    else some {
      obligation, first := a, second := b
      differ := match a, b with
        | some one, some other => answerDifferences order first second obligation one other
        | _, _ => none }

/-- How far two readers agree on the obligations of one kind. -/
structure Rate where
  /-- The kind. -/
  kind : Kind
  /-- Number of obligations of the kind that both readers answer. -/
  both : Nat
  /-- How many of those have agreeing answers. -/
  agreed : Nat
  deriving DecidableEq, Repr

/-- Agreement rates of two readers for every kind with an agreement rule, in kind order. -/
def rates (compared : List Compared) : List Rate :=
  (Kind.all.filter hasRule).map fun kind =>
    let ofKind := compared.filter fun item => item.obligation.kind == kind && item.isCompared
    { kind, both := ofKind.length, agreed := (ofKind.filter (·.agrees)).length }

/-! ## Units -/

/-- The share of the longer of two places that aligned places must have in common: one
half. -/
def unitShare : Nat × Nat := (1, 2)

/-- Whether two places align: they share at least half of the longer one. -/
def aligns (first second : Place) : Bool := first.sharesPart unitShare.1 unitShare.2 second

/-- The unit that aligns best with a place: among the units that align with it, the one that
shares the most words with it, taking the earliest in the list on a tie. -/
def bestAligned (place : Place) (units : List TextUnit) : Option TextUnit :=
  (units.filter fun unit => aligns place unit.place).foldl (init := none) fun best unit =>
    match best with
    | some found =>
      if unit.place.span.shared place.span > found.place.span.shared place.span then some unit
      else some found
    | none => some unit

/-- Two aligned units, one from each reading. -/
structure UnitPair where
  /-- The unit from the first reading. -/
  first : TextUnit
  /-- The unit from the second reading. -/
  second : TextUnit
  deriving DecidableEq, Repr

/-- Names of the parts in which the units of a pair differ: `force`, `holder`. -/
def UnitPair.differ (pair : UnitPair) : List String :=
  (if pair.first.force == pair.second.force then [] else ["force"]) ++
  (if pair.first.holder == pair.second.holder then [] else ["holder"])

/-- The comparison of the units of two readings. -/
structure UnitDiff where
  /-- Pairs of aligned units: first the pairs found from the first reading, in its unit order,
  then the other pairs found from the second reading, in its unit order. -/
  pairs : List UnitPair
  /-- Units of the first reading that align with no unit of the second. -/
  firstOnly : List TextUnit
  /-- Units of the second reading that align with no unit of the first. -/
  secondOnly : List TextUnit
  deriving DecidableEq, Repr

/-- Compares the units of two readings within the paragraphs that both cover. Each unit is
paired with the unit of the other reading that aligns best with it, if any does. -/
def compareUnits (first second : Reading) : UnitDiff :=
  let common := first.scope.filter second.scope.contains
  let mine := first.units.filter fun unit => common.contains unit.place.para
  let theirs := second.units.filter fun unit => common.contains unit.place.para
  let fromFirst : List UnitPair := mine.filterMap fun unit =>
    (bestAligned unit.place theirs).map fun partner => { first := unit, second := partner }
  let fromSecond : List UnitPair := theirs.filterMap fun unit =>
    (bestAligned unit.place mine).map fun partner => { first := partner, second := unit }
  { pairs := fromFirst ++ fromSecond.filter (!fromFirst.contains ·)
    firstOnly := mine.filter fun unit => (bestAligned unit.place theirs).isNone
    secondOnly := theirs.filter fun unit => (bestAligned unit.place mine).isNone }

/-! ## Steps -/

/-- Units of a reading that express the proposition `prop`. -/
def Reading.expressing (reading : Reading) (prop : String) : List TextUnit :=
  reading.units.filter (·.props.contains prop)

/-- Whether a proposition of the first reading aligns with one of the second: some unit that
expresses one aligns with some unit that expresses the other. A proposition that no unit
expresses aligns with nothing. -/
def propsAlign (first second : Reading) (mine theirs : String) : Bool :=
  (first.expressing mine).any fun unit =>
    (second.expressing theirs).any fun other => aligns unit.place other.place

/-- Whether a step of the first reading and a step of the second have matching premise sets,
judged by the units that express them: every premise of each step aligns with some premise
of the other. -/
def premisesAgree (first second : Reading) (mine theirs : Arg.Step) : Bool :=
  mine.prems.all (fun prem => theirs.prems.any (propsAlign first second prem ·)) &&
  theirs.prems.all (fun prem => mine.prems.any (propsAlign first second · prem))

/-- Two steps, one from each reading, whose conclusions align. -/
structure StepPair where
  /-- The step from the first reading. -/
  first : Arg.Step
  /-- The step from the second reading. -/
  second : Arg.Step
  deriving DecidableEq, Repr

/-- The partner of a step among `others`, the steps of the other reading: of the steps whose
conclusion aligns with its own (`sameConcl`), the first with matching premises
(`samePrems`), or else simply the first. -/
private def partner (sameConcl samePrems : Arg.Step → Bool) (others : List Arg.Step) :
    Option Arg.Step :=
  let candidates := others.filter sameConcl
  candidates.find? samePrems <|> candidates.head?

/-- Compares the steps of two readings: each step is paired with its partner among the other
reading's steps, if it has one. Pairs found from the first reading come first. -/
def compareSteps (first second : Reading) : List StepPair :=
  let sameConcl (mine theirs : Arg.Step) : Bool :=
    propsAlign first second mine.concl theirs.concl
  let fromFirst : List StepPair := first.map.steps.filterMap fun step =>
    (partner (sameConcl step) (premisesAgree first second step) second.map.steps).map
      fun other => { first := step, second := other }
  let fromSecond : List StepPair := second.map.steps.filterMap fun step =>
    (partner (sameConcl · step) (premisesAgree first second · step) first.map.steps).map
      fun other => { first := other, second := step }
  fromFirst ++ fromSecond.filter (!fromFirst.contains ·)

/-! ## Thesis -/

/-- What a reading says about the text's thesis: the words of the unit that states it, or
`some none` if the reader can name no thesis. A reading with no gist says nothing (`none`). -/
def Reading.thesisPlace (reading : Reading) : Option (Option Place) :=
  reading.gist.map fun gist =>
    gist.thesis.bind fun id => (reading.units.find? (·.id == id)).map (·.place)

/-- Whether two sides agree about the thesis: both places align, or neither side names a
thesis. -/
def thesisAgrees : Option Place → Option Place → Bool
  | some first, some second => aligns first second
  | none, none => true
  | _, _ => false

end Baroco.Read
