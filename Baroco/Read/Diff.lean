import Baroco.Read.Reading
import Baroco.Read.Unit

/-!
# The comparison of the answers of two readings

Two readers answer the same obligations. The comparison says where their
answers agree (the specification, section 9.4):

* `REF`: the two answers give the same type that names no words (`expletive`
  or `generic`), or the words that the two answers depend on share one word
  at least. For a chain, these words are the mention of the chain that is
  nearest before the word of the obligation, or nearest after it for a
  cataphoric reference. For a bound word they are the antecedent, and for a
  word that points at the discourse they are that part of the discourse.
* `CONN`: the two answers give the same relation.
* `ATTR`: the two answers give the same holder and the same endorsement, and
  the words that the two extents share are 0.8 of the longer extent at least.
* `QUEST`: the two answers give the same type: an open question, or a
  rhetorical one.
* `SCOPE`: the two answers give the same order of the same items.
* `MODAL`: the two answers give the same kind of modality.

A reason for no answer agrees with the same reason, and it does not agree with
an answer. The specification gives no rule for the kinds `STANCE`, `PROM`,
`BACK`, `QUANT`, `NEGC` and `TERM`: their answers are not compared.

An obligation is contested if the two answers do not agree, or if one of them
has a live alternative: a reader who names a second reading that a careful
reader could take says that the text is open at this place.

The rate of agreement of a kind is the number of obligations with answers
that agree, of the obligations that the two readers answer.

The structure of two readings has rules too:

* units: two units align if they share one half of the longer unit at least.
  Aligned units agree if they have the same force and the same holder. The
  comparison is for the paragraphs that the two readers read. Two readers can
  cut a sentence into units in different ways, so a unit with no aligned unit
  is counted, and it is no disagreement.
* thesis: the two thesis units align, or the two readers can name no thesis.
-/

namespace Baroco.Source

/-- The number of words that two spans share. -/
def Span.shared (first second : Span) : Nat :=
  min first.stop second.stop - max first.start second.start

/-- The number of words of a span. -/
def Span.size (span : Span) : Nat := span.stop - span.start

/-- Do two places share a word? -/
def Place.sharesWord (first second : Place) : Bool :=
  first.para == second.para && first.span.overlaps second.span

/-- Do two places of one paragraph share `numerator / denominator` of the longer one at
least? A place with no word shares nothing. -/
def Place.sharesPart (numerator denominator : Nat) (first second : Place) : Bool :=
  let longer := max first.span.size second.span.size
  first.para == second.para && longer > 0 &&
    first.span.shared second.span * denominator ≥ longer * numerator

end Baroco.Source

namespace Baroco.Read

open Baroco.Source
open Baroco.Oblig

/-- What an answer to an obligation of the kind `REF` says about its word, for a
comparison. -/
inductive RefView where
  /-- The words that the word depends on: an antecedent, a part of the discourse, or the
  nearest mention of a chain. -/
  | words (place : Place)
  /-- A chain with no mention on the side of the word where the antecedent is: the text gives
  no antecedent. -/
  | nothing
  /-- The word refers to nothing. -/
  | expletive
  /-- The word refers to no one thing. -/
  | generic
  deriving DecidableEq, Repr

/-- Do two views of one word agree: the same type that names no words, or words that share
one word at least? -/
def RefView.agrees : RefView → RefView → Bool
  | .words first, .words second => first.sharesWord second
  | .nothing, .nothing | .expletive, .expletive | .generic, .generic => true
  | _, _ => false

/-- The mention of a chain that is nearest to a word: the last mention that starts before
the word, or the first mention that starts after it for a cataphoric reference. `order` has
the paragraphs of the document in text order. -/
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

/-- The view of the body of an answer to an obligation of the kind `REF` at the word `word`.
A body of another kind, and a body that names a chain that the reading does not have, have
no view. -/
def refView (order : List ParaId) (reading : Reading) (word : Place) : Body → Option RefView
  | .reference (.chain id) cataphoric =>
    (reading.chains.find? (·.id == id)).map fun chain =>
      match nearestMention order chain.mentions word cataphoric with
      | some place => .words place
      | none => .nothing
  | .reference (.bound ante) _ => some (.words ante)
  | .reference (.discourse range) _ => some (.words range)
  | .reference .expletive _ => some .expletive
  | .reference .generic _ => some .generic
  | _ => none

/-- The relation that the body of an answer to an obligation of the kind `CONN` gives, by
its name. -/
def relationOf : Body → Option String
  | .inference .. => some Link.inference.name
  | .relation link .. => some link.name
  | .unrelated => some Link.unrelated.name
  | _ => none

/-- The type of the body of an answer to an obligation of the kind `QUEST`, by its name. -/
def questionType : Body → Option String
  | .question _ => some "open"
  | .rhetorical _ => some "rhetorical"
  | _ => none

/-- The share of the longer extent that two extents of one attribution have in common, for
agreement: 0.8 of it. -/
def extentShare : Nat × Nat := (4, 5)

/-- The parts in which the bodies of two answers to one obligation differ, by name. There is
no result for a kind with no rule of agreement, or for a body of another kind than the
obligation. `first` and `second` are the readings of the two bodies. -/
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
  | .unit | .stance | .prom | .back | .quant | .negc | .term => none

/-- Has the kind a rule of agreement for its answers? -/
def hasRule : Kind → Bool
  | .ref | .conn | .attr | .quest | .scope | .modal => true
  | .unit | .stance | .prom | .back | .quant | .negc | .term => false

/-- The parts in which two answers to one obligation differ, by name: no part if the answers
agree. A reason for no answer agrees with the same reason only. There is no result for a kind
with no rule of agreement. -/
def answerDifferences (order : List ParaId) (first second : Reading) (obligation : Obligation)
    (a b : Answer) : Option (List String) :=
  if !hasRule obligation.kind then none
  else match a, b with
    | .na one, .na other => some (if one == other then [] else ["reason"])
    | .na _, .given .. | .given .., .na _ => some ["answer"]
    | .given one _, .given other _ => bodyDifferences order first second obligation one other

/-- Has an answer a live alternative? -/
def Answer.hasLiveAlt (answer : Answer) : Bool := answer.alternatives.any (·.status == .live)

/-- The answers of two readers to one obligation, and how they compare. -/
structure Compared where
  /-- The obligation. -/
  obligation : Obligation
  /-- The answer of the first reader, if it has one. -/
  first : Option Answer
  /-- The answer of the second reader, if it has one. -/
  second : Option Answer
  /-- The parts in which the two answers differ: no part if they agree. There is no result
  if a reader has no answer, or if the kind has no rule of agreement. -/
  differ : Option (List String)
  deriving DecidableEq, Repr

namespace Compared

/-- Do the two readers answer the obligation, with answers that a rule compares? -/
def isCompared (compared : Compared) : Bool := compared.differ.isSome

/-- Do the two answers agree? -/
def agrees (compared : Compared) : Bool := compared.differ == some []

/-- Has an answer a live alternative? -/
def isOpen (compared : Compared) : Bool :=
  (compared.first.any (·.hasLiveAlt)) || (compared.second.any (·.hasLiveAlt))

/-- Is the obligation contested: do the answers differ, or has one of them a live
alternative? -/
def isContested (compared : Compared) : Bool :=
  (compared.isCompared && !compared.agrees) || compared.isOpen

end Compared

/-- The answers of two readings to the obligations `obligations`, each with the comparison:
one item for each obligation that one of the readings answers at least, in the order of the
obligations. `order` has the paragraphs of the document in text order. -/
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

/-- The agreement of two readers for the obligations of one kind. -/
structure Rate where
  /-- The kind. -/
  kind : Kind
  /-- The number of obligations that the two readers answer. -/
  both : Nat
  /-- The number of them with answers that agree. -/
  agreed : Nat
  deriving DecidableEq, Repr

/-- The agreement of two readers for each kind with a rule of agreement, in the order of the
kinds. -/
def rates (compared : List Compared) : List Rate :=
  (Kind.all.filter hasRule).map fun kind =>
    let ofKind := compared.filter fun item => item.obligation.kind == kind && item.isCompared
    { kind, both := ofKind.length, agreed := (ofKind.filter (·.agrees)).length }

/-! ## Units -/

/-- The share of the longer of two places that aligned places have in common: one half. -/
def unitShare : Nat × Nat := (1, 2)

/-- Do two places align: do they share one half of the longer one at least? -/
def aligns (first second : Place) : Bool := first.sharesPart unitShare.1 unitShare.2 second

/-- The unit that aligns best with a place: of the units that align with it, the one that
shares the most words with it, and the first of them in the order of the list. -/
def bestAligned (place : Place) (units : List TextUnit) : Option TextUnit :=
  (units.filter fun unit => aligns place unit.place).foldl (init := none) fun best unit =>
    match best with
    | some found =>
      if unit.place.span.shared place.span > found.place.span.shared place.span then some unit
      else some found
    | none => some unit

/-- Two aligned units of two readings. -/
structure UnitPair where
  /-- The unit of the first reading. -/
  first : TextUnit
  /-- The unit of the second reading. -/
  second : TextUnit
  deriving DecidableEq, Repr

/-- The parts in which the two units of a pair differ, by name: `force`, `holder`. -/
def UnitPair.differ (pair : UnitPair) : List String :=
  (if pair.first.force == pair.second.force then [] else ["force"]) ++
  (if pair.first.holder == pair.second.holder then [] else ["holder"])

/-- The comparison of the units of two readings. -/
structure UnitDiff where
  /-- The pairs of aligned units, in the order of the units of the first reading. -/
  pairs : List UnitPair
  /-- The units of the first reading with no aligned unit of the second one. -/
  firstOnly : List TextUnit
  /-- The units of the second reading with no aligned unit of the first one. -/
  secondOnly : List TextUnit
  deriving DecidableEq, Repr

/-- The comparison of the units of two readings, for the paragraphs that the two readers
read. Each unit of a reading is in a pair with the unit of the other reading that aligns best
with it, if one aligns with it. -/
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

/-! ## The thesis -/

/-- What a reading says about the thesis of the text: the words of the unit that states it,
or no words if the reader can name no thesis. A reading with no gist says nothing. -/
def Reading.thesisPlace (reading : Reading) : Option (Option Place) :=
  reading.gist.map fun gist =>
    gist.thesis.bind fun id => (reading.units.find? (·.id == id)).map (·.place)

/-- Do two sides agree about the thesis: do the two places align, or do the two sides name
no thesis? -/
def thesisAgrees : Option Place → Option Place → Bool
  | some first, some second => aligns first second
  | none, none => true
  | _, _ => false

end Baroco.Read
