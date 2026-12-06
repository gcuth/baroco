import Baroco.Read.Unit
import Baroco.State.RState

/-!
# Reader-state transitions

`stepUnit` computes a reader's state after one more unit, and `trace` computes the state after
every unit of a reading, in text order. Both are total and compute only the state; every
coherence check works by reading the trace.

What a unit does to the state:

* **Suppositions.** The open suppositions at a unit are the supposition that opened its
  context, the supposition that opened that unit's context, and so on outwards. A unit with
  the force `suppose` opens one more.
* **Commitments.** A unit commits its holder to every proposition it expresses. A denial is a
  commitment with polarity `false`. Questions, directions, promises, recalls, metatext and
  asides commit nobody. A reported view commits its holder; it also commits the author if the
  author endorses it, and commits the author to its denial if the author rejects it.
* **Grounds.** The ground of a holder's commitment is the first of these that applies: a
  supposition (the unit supposes, or sits in the context of a supposition); a definition (the
  unit defines or stipulates); a step of the map with at least one premise that concludes the
  proposition; background (the holder is people in general); an example (a connective relates
  a unit by `instance` to a unit that expresses the proposition, so the first is an example
  of the second); and, failing all of these, the holder's word (`bare`). A step with no
  premises is a position, not an argument, so it is not a ground. A denial rests on a
  supposition or on its holder's word. The author's commitment from a reported view rests on
  a supposition if there is one; otherwise it rests on the source (`sourced`) if the author
  endorses the view, and on the author's word (`bare`) if the author rejects it.
* **Terms.** A term counts as defined from the unit that the reader names as its definition
  in answer to a `TERM` obligation.
* **Chains.** A chain is introduced by the first unit that contains one of its mentions.
* **Questions and promises.** A real question is open from its unit until the unit that
  answers it, and a promise is open from its unit until the unit that delivers it. A
  rhetorical question, and a promise delivered outside the paragraphs of the document, are
  never open. The unit of an obligation is the innermost unit that contains its first word.
  If no unit contains that word, it is the first unit in the same paragraph that starts
  after it, because a reader can leave a word such as `But` out of the unit of a question.
* **Objections.** A step whose conclusion is expressed by a unit of some holder other than
  the author is an opponent's position. An attack by such a step on a step of the author is
  an objection: it is against the conclusion of the author's step or, for an attack that
  undermines, against the premise it names. The author replies by attacking the objecting
  step or by conceding its conclusion.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Oblig
open Baroco.Read

/-- Input to the reader-state transitions. It holds no profile, because the state after a
unit is the same for every profile: a profile says which grounds a reader accepts, not what
the text does. -/
structure Frame where
  /-- The reading. -/
  reading : Reading
  /-- Obligations of the document. -/
  obligations : List Obligation
  /-- Paragraphs of the document, in text order. -/
  order : List ParaId
  deriving Repr

namespace Frame

/-- Whether unit `first` comes before unit `second` in text order: by paragraph, then by first
word, then longer unit first, then by id. A unit outside the paragraphs of the document comes
after every unit inside them. -/
def isBefore (frame : Frame) (first second : TextUnit) : Bool :=
  let rank (unit : TextUnit) : Nat := (frame.order.idxOf? unit.place.para).getD frame.order.length
  let a := first.place.span
  let b := second.place.span
  rank first < rank second ||
  (rank first == rank second &&
    (a.start < b.start ||
     (a.start == b.start && (a.stop > b.stop || (a.stop == b.stop && first.id < second.id)))))

/-- Units of the reading, in text order. -/
def units (frame : Frame) : List TextUnit := sortBy frame.isBefore frame.reading.units

/-- The reading's answer to an obligation, if it gives one. -/
def answer (frame : Frame) (obligation : Obligation) : Option Body :=
  (frame.reading.answers.lookup obligation.key).bind (·.body)

/-- Units of the reading that express the proposition. -/
def expressing (frame : Frame) (prop : String) : List TextUnit :=
  frame.reading.units.filter (·.props.contains prop)

end Frame

/-- Whether a unit contains the first word of an obligation. -/
def hasWord (unit : TextUnit) (obligation : Obligation) : Bool :=
  unit.place.para == obligation.para && unit.place.span.start ≤ obligation.span.start &&
  obligation.span.start < unit.place.span.stop

/-- Open suppositions at a context, innermost first: the unit that opened the context, the
unit that opened that unit's context, and so on. `fuel` is at least the number of units. -/
private def contexts (units : List TextUnit) : Nat → Ctx → List String
  | 0, _ => []
  | _, .root => []
  | fuel + 1, .within opener =>
    opener :: ((units.find? (·.id == opener)).map fun found => contexts units fuel found.ctx).getD []

/-- Open suppositions of a context, innermost first: the unit that opened the context, the
unit that opened that unit's context, and so on. -/
def pathOf (frame : Frame) (ctx : Ctx) : List String :=
  contexts frame.reading.units frame.reading.units.length ctx

/-- Open suppositions after a unit, innermost first. -/
def pathAt (frame : Frame) (unit : TextUnit) : List String :=
  (if unit.force == .suppose then [unit.id] else []) ++ pathOf frame unit.ctx

/-- Whether the proposition has an example: some connective of the reading relates a unit by
`instance` to a unit that expresses the proposition. The relation runs from the examples to
the general claim. -/
def isExemplified (frame : Frame) (prop : String) : Bool :=
  frame.reading.answers.any fun (_, answer) =>
    match answer.body with
    | some (.relation .instance _ (.unit id)) => (frame.expressing prop).any (·.id == id)
    | _ => false

/-- Ground of a unit's commitment to a proposition that it expresses. -/
def groundOf (frame : Frame) (unit : TextUnit) (prop : String) : Ground :=
  if unit.force == .suppose || unit.ctx != .root then .supposed
  else if unit.force == .define || unit.force == .stipulate then .defined
  else match (frame.reading.map.arguing prop).head? with
    | some step => .argued step.id
    | none =>
      if unit.holder == .common then .background
      else if isExemplified frame prop then .exemplified
      else .bare

/-- Commitments that a unit makes: for each proposition it expresses, the commitment of its
holder and, for a reported view, that of the author. -/
def commitsOf (frame : Frame) (unit : TextUnit) : List Commit :=
  let isSupposed := unit.force == .suppose || unit.ctx != .root
  unit.props.flatMap fun prop =>
    let own (polarity : Bool) (ground : Ground) : Commit :=
      { holder := unit.holder, prop, polarity, ground, unit := unit.id }
    let ofAuthor (polarity : Bool) (ground : Ground) : Commit :=
      { holder := .author, prop, polarity, unit := unit.id
        ground := if isSupposed then .supposed else ground }
    match unit.force with
    | .assert | .concede | .exemplify | .quote | .define | .stipulate | .suppose =>
      [own true (groundOf frame unit prop)]
    | .deny => [own false (if isSupposed then .supposed else .bare)]
    | .report =>
      own true (groundOf frame unit prop) ::
        (match unit.endorse with
         | some .yes => [ofAuthor true .sourced]
         | some .no => [ofAuthor false .bare]
         | some .neutral | some .unclear | none => [])
    | .question | .direct | .promise | .recall | .metatext | .aside => []

/-- Objections stated by a unit whose holder is not the author: every attack on a step of the
author by a step whose conclusion the unit expresses. An objection is against the conclusion
of the author's step or, for an attack that undermines, against the premise it names. -/
private def objectionsOf (frame : Frame) (unit : TextUnit) : List (String × String) :=
  if unit.holder == .author then [] else
    let map := frame.reading.map
    (map.steps.filter fun step => unit.props.contains step.concl).flatMap fun step =>
      (map.attacks.filter (·.src == step.id)).filterMap fun attack =>
        (map.step? attack.tgt).bind fun target =>
          if (frame.expressing target.concl).any (·.holder == .author) then
            some ((if attack.how == .undermine then attack.on else none).getD target.concl, unit.id)
          else none

/-- Units whose objections a unit of the author replies to: those that express the conclusion
of a step attacked by one of this unit's steps, and those that express a proposition this
unit concedes. -/
private def repliedTo (frame : Frame) (unit : TextUnit) : List String :=
  if unit.holder != .author then [] else
    let map := frame.reading.map
    let attacked := (map.steps.filter fun step => unit.props.contains step.concl).flatMap fun step =>
      (map.attacks.filter (·.src == step.id)).filterMap fun attack =>
        (map.step? attack.tgt).map (·.concl)
    let conceded := if unit.force == .concede then unit.props else []
    ((attacked ++ conceded).flatMap frame.expressing).map (·.id)

/-- The unit of an obligation, among `units` in text order: the innermost unit that contains
its first word or, if none does, the first unit in the same paragraph that starts after that
word. -/
def ownerOf (units : List TextUnit) (obligation : Obligation) : Option TextUnit :=
  ((units.filter (hasWord · obligation)).getLast?).orElse fun _ =>
    units.find? fun unit =>
      unit.place.para == obligation.para && obligation.span.start < unit.place.span.start

/-- Computes the reader's state after `unit` from the state before it. `own` holds the
obligations whose unit is `unit` (see `ownerOf`). -/
def stepUnit (frame : Frame) (state : RState) (unit : TextUnit) (own : List Obligation) :
    RState :=
  let isDone (id : String) : Bool :=
    frame.reading.units.any fun other => other.id == id && frame.isBefore other unit
  let defines := frame.obligations.filterMap fun obligation =>
    match frame.answer obligation with
    | some (.defined id) => if id == unit.id then obligation.origin.termKey else none
    | _ => none
  let introduces := (frame.reading.chains.filter fun chain =>
    chain.mentions.any fun mention =>
      mention.para == unit.place.para && unit.place.span.start ≤ mention.span.start &&
      mention.span.start < unit.place.span.stop).map (·.id)
  let asks := own.filterMap fun obligation =>
    match frame.answer obligation with
    | some (.question answer) => if answer.any isDone then none else some obligation.id
    | _ => none
  let answers := frame.obligations.filterMap fun obligation =>
    match frame.answer obligation with
    | some (.question (some id)) => if id == unit.id then some obligation.id else none
    | _ => none
  let promises := own.filterMap fun obligation =>
    match frame.answer obligation with
    | some (.promise _ .missing) => some obligation.id
    | some (.promise _ (.unit id)) => if isDone id then none else some obligation.id
    | _ => none
  let delivers := frame.obligations.filterMap fun obligation =>
    match frame.answer obligation with
    | some (.promise _ (.unit id)) => if id == unit.id then some obligation.id else none
    | _ => none
  let replied := repliedTo frame unit
  let add (known new : List String) : List String := known ++ new.filter (!known.contains ·)
  let stated := (objectionsOf frame unit).eraseDups.filter (!state.objections.contains ·)
  { defined := add state.defined defines.eraseDups
    chains := add state.chains introduces
    commits := state.commits ++ commitsOf frame unit
    path := pathAt frame unit
    questions := (add state.questions asks).filter (!answers.contains ·)
    promises := (add state.promises promises).filter (!delivers.contains ·)
    objections := (state.objections ++ stated).filter (!replied.contains ·.2) }

/-- Reader state after each unit of the reading, in text order, as pairs of unit id and the
state after that unit. -/
def trace (frame : Frame) : List (String × RState) :=
  let units := frame.units
  let owners := frame.obligations.map fun obligation =>
    (obligation, (ownerOf units obligation).map (·.id))
  (units.foldl (init := (({} : RState), ([] : List (String × RState)))) fun (state, done) unit =>
    let next := stepUnit frame state unit ((owners.filter (·.2 == some unit.id)).map (·.1))
    (next, done ++ [(unit.id, next)])).2

end Baroco.State
