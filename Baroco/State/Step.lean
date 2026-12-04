import Baroco.Read.Unit
import Baroco.State.RState

/-!
# The steps of the state of a reader

`stepUnit` gives the state of a reader after one more unit, and `trace` gives
the state after each unit of a reading, in the order of the text (the
specification, section 10.1). The two functions are total, and they give the
state only: each check of the coherence of a text reads the trace.

What a unit does to the state:

* **Suppositions.** The open suppositions at a unit are the supposition of
  its context, the supposition of the context of that unit, and so on. A unit
  with the force `suppose` opens one more.
* **Commitments.** A unit commits its holder to each proposition that it
  expresses. A denial is a commitment with the polarity `false`. A question, a
  direction, a promise, a recall, words about the text and an aside commit
  nobody. A reported view commits its holder; it commits the author too if
  the author endorses it, and it commits the author to its denial if the
  author does not endorse it.
* **Grounds.** The ground of a commitment is the first of these that is the
  case: a supposition (the unit supposes, or it is in the context of a
  supposition); a definition (the unit defines or stipulates); a step of the
  map with a premise that concludes the proposition; a source (the author
  endorses a reported view); background (people in general hold it); an
  example (a connective has the relation `instance` from a unit to a unit of
  the proposition: the first is an example of the second); and if none is
  the case, the word of the holder (`bare`). A step with no premise is a
  position and no argument, so it is no ground. A denial rests on a
  supposition or on the word of its holder.
* **Terms.** A term is defined from the unit that the reader names as its
  definition, in the answer to an obligation of the kind `TERM`.
* **Chains.** A chain is introduced by the first unit that has one of its
  mentions.
* **Questions and promises.** A real question is open from its unit to the
  unit that answers it, and a promise is open from its unit to the unit that
  delivers it. A rhetorical question and a promise that the text keeps in
  another place are never open. The unit of an obligation is the innermost
  unit that has its first word. If no unit has this word, it is the first
  unit that starts after the word in the same paragraph: a reader can leave
  a word such as `But` out of the unit of a question.
* **Objections.** A step whose conclusion a unit of another holder than the
  author expresses is a position of an opponent. An attack of such a step on
  a step of the author is an objection: it is against the conclusion of that
  step, or against the premise that an attack that undermines names. The
  author replies with an attack on the step of the objection, or with a
  concession of its conclusion.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Oblig
open Baroco.Read

/-- What the steps of the state of a reader read. The state after a unit is the same for
each profile: a profile says which grounds a reader accepts, and not what the text does. -/
structure Frame where
  /-- The reading. -/
  reading : Reading
  /-- The obligations of the document. -/
  obligations : List Obligation
  /-- The paragraphs of the document, in the order of the text. -/
  order : List ParaId
  deriving Repr

namespace Frame

/-- Is the unit `first` before the unit `second` in the order of the text: by the paragraph,
then by the first word, then the longer unit, then by the id? A unit of no paragraph of the
document is after each other unit. -/
def isBefore (frame : Frame) (first second : TextUnit) : Bool :=
  let rank (unit : TextUnit) : Nat := (frame.order.idxOf? unit.place.para).getD frame.order.length
  let a := first.place.span
  let b := second.place.span
  rank first < rank second ||
  (rank first == rank second &&
    (a.start < b.start ||
     (a.start == b.start && (a.stop > b.stop || (a.stop == b.stop && first.id < second.id)))))

/-- The units of the reading, in the order of the text. -/
def units (frame : Frame) : List TextUnit := sortBy frame.isBefore frame.reading.units

/-- The answer of the reading to an obligation, if the reading gives one. -/
def answer (frame : Frame) (obligation : Obligation) : Option Body :=
  (frame.reading.answers.lookup obligation.key).bind (·.body)

/-- The units of the reading that express the proposition `prop`. -/
def expressing (frame : Frame) (prop : String) : List TextUnit :=
  frame.reading.units.filter (·.props.contains prop)

end Frame

/-- Has a unit the first word of an obligation? -/
def hasWord (unit : TextUnit) (obligation : Obligation) : Bool :=
  unit.place.para == obligation.para && unit.place.span.start ≤ obligation.span.start &&
  obligation.span.start < unit.place.span.stop

/-- The suppositions that are open at a context, the innermost first: the supposition of the
context, the supposition of the context of that unit, and so on. `fuel` is not smaller than
the number of units. -/
private def contexts (units : List TextUnit) : Nat → Ctx → List String
  | 0, _ => []
  | _, .root => []
  | fuel + 1, .within opener =>
    opener :: ((units.find? (·.id == opener)).map fun found => contexts units fuel found.ctx).getD []

/-- The suppositions of a context, the innermost first: the supposition that opened the
context, the supposition of the context of that unit, and so on. -/
def pathOf (frame : Frame) (ctx : Ctx) : List String :=
  contexts frame.reading.units frame.reading.units.length ctx

/-- The suppositions that are open after a unit, the innermost first. -/
def pathAt (frame : Frame) (unit : TextUnit) : List String :=
  (if unit.force == .suppose then [unit.id] else []) ++ pathOf frame unit.ctx

/-- Has the proposition an example: has a connective of the reading the relation `instance`
to a unit that expresses the proposition? The relation goes from the examples to the general
claim. -/
def isExemplified (frame : Frame) (prop : String) : Bool :=
  frame.reading.answers.any fun (_, answer) =>
    match answer.body with
    | some (.relation .instance _ (.unit id)) => (frame.expressing prop).any (·.id == id)
    | _ => false

/-- The ground of the commitment of a unit to a proposition that it expresses. -/
def groundOf (frame : Frame) (unit : TextUnit) (prop : String) : Ground :=
  if unit.force == .suppose || unit.ctx != .root then .supposed
  else if unit.force == .define || unit.force == .stipulate then .defined
  else match (frame.reading.map.arguing prop).head? with
    | some step => .argued step.id
    | none =>
      if unit.holder == .common then .background
      else if isExemplified frame prop then .exemplified
      else .bare

/-- The commitments that a unit makes: for each proposition that it expresses, the
commitment of its holder and, for a reported view, that of the author. -/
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

/-- The objections that a unit of another holder than the author states: for each step whose
conclusion it expresses, each attack of this step on a step of the author. An objection is
against the conclusion of the step of the author, or against the premise that an attack that
undermines names. -/
private def objectionsOf (frame : Frame) (unit : TextUnit) : List (String × String) :=
  if unit.holder == .author then [] else
    let map := frame.reading.map
    (map.steps.filter fun step => unit.props.contains step.concl).flatMap fun step =>
      (map.attacks.filter (·.src == step.id)).filterMap fun attack =>
        (map.step? attack.tgt).bind fun target =>
          if (frame.expressing target.concl).any (·.holder == .author) then
            some ((if attack.how == .undermine then attack.on else none).getD target.concl, unit.id)
          else none

/-- The units whose objections a unit of the author replies to: the units that express the
conclusion of a step that a step of this unit attacks, and the units that express a
proposition that this unit concedes. -/
private def repliedTo (frame : Frame) (unit : TextUnit) : List String :=
  if unit.holder != .author then [] else
    let map := frame.reading.map
    let attacked := (map.steps.filter fun step => unit.props.contains step.concl).flatMap fun step =>
      (map.attacks.filter (·.src == step.id)).filterMap fun attack =>
        (map.step? attack.tgt).map (·.concl)
    let conceded := if unit.force == .concede then unit.props else []
    ((attacked ++ conceded).flatMap frame.expressing).map (·.id)

/-- The unit of an obligation among the units `units`, which are in the order of the text:
the innermost unit that has its first word or, if no unit has this word, the first unit that
starts after the word in the same paragraph. -/
def ownerOf (units : List TextUnit) (obligation : Obligation) : Option TextUnit :=
  ((units.filter (hasWord · obligation)).getLast?).orElse fun _ =>
    units.find? fun unit =>
      unit.place.para == obligation.para && obligation.span.start < unit.place.span.start

/-- The state of a reader after the unit `unit`, from the state `state` before it. `own` has
the obligations of the unit (`ownerOf`). -/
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

/-- The state of a reader after each unit of the reading, in the order of the text: the id
of the unit and the state after it. -/
def trace (frame : Frame) : List (String × RState) :=
  let units := frame.units
  let owners := frame.obligations.map fun obligation =>
    (obligation, (ownerOf units obligation).map (·.id))
  (units.foldl (init := (({} : RState), ([] : List (String × RState)))) fun (state, done) unit =>
    let next := stepUnit frame state unit ((owners.filter (·.2 == some unit.id)).map (·.1))
    (next, done ++ [(unit.id, next)])).2

end Baroco.State
