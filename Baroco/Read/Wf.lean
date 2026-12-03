import Baroco.Read.Place
import Baroco.Read.Reading

/-!
# The form of a reading: the checks `READ-WF-*`

A reading names things by id, and it names words by place. These checks make
sure that each name names something (the specification, section 7.4):

* `READ-WF-ID`: each id names one chain, one unit or one item of the map;
* `READ-WF-RESOLVE`: a context, an answer and the gist name units and
  chains that the reading has. A unit, a step, an attack and the thesis name
  propositions and steps that the map has. The marker of a step names an
  obligation that the reading answers with an inference: this is one
  direction of the two-way grounding of the specification, section 8.3. A
  slot of a step is the slot of one of its premises, and a critical question
  that a step raises is a question of its scheme;
* `READ-WF-SPAN`: the words of a chain, of a unit and of an answer are words
  of a paragraph of the document;
* `READ-WF-CTX`: the context of a unit is the root, or a supposition that
  starts before the unit, so the contexts are a tree. The context of a step
  is the root or a supposition;
* `READ-WF-ATTACK`: an attack has the form of its way, after ASPIC+. An
  attack that undermines names the premise that it denies: a premise of its
  target that no step argues for. No other attack names a premise;
* `READ-WF-READER`: a reader with the independence `fresh` saw only what a
  blind packet holds.

Each finding is an error and names the reader. A reading with no finding is
well-formed: only such a reading takes part in the other checks, in a
comparison and in the view of a document for a style rule. The checks
do not read the obligations of the document. An answer to an obligation that
the document does not have is a matter of the discharge of the obligations.

A finding points at words where the fault has words: at a unit, or at the
first word of the obligation of an answer. A fault of a span has no words, so
its finding has no place.
-/

namespace Baroco.Read

open Baroco.Source
open Baroco.Report
open Baroco.Oblig

/-- A finding of a check of the form of a reading. -/
private def fault (reading : Reading) (check : String) (place : Option Place) (message : String)
    (evidence : List (String × Datum)) (repair : String) : Finding :=
  { check, severity := .error, place, message, evidence, repairs := [repair]
    readers := [reading.reader.id] }

/-- The first word of the obligation of a key, as a place. -/
private def wordOf (key : Key) : Place := ⟨key.para, ⟨key.word, key.word + 1⟩⟩

/-! ## Ids -/

/-- The findings of `READ-WF-ID`: an id that names more than one chain, unit or item of the
map. The finding points at the first unit with the id. -/
private def idFindings (sizes : List (ParaId × Nat)) (reading : Reading) : List Finding :=
  let ids := reading.ids
  (ids.filter fun id => ids.count id > 1).eraseDups.map fun id =>
    let place := (reading.units.filter (·.id == id)).findSome? fun unit => shownPlace sizes unit.place
    fault reading "READ-WF-ID" place
      (s!"The id \"{id}\" names {ids.count id} things of the reading. An id names one chain, " ++
       "one unit or one item of the map.")
      [("id", .text id), ("count", .count (ids.count id))]
      "Give each chain, each unit and each item of the map an id of its own."

/-! ## Names that name nothing -/

/-- The repair for the name of a unit that the reading does not have. -/
private def unitRepair : String := "Give the unit in the field units, or correct the id."

/-- The repair for the name of a chain that the reading does not have. -/
private def chainRepair : String := "Give the chain in the field chains, or correct the id."

/-- The repair for the name of a proposition that the map does not have. -/
private def propRepair : String :=
  "Give the proposition in the field map.props, or correct the id."

/-- The words of a step: the first word of its marker, if the text signals the step. -/
private def stepPlace (sizes : List (ParaId × Nat)) (step : Arg.Step) : Option Place :=
  step.marker.bind fun key => shownPlace sizes (wordOf key)

/-- The findings of `READ-WF-RESOLVE` for the map: a unit, a step, an attack or the thesis
that names a proposition or a step that the map does not have; a step whose context is no
unit of the reading; a step whose marker is no obligation that the reading answers with an
inference; and a step that gives a slot to a proposition that is no premise of it. -/
private def mapFindings (sizes : List (ParaId × Nat)) (reading : Reading) : List Finding :=
  let map := reading.map
  let hasProp (id : String) : Bool := map.props.any (·.id == id)
  let hasStep (id : String) : Bool := map.steps.any (·.id == id)
  let noProp (subject : String) (named : String × Datum) (place : Option Place) (id : String) :
      Finding :=
    fault reading "READ-WF-RESOLVE" place
      (s!"{subject} names the proposition \"{id}\", and the reading has no such proposition.")
      [named, ("id", .text id)] propRepair
  let ofUnits := reading.units.flatMap fun unit =>
    (unit.props.eraseDups.filter (!hasProp ·)).map
      (noProp s!"The unit \"{unit.id}\"" ("unit", .text unit.id) (shownPlace sizes unit.place))
  let ofSteps := map.steps.flatMap fun step =>
    let place := stepPlace sizes step
    (((step.prems ++ [step.concl]).eraseDups.filter (!hasProp ·)).map
      (noProp s!"The step \"{step.id}\"" ("step", .text step.id) place)) ++
    (match step.ctx with
     | .within opener =>
       if reading.units.any (·.id == opener) then [] else
         [fault reading "READ-WF-RESOLVE" place
           (s!"The step \"{step.id}\" has the context \"{opener}\", and the reading has no " ++
            s!"unit \"{opener}\".")
           [("step", .text step.id), ("id", .text opener)] unitRepair]
     | .root => []) ++
    (match step.marker with
     | some key =>
       match (reading.answers.lookup key).bind (·.body) with
       | some (.inference ..) => []
       | _ =>
         [fault reading "READ-WF-RESOLVE" place
           (s!"The step \"{step.id}\" has the marker {key.toString}, and the reading has no " ++
            "answer of the type inference to this obligation.")
           [("step", .text step.id), ("obligation", .text key.toString)]
           ("Give an answer of the type inference to the obligation, or give the step the " ++
            "marker null.")]
     | none => []) ++
    (((step.slots.map (·.1)).filter (!step.prems.contains ·)).map fun id =>
      fault reading "READ-WF-RESOLVE" place
        (s!"The step \"{step.id}\" gives a slot to the proposition \"{id}\", which is no " ++
         "premise of the step.")
        [("step", .text step.id), ("id", .text id)]
        "Give the proposition as a premise of the step, or remove its slot.")
  let ofAttacks := map.attacks.flatMap fun attack =>
    (([attack.src, attack.tgt].eraseDups.filter (!hasStep ·)).map fun id =>
      fault reading "READ-WF-RESOLVE" none
        (s!"The attack \"{attack.id}\" names the step \"{id}\", and the reading has no such " ++
         "step.")
        [("attack", .text attack.id), ("id", .text id)]
        "Give the step in the field map.steps, or correct the id.") ++
    ((attack.on.toList.filter (!hasProp ·)).map
      (noProp s!"The attack \"{attack.id}\"" ("attack", .text attack.id) none))
  let ofThesis := (map.thesis.toList.filter (!hasProp ·)).map fun id =>
    fault reading "READ-WF-RESOLVE" none
      (s!"The map names the thesis \"{id}\", and the reading has no such proposition.")
      [("thesis", .text id)] propRepair
  ofUnits ++ ofSteps ++ ofAttacks ++ ofThesis

/-- The findings of `READ-WF-RESOLVE` for the critical questions that the steps raise: a
step with a question and with no scheme, and a number that is no number of a question of the
scheme. -/
private def questionFindings (sizes : List (ParaId × Nat)) (reading : Reading) : List Finding :=
  reading.map.steps.flatMap fun step =>
    let place := stepPlace sizes step
    match step.scheme with
    | none =>
      if step.raised.isEmpty then [] else
        [fault reading "READ-WF-RESOLVE" place
          (s!"The step \"{step.id}\" raises a critical question, and it has no scheme: the " ++
           "critical questions are those of the scheme of a step.")
          [("step", .text step.id)]
          "Give the scheme of the step, or remove the field raised of the step."]
    | some scheme =>
      let count := scheme.questions.length
      let has := if count == 0 then "no critical question" else counted count "critical question"
      (step.raised.eraseDups.filter (· > count)).map fun number =>
        fault reading "READ-WF-RESOLVE" place
          (s!"The step \"{step.id}\" raises the critical question {number}, and the scheme " ++
           s!"\"{scheme.name}\" has {has}.")
          [("step", .text step.id), ("question", .count number)]
          "Give the number of a critical question of the scheme of the step."

/-- The findings of `READ-WF-ATTACK`: an attack that undermines and names no premise, or a
premise that its target does not have, or a premise that a step argues for; and an attack
that names a premise and does not undermine. An attack on a premise with an argument is an
attack on the step of the argument. A target or a premise that the map does not have is a
finding of `READ-WF-RESOLVE`, and no finding of this check. -/
private def attackFindings (reading : Reading) : List Finding :=
  let map := reading.map
  map.attacks.flatMap fun attack =>
    let wrong (message : String) (evidence : List (String × Datum)) (repair : String) :=
      [fault reading "READ-WF-ATTACK" none message (("attack", .text attack.id) :: evidence)
        repair]
    match attack.on, attack.how == .undermine with
    | none, false => []
    | none, true =>
      wrong
        (s!"The attack \"{attack.id}\" has the way \"{attack.how.name}\", and it names no " ++
         "premise: an attack that undermines denies a premise of its target.")
        [] "Give the premise in the field on of the attack, or give the attack another way."
    | some id, false =>
      wrong
        (s!"The attack \"{attack.id}\" has the way \"{attack.how.name}\", and it names the " ++
         s!"premise \"{id}\": only an attack that undermines names a premise.")
        [("id", .text id)]
        ("Remove the field on of the attack, or give the attack the way " ++
         s!"{Arg.How.undermine.name}.")
    | some id, true =>
      match map.step? attack.tgt with
      | none => []
      | some target =>
        if (map.prop? id).isNone then []
        else if !target.prems.contains id then
          wrong
            (s!"The attack \"{attack.id}\" denies the premise \"{id}\" of the step " ++
             s!"\"{target.id}\", and the step has no such premise.")
            [("id", .text id)]
            "Name a premise of the step that the attack is on, or correct the step."
        else match (map.arguing id).head? with
          | none => []
          | some arguer =>
            wrong
              (s!"The attack \"{attack.id}\" denies the premise \"{id}\" of the step " ++
               s!"\"{target.id}\", and the step \"{arguer.id}\" argues for this premise: an " ++
               "attack on a premise with an argument is an attack on the step of the argument.")
              [("id", .text id), ("step", .text arguer.id)]
              (s!"Give the attack the target {arguer.id}, with the way {Arg.How.rebut.name} " ++
               "and with no field on.")

/-- The findings of `READ-WF-RESOLVE`: a context, an answer or the gist that names a unit or
a chain that the reading does not have, and the names of the map that name nothing. -/
private def resolveFindings (sizes : List (ParaId × Nat)) (reading : Reading) : List Finding :=
  let hasUnit (id : String) : Bool := reading.units.any (·.id == id)
  let hasChain (id : String) : Bool := reading.chains.any (·.id == id)
  let ofUnits := reading.units.filterMap fun unit =>
    match unit.ctx with
    | .within opener =>
      if hasUnit opener then none else
        some <| fault reading "READ-WF-RESOLVE" (shownPlace sizes unit.place)
          (s!"The unit \"{unit.id}\" has the context \"{opener}\", and the reading has no " ++
           s!"unit \"{opener}\".")
          [("unit", .text unit.id), ("id", .text opener)] unitRepair
    | .root => none
  let ofAnswers := reading.answers.flatMap fun (key, answer) =>
    let named (what : String) (id : String) (repair : String) : Finding :=
      fault reading "READ-WF-RESOLVE" (shownPlace sizes (wordOf key))
        (s!"The answer to {key.toString} names the {what} \"{id}\", and the reading has no " ++
         s!"such {what}.")
        [("obligation", .text key.toString), ("id", .text id)] repair
    (((answer.bodies.flatMap (·.units)).eraseDups.filter (!hasUnit ·)).map
      (named "unit" · unitRepair)) ++
    (((answer.bodies.flatMap (·.chains)).eraseDups.filter (!hasChain ·)).map
      (named "chain" · chainRepair))
  let ofGist := match reading.gist with
    | some gist =>
      ((gist.thesis.toList ++ gist.supports ++ gist.unargued).eraseDups.filter (!hasUnit ·)).map
        fun id =>
          fault reading "READ-WF-RESOLVE" none
            (s!"The gist names the unit \"{id}\", and the reading has no such unit.")
            [("gist", .text id)] unitRepair
    | none => []
  ofUnits ++ ofAnswers ++ ofGist ++ mapFindings sizes reading ++ questionFindings sizes reading

/-! ## Spans -/

/-- The finding of `READ-WF-SPAN` for a place of the thing `subject`, if the place is no place
of the document. `named` is the evidence that names the thing. -/
private def spanFinding (sizes : List (ParaId × Nat)) (reading : Reading) (subject : String)
    (named : String × Datum) (place : Place) : Option Finding :=
  (placeProblem sizes place).map fun text =>
    fault reading "READ-WF-SPAN" none s!"{subject} has {text}" (named :: placeEvidence place)
      placeRepair

/-- The findings of `READ-WF-SPAN`: the words of a chain, of a unit or of an answer that are
no words of a paragraph of the document. -/
private def spanFindings (sizes : List (ParaId × Nat)) (reading : Reading) : List Finding :=
  (reading.chains.flatMap fun chain => chain.mentions.eraseDups.filterMap
    (spanFinding sizes reading s!"The chain \"{chain.id}\"" ("chain", .text chain.id))) ++
  (reading.units.filterMap fun unit =>
    spanFinding sizes reading s!"The unit \"{unit.id}\"" ("unit", .text unit.id) unit.place) ++
  (reading.answers.flatMap fun (key, answer) =>
    (answer.bodies.flatMap (·.places)).eraseDups.filterMap
      (spanFinding sizes reading s!"The answer to {key.toString}"
        ("obligation", .text key.toString)))

/-! ## Contexts -/

/-- The findings of `READ-WF-CTX`: a unit whose context is a unit that is no supposition, or
a supposition that does not start before the unit. A supposition opens a context for the
units after it, so the contexts are a tree. The context of a step is a supposition too. -/
private def ctxFindings (blocks : List Block) (sizes : List (ParaId × Nat)) (reading : Reading) :
    List Finding :=
  let order := blocks.map (·.id)
  let repair := "Give the context root, or the id of the supposition that is open."
  let ofSteps := reading.map.steps.filterMap fun step =>
    match step.ctx with
    | .root => none
    | .within id =>
      ((reading.units.find? (·.id == id)).filter (·.force != .suppose)).map fun opener =>
        fault reading "READ-WF-CTX" (stepPlace sizes step)
          (s!"The step \"{step.id}\" has the context \"{id}\", and the unit \"{id}\" has the " ++
           s!"force \"{opener.force.name}\". Only a unit with the force " ++
           s!"\"{Force.suppose.name}\" opens a context.")
          [("step", .text step.id), ("ctx", .text id)] repair
  (· ++ ofSteps) <| reading.units.filterMap fun unit =>
    match unit.ctx with
    | .root => none
    | .within id =>
      (reading.units.find? (·.id == id)).bind fun opener =>
        let start := s!"The unit \"{unit.id}\" has the context \"{id}\", and the unit \"{id}\" "
        let problem : Option String :=
          if opener.force != .suppose then
            some (s!"has the force \"{opener.force.name}\". Only a unit with the force " ++
                  s!"\"{Force.suppose.name}\" opens a context.")
          else if opener.place.startsBefore order unit.place then none
          else
            some ("does not start before it. A supposition opens a context for the units " ++
                  "after it.")
        problem.map fun text =>
          fault reading "READ-WF-CTX" (shownPlace sizes unit.place) (start ++ text)
            [("unit", .text unit.id), ("ctx", .text id)] repair

/-! ## The record of the reader -/

/-- The finding of `READ-WF-READER`: a record with the independence `fresh` that names
something that a blind packet does not hold. -/
private def readerFindings (reading : Reading) : List Finding :=
  let reader := reading.reader
  if reader.keepsFresh then []
  else
    let seen := (reader.saw.filter (!·.inPacket)).map (·.name)
    [fault reading "READ-WF-READER" none
      (s!"The record of the reader \"{reader.id}\" has the independence " ++
       s!"\"{reader.independence.name}\", and it says that the reader saw " ++
       s!"{", ".intercalate (seen.map fun name => s!"\"{name}\"")}. A fresh reader sees only a " ++
       "blind packet: the text, the words and the syntax annotations.")
      [("saw", .texts seen)]
      "Give the independence shared, or correct the field saw."]

/-- The findings of the checks `READ-WF-*` for a reading of a document with the blocks
`blocks`. A reading with no finding is well-formed. -/
def validate (blocks : List Block) (reading : Reading) : List Finding :=
  let sizes := sizesOf blocks
  idFindings sizes reading ++ resolveFindings sizes reading ++ spanFindings sizes reading ++
    ctxFindings blocks sizes reading ++ attackFindings reading ++ readerFindings reading

/-- The readings that are well-formed. Only such a reading takes part in a comparison, only
its live alternatives are findings, and a style rule reads only such a reading. -/
def wellFormed (blocks : List Block) (readings : List Reading) : List Reading :=
  readings.filter fun reading => (validate blocks reading).isEmpty

end Baroco.Read
