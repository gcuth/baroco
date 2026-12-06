import Baroco.Logic.Parse
import Baroco.Logic.Say
import Baroco.Read.Place
import Baroco.Read.Reading

/-!
# Reading well-formedness (`READ-WF-*`)

A reading names things by id and words by place. These checks make sure that
every name refers to something:

* `READ-WF-ID`: each id names exactly one chain, unit or map item.
* `READ-WF-RESOLVE`: contexts, answers and the gist name units and chains
  that the reading has. Units, steps, attacks and the thesis name
  propositions and steps that the map has. A step's marker names an
  obligation that the reading answers with an inference; `READ-INFER-NOSTEP`
  checks the converse. A step's slots belong to its premises, and every
  critical question a step raises belongs to its scheme. A review concerns
  another reader's form.
* `READ-WF-SPAN`: the words of every chain, unit and answer lie in a
  paragraph of the document.
* `READ-WF-CTX`: a unit's context is the root or a supposition that starts
  before the unit, so the contexts form a tree. A step's context is the root
  or a supposition.
* `READ-WF-ATTACK`: an attack has the shape its way requires, following
  ASPIC+. An undermining attack names the premise it denies, which must be a
  premise of its target that no step argues for. No other attack names a
  premise.
* `READ-WF-READER`: a `fresh` reader saw only what a blind packet holds.
* `READ-WF-SIG`: each symbol of the signature is a predicate or a constant,
  not both. A predicate's template has a place for each argument and no
  other place; a modality's templates have the place `{0}` and no other.
* `READ-WF-FORM`: the text of a form is a formula of the language for the
  reading's signature: it parses, every name in it is either a variable bound
  by an enclosing quantifier or a constant, and every predicate has the right
  number of arguments. The form is therefore closed.
* `READ-WF-LEX`: every symbol of a form has an entry in its proposition's
  lexical map. An entry's words lie in a unit that expresses the
  proposition, unless the entry is implicit.

The name and span checks cover the forms too: each form belongs to a
proposition of the map, each lexical-map entry names a symbol of the
signature, and its words lie in the document. Bridge premises belong to a
step of the map, and each one is a formula of the language.

Every finding is an error and names the reader. A reading with no finding is
well-formed, and only well-formed readings take part in the other checks, in
comparisons, and in the document view that a style rule sees. These checks
do not look at the document's obligations: an answer to an obligation the
document lacks is a matter for discharge.

A finding points at words when the fault has words: a unit, the first word of
an answer's obligation, or the first word of a step's marker. A span fault has
no valid words, so its finding has no place.
-/

namespace Baroco.Read

open Baroco.Source
open Baroco.Report
open Baroco.Oblig

/-- A finding of one of the form checks of a reading. -/
private def fault (reading : Reading) (check : String) (place : Option Place) (message : String)
    (evidence : List (String × Datum)) (repair : String) : Finding :=
  { check, severity := .error, place, message, evidence, repairs := [repair]
    readers := [reading.reader.id] }

/-- The first word of the obligation with this key, as a place. -/
private def wordOf (key : Key) : Place := ⟨key.para, ⟨key.word, key.word + 1⟩⟩

/-! ## Ids -/

/-- Reports `READ-WF-ID` for every id shared by more than one chain, unit or map item. The
finding points at the first unit with that id. -/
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

/-- Repair for a name of a unit that the reading lacks. -/
private def unitRepair : String := "Give the unit in the field units, or correct the id."

/-- Repair for a name of a chain that the reading lacks. -/
private def chainRepair : String := "Give the chain in the field chains, or correct the id."

/-- Repair for a name of a proposition that the map lacks. -/
private def propRepair : String :=
  "Give the proposition in the field map.props, or correct the id."

/-- The words of a step: the first word of its marker, if the text signals the step. -/
private def stepPlace (sizes : List (ParaId × Nat)) (step : Arg.Step) : Option Place :=
  step.marker.bind fun key => shownPlace sizes (wordOf key)

/-- Reports `READ-WF-RESOLVE` for the map: a unit, step, attack or thesis that names a
proposition or step the map lacks; a step whose context is not a unit of the reading; a step
whose marker is not an obligation that the reading answers with an inference; and a step
that gives a slot to a proposition that is not one of its premises. -/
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

/-- Reports `READ-WF-RESOLVE` for the critical questions that steps raise: a step that raises
a question but has no scheme, and a question number that its scheme does not have. -/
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

/-- Reports `READ-WF-ATTACK` for an undermining attack that names no premise, a premise its
target lacks, or a premise that some step argues for; and for a non-undermining attack that
names a premise. An attack on a premise that has an argument is an attack on the step of that
argument. A target or premise that the map lacks is reported by `READ-WF-RESOLVE`, not by
this check. -/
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

/-- Reports `READ-WF-RESOLVE` for a context, answer or gist that names a unit or chain the
reading lacks, together with the map's names that refer to nothing. -/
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

/-- Reports `READ-WF-SPAN` if the place of `subject` lies outside the document. `named` is the
evidence that identifies the subject. -/
private def spanFinding (sizes : List (ParaId × Nat)) (reading : Reading) (subject : String)
    (named : String × Datum) (place : Place) : Option Finding :=
  (placeProblem sizes place).map fun text =>
    fault reading "READ-WF-SPAN" none s!"{subject} has {text}" (named :: placeEvidence place)
      placeRepair

/-- Reports `READ-WF-SPAN` for a chain, unit or answer whose words do not lie in a paragraph
of the document. -/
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

/-- Reports `READ-WF-CTX` for a unit whose context is a unit that is not a supposition, or a
supposition that does not start before it. A supposition opens a context for the units after
it, so the contexts form a tree. A step's context must also be a supposition. -/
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

/-! ## The reader's record -/

/-- Reports `READ-WF-READER` for a `fresh` record that lists something a blind packet does
not hold. -/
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

/-- Reports `READ-WF-RESOLVE` for every review in which the reader reviews their own form: a
review answers a form that another reader wrote. -/
private def reviewFindings (reading : Reading) : List Finding :=
  (reading.reviews.filter (·.reader == reading.reader.id)).map fun review =>
    fault reading "READ-WF-RESOLVE" none
      (s!"The reading of the reader \"{reading.reader.id}\" has a review of the form of the " ++
       s!"proposition \"{review.prop}\" of this reader. A review is about the form of another " ++
       "reader.")
      [("prop", .text review.prop)]
      "Give the review with the name of the reader who wrote the form."

/-! ## Forms -/

/-- Reports `READ-WF-SIG` for a symbol declared both as a predicate and as a constant; a
predicate template that lacks a place for some argument or has an extra place; and a
modality template that lacks the place `{0}` for what is necessary or possible, or has
another place. -/
private def signatureFindings (reading : Reading) : List Finding :=
  let sig := reading.forms.sig
  ((sig.preds.filter fun pred => sig.consts.any (·.name == pred.name)).map fun pred =>
    fault reading "READ-WF-SIG" none
      (s!"The signature has the symbol \"{pred.name}\" as a predicate and as a constant. A " ++
       "symbol names one thing.")
      [("symbol", .text pred.name)] "Give the predicate or the constant another symbol.") ++
  (sig.preds.filterMap fun pred =>
    let places := Logic.placesOf pred.say
    if (List.range pred.arity).all places.contains && places.all (· < pred.arity) then none
    else
      let needs :=
        if pred.arity == 0 then "no place such as \"{0}\": the predicate has no argument."
        else if pred.arity == 1 then
          "the place \"{0}\" for the argument of the predicate, and no other place."
        else
          s!"a place for each of the {pred.arity} arguments of the predicate, from \"\{0}\" " ++
          s!"to \"\{{pred.arity - 1}}\", and no other place."
      some <| fault reading "READ-WF-SIG" none
        s!"The template \"{pred.say}\" of the predicate \"{pred.name}\" must have {needs}"
        [("symbol", .text pred.name), ("arity", .count pred.arity)]
        "Correct the template, or the number of the arguments of the predicate.") ++
  sig.modals.flatMap fun modality =>
    [("box", modality.box), ("dia", modality.dia)].filterMap fun (field, template) =>
      if (Logic.placesOf template).eraseDups == [0] then none
      else
        some <| fault reading "READ-WF-SIG" none
          (s!"The template \"{template}\" of the field {field} of the modality " ++
           s!"\"{modality.name}\" must have the place \"\{0}\" for the thing that is " ++
           (if field == "box" then "necessary" else "possible") ++ ", and no other place.")
          [("modality", .text modality.name), ("field", .text field)]
          "Correct the template."

/-- Whether a place lies inside a unit of the reading that expresses the proposition. -/
private def isExpressedAt (reading : Reading) (prop : String) (place : Place) : Bool :=
  reading.units.any fun unit =>
    unit.props.contains prop && unit.place.para == place.para &&
      unit.place.span.start ≤ place.span.start && place.span.stop ≤ unit.place.span.stop

/-- Reports `READ-WF-FORM` for each form text of a proposition that does not parse against
the reading's signature. `parsed` pairs each text with its parsed form or its fault: the
proposition's own form first, then its alternatives. -/
private def textFindings (reading : Reading) (place : Option Place) (form : PropForm)
    (parsed : List (String × Except Logic.Fault Logic.Form)) : List Finding :=
  parsed.zipIdx.filterMap fun ((text, result), index) =>
    match result with
    | .ok _ => none
    | .error found =>
      let subject :=
        if index == 0 then s!"The form of the proposition \"{form.prop}\""
        else s!"The alternative {index} of the form of the proposition \"{form.prop}\""
      some <| fault reading "READ-WF-FORM" place
        (s!"{subject} is no form of the language. {found.message} The fault is at the " ++
         s!"character {found.place} of \"{text}\".")
        ([("prop", .text form.prop), ("form", .text text), ("at", .count found.place)] ++
         (if index == 0 then [] else [("alt", .count index)]))
        "Correct the text of the form, or the signature."

/-- Checks the lexical map of a proposition whose forms use `symbols`. `READ-WF-RESOLVE`: an
entry whose symbol the signature lacks. `READ-WF-SPAN`: words outside the document.
`READ-WF-LEX`: a symbol of a form with no entry, and an entry whose words lie in no unit that
expresses the proposition. A proposition missing from the map gets no finding of the last
sort: no unit can express it, and the finding about its name already says so. -/
private def lexFindings (sizes : List (ParaId × Nat)) (reading : Reading) (place : Option Place)
    (form : PropForm) (symbols : List String) : List Finding :=
  let named : String × Datum := ("prop", .text form.prop)
  let subject := s!"The lexical map of the proposition \"{form.prop}\""
  (((form.lex.map (·.sym)).eraseDups.filter (!reading.forms.sig.symbols.contains ·)).map fun sym =>
    fault reading "READ-WF-RESOLVE" place
      s!"{subject} names the symbol \"{sym}\", and the signature has no such symbol."
      [named, ("symbol", .text sym)]
      "Give the symbol in the field forms.sig, or correct the name.") ++
  ((form.lex.filterMap (·.place)).eraseDups.filterMap (spanFinding sizes reading subject named)) ++
  ((symbols.filter fun sym => !form.lex.any (·.sym == sym)).map fun sym =>
    fault reading "READ-WF-LEX" place
      (s!"A form of the proposition \"{form.prop}\" has the symbol \"{sym}\", and the " ++
       "lexical map of the proposition has no entry for it.")
      [named, ("symbol", .text sym)]
      ("Give the words that express the symbol in the field lex of the proposition, or " ++
       "give the symbol with \"implicit\": true.")) ++
  (if reading.map.props.any (·.id == form.prop) then form.lex.eraseDups else []).filterMap
    fun entry => entry.place.bind fun words =>
      if !isInside sizes words || isExpressedAt reading form.prop words then none
      else
        some <| fault reading "READ-WF-LEX" (some words)
          (s!"{subject} gives the symbol \"{entry.sym}\" the words [{words.span.start}, " ++
           s!"{words.span.stop}) of {words.para}, and these words are in no unit that " ++
           "expresses the proposition.")
          ([named, ("symbol", .text entry.sym)] ++ placeEvidence words)
          ("Give words of a unit that expresses the proposition: a unit names the " ++
           "propositions that it expresses in its field props. Or give the symbol with " ++
           "\"implicit\": true.")

/-- Checks the forms of the propositions. `READ-WF-RESOLVE`: a form of a proposition that the
map lacks. Then the findings for the form texts (`textFindings`) and for the lexical map
(`lexFindings`). A finding about a proposition's forms points at the first unit that
expresses the proposition. -/
private def formFindings (sizes : List (ParaId × Nat)) (reading : Reading) : List Finding :=
  reading.forms.props.flatMap fun form =>
    let place := (reading.units.find? (·.props.contains form.prop)).bind fun unit =>
      shownPlace sizes unit.place
    let parsed := form.texts.map fun text => (text, Logic.parse reading.forms.sig text)
    let symbols := (parsed.flatMap fun (_, result) =>
      (result.toOption.map (·.symbols reading.forms.sig)).getD []).eraseDups
    (if reading.map.props.any (·.id == form.prop) then [] else
      [fault reading "READ-WF-RESOLVE" none
        (s!"The section forms has a form of the proposition \"{form.prop}\", and the reading " ++
         "has no such proposition.")
        [("id", .text form.prop)] propRepair]) ++
    textFindings reading place form parsed ++ lexFindings sizes reading place form symbols

/-- Checks the bridge premises of the steps. `READ-WF-RESOLVE`: bridge premises for a step
that the map lacks. `READ-WF-FORM`: a text that does not parse against the reading's
signature. A finding about a bridge premise points at the first word of its step's marker.
A bridge premise is a premise that the text does not state, so its symbols need no
lexical-map entry. -/
private def bridgeFindings (sizes : List (ParaId × Nat)) (reading : Reading) : List Finding :=
  reading.forms.bridges.flatMap fun (id, texts) =>
    let step := reading.map.step? id
    let place := step.bind (stepPlace sizes)
    (if step.isSome then [] else
      [fault reading "READ-WF-RESOLVE" none
        (s!"The section forms has bridge premises for the step \"{id}\", and the reading " ++
         "has no such step.")
        [("id", .text id)] "Give the step in the field map.steps, or correct the id."]) ++
    texts.zipIdx.filterMap fun (text, index) =>
      match Logic.parse reading.forms.sig text with
      | .ok _ => none
      | .error found =>
        some <| fault reading "READ-WF-FORM" place
          (s!"The bridge premise {index + 1} of the step \"{id}\" is no form of the " ++
           s!"language. {found.message} The fault is at the character {found.place} of " ++
           s!"\"{text}\".")
          [("step", .text id), ("form", .text text), ("at", .count found.place),
           ("bridge", .count (index + 1))]
          "Correct the text of the form, or the signature."

/-- Runs the `READ-WF-*` checks on a reading of the document made of `blocks`. A reading with
no finding is well-formed. -/
def validate (blocks : List Block) (reading : Reading) : List Finding :=
  let sizes := sizesOf blocks
  idFindings sizes reading ++ resolveFindings sizes reading ++ spanFindings sizes reading ++
    ctxFindings blocks sizes reading ++ attackFindings reading ++ readerFindings reading ++
    reviewFindings reading ++ signatureFindings reading ++ formFindings sizes reading ++
    bridgeFindings sizes reading

/-- Keeps the well-formed readings. Only these take part in comparisons, only their live
alternatives become findings, and only they are seen by style rules. -/
def wellFormed (blocks : List Block) (readings : List Reading) : List Reading :=
  readings.filter fun reading => (validate blocks reading).isEmpty

end Baroco.Read
