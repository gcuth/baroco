import Baroco.Logic.Parse
import Baroco.Logic.Say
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
  blind packet holds;
* `READ-WF-SIG`: a symbol of the signature of the forms is a predicate or a
  constant, and not the two. The template of a predicate has a place for
  each argument of the predicate, and no other place;
* `READ-WF-FORM`: the text of a form is a form of the language for the
  signature of the reading: it parses, each of its names is a variable of a
  quantifier around it or a constant, and each predicate has its number of
  arguments. So the form is closed;
* `READ-WF-LEX`: each symbol of a form has an entry in the lexical map of
  its proposition. The words of an entry are in a unit that expresses the
  proposition, or the entry is implicit.

The checks of the names and of the spans read the forms too: a form is the
form of a proposition of the map, an entry of a lexical map names a symbol of
the signature, and its words are words of the document. The bridge premises
of a step are those of a step of the map, and each of them is a form of the
language.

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

/-- The findings of `READ-WF-RESOLVE` for the reviews: a review of a form of the reader of
the reading. A review is the answer of a reader who did not write the form. -/
private def reviewFindings (reading : Reading) : List Finding :=
  (reading.reviews.filter (·.reader == reading.reader.id)).map fun review =>
    fault reading "READ-WF-RESOLVE" none
      (s!"The reading of the reader \"{reading.reader.id}\" has a review of the form of the " ++
       s!"proposition \"{review.prop}\" of this reader. A review is about the form of another " ++
       "reader.")
      [("prop", .text review.prop)]
      "Give the review with the name of the reader who wrote the form."

/-! ## Forms -/

/-- The findings of `READ-WF-SIG`: a symbol that the signature has as a predicate and as a
constant, a template of a predicate that does not have a place for each argument of the
predicate, or that has another place, and a template of a modality that does not have the
place `{0}` for the thing that is necessary or possible, or that has another place. -/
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

/-- Are the words of a place in a unit of the reading that expresses a proposition? -/
private def isExpressedAt (reading : Reading) (prop : String) (place : Place) : Bool :=
  reading.units.any fun unit =>
    unit.props.contains prop && unit.place.para == place.para &&
      unit.place.span.start ≤ place.span.start && place.span.stop ≤ unit.place.span.stop

/-- The findings of `READ-WF-FORM` for the forms of a proposition: a text that is no form of
the language for the signature of the reading. `parsed` has each text of the forms with its
form or its fault: the form of the proposition, and then its alternatives. -/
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

/-- The findings of the lexical map of the forms of a proposition, whose forms have the
symbols `symbols`. `READ-WF-RESOLVE`: an entry with a symbol that the signature does not
have. `READ-WF-SPAN`: words that are no words of the document. `READ-WF-LEX`: a symbol of a
form with no entry, and an entry whose words are in no unit that expresses the
proposition. A proposition that the map does not have has no finding of the last sort: no
unit expresses it, and the finding of its name says so. -/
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

/-- The findings of the forms of the propositions. `READ-WF-RESOLVE`: a form of a
proposition that the map does not have. Then the findings of the texts of the forms
(`textFindings`) and of the lexical map (`lexFindings`). A finding about the forms of a
proposition is at the first unit that expresses the proposition. -/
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

/-- The findings of the bridge premises of the steps. `READ-WF-RESOLVE`: bridge premises of
a step that the map does not have. `READ-WF-FORM`: a text that is no form of the language
for the signature of the reading. A finding about a bridge premise is at the first word of
the marker of its step. A bridge premise is a premise that the text does not state, so its
symbols need no entry of a lexical map. -/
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

/-- The findings of the checks `READ-WF-*` for a reading of a document with the blocks
`blocks`. A reading with no finding is well-formed. -/
def validate (blocks : List Block) (reading : Reading) : List Finding :=
  let sizes := sizesOf blocks
  idFindings sizes reading ++ resolveFindings sizes reading ++ spanFindings sizes reading ++
    ctxFindings blocks sizes reading ++ attackFindings reading ++ readerFindings reading ++
    reviewFindings reading ++ signatureFindings reading ++ formFindings sizes reading ++
    bridgeFindings sizes reading

/-- The readings that are well-formed. Only such a reading takes part in a comparison, only
its live alternatives are findings, and a style rule reads only such a reading. -/
def wellFormed (blocks : List Block) (readings : List Reading) : List Reading :=
  readings.filter fun reading => (validate blocks reading).isEmpty

end Baroco.Read
