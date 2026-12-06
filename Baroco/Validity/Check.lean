import Baroco.Arg.Attack
import Baroco.Circle
import Baroco.Counted
import Baroco.Logic.Say
import Baroco.Oblig.Discharge
import Baroco.Read.Flag
import Baroco.Read.Wf
import Baroco.Validity.Commit
import Baroco.Validity.Drift
import Baroco.Validity.Rendering

/-!
# The checks of the validity of the steps: tier T4

Tier T4 reads the reading of one reader: the steps of its argument map that
the text presents as necessary, and the forms of their propositions.
`validityOf` gives what the tier knows of one reading, and `validity` gives
it for each reading of a version.

* A reading that is not well-formed has no part in the tier.
* An obligation with no answer blocks the tier for its paragraph, as it
  blocks tier T3 (the specification, section 8.3): the tier gives no finding
  at the words of such a paragraph. The result has the verdict of each step.
* A finding is at the words of the marker of its step: the connective that
  signals the step. A step with no marker has its findings at the last unit
  that expresses its conclusion (the specification, section 11.6, step 5).
  A finding of `LOG-CIRCULAR` is about what the conclusion says, so it is at
  the last unit that expresses the conclusion, and at the marker only if
  the conclusion has no unit.
* A finding has the flag for the independence of its readers
  (`Baroco.Read.Flag`).

The checks of this build:

* `LOG-INCONSISTENT`, an error: the premises of a step are inconsistent. The
  step is valid for a trivial reason, and it gives no support to its
  conclusion.
* `LOG-IDLE`, a note: the conclusion of a valid step does not need one of
  its premises. The other premises entail the conclusion.
* `LOG-CIRCULAR`, a note: the conclusion of a valid step is one of its
  premises, or it has the form of one of its premises; or valid steps form a
  circle, in which each step has a premise that another step of the circle
  concludes. A step with a conclusion that repeats a premise has no finding
  of `LOG-IDLE`.
* `LOG-GAP`, an error: a step is not valid. The finding has the countermodel
  in words: a situation in which each premise is true and the conclusion is
  false (the specification, section 11.8). It says what each bridge premise
  of the reading does to the gap: the premise closes it, closes it for a
  trivial reason, is inconsistent with the premises of the step, or does not
  close it.
* `LOG-ALT`, a warning: a live alternative of the form of a proposition
  changes the verdict of a step. With this alternative and the first form of
  each other proposition, a step that is not valid is valid, or a valid step
  is not valid. An alternative that makes the step valid has the findings of
  `LOG-IDLE` and of `LOG-CIRCULAR` for its forms too.
* `LOG-EQUIVOC`, a warning: a step that is not valid is valid with one
  symbol for two symbols that the reading gives to one word in two places.
  The step works only if the word means one thing in the two places, and the
  reading says that it does not.
* `LOG-DRIFT`, a warning: two units are held to say one thing, and the
  forms of the reading say that the second unit says more, says less or
  says another thing (`Baroco/Validity/Drift.lean`).
* `LOG-ROUNDTRIP`, a warning: a reader who did not write a form says that
  the form says more than its words, less, or another thing
  (`Baroco/Validity/Rendering.lean`).
* `LOG-UNKNOWN`, a note: a step that the text presents as necessary has no
  verdict. The message says at which stage the procedure stopped: a
  proposition has no form, the step has a modal operator that the checks do
  not read, the proof file of the step has no run, or the search and the
  run gave no answer.

Each check has its repairs in one table (`repairs`), as the checks of tier
T3 have.
-/

namespace Baroco.Validity

open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report

/-- The repairs of each check of tier T4: the id of the check, and what an author or a
reader can do about a finding of it. -/
def repairs : List (String × List String) :=
  [("LOG-INCONSISTENT",
    ["Find the premises that contradict each other, and remove one of them or state it again.",
     "If a form says more than its sentence says, correct the form with reading_put."]),
   ("LOG-IDLE",
    ["Remove the premise from the step, or say what the step needs it for.",
     "If the conclusion needs the premise, correct the forms with reading_put."]),
   ("LOG-CIRCULAR",
    ["Give a reason for the conclusion that does not rest on the conclusion.",
     "If the sentence only says a premise again, do not present it as a conclusion."]),
   ("LOG-GAP",
    ["State the premise that the step needs, and give a reason for it.",
     "Remove the sign of the inference, and give another reason for the conclusion.",
     "If a form does not say what its sentence says, correct the form with reading_put."]),
   ("LOG-ALT",
    ["Say in the text which of the two things the sentence means.",
     "If the sentence cannot have the other form, give the alternative the status remote " ++
       "with reading_put."]),
   ("LOG-EQUIVOC",
    ["If the word means two things, use two words in the text, or state the premise that " ++
       "connects the two things.",
     "If the word means one thing in the two places, give the two places one symbol with " ++
       "reading_put."]),
   ("LOG-DRIFT",
    ["Say one thing in the two places: use the words of one place in the other place.",
     "If the text needs the stronger claim, argue for the stronger claim.",
     "If the two places say one thing, give the two units one proposition, or correct a " ++
       "form, with reading_put."]),
   ("LOG-ROUNDTRIP",
    ["Correct the form with reading_put, and review the new form.",
     "If the form says what the author means, change the words of the text.",
     "If the form makes a simplification on purpose, name it in the field liberties."]),
   ("LOG-UNKNOWN",
    ["If a proposition of the step has no form, give its form with reading_put.",
     "If the step is too large for the checks, state the steps between its premises and " ++
       "its conclusion.",
     "If the text does not present the conclusion as necessary, give the step the mode " ++
       "defeasible."])]

/-- The repairs of a check of tier T4. -/
def repairsOf (check : String) : List String := (repairs.lookup check).getD []

/-- The ids of the checks of tier T4, in the order of the table of repairs. -/
def checks : List String := repairs.map (·.1)

/-- What tier T4 knows of the reading of one reader. -/
structure Known where
  /-- The reader. -/
  reader : String
  /-- The signature of the forms of the reading. -/
  sig : Logic.Signature := {}
  /-- The findings of the checks, without those at the words of a blocked paragraph. -/
  findings : List Finding
  /-- What the tier knows of each step that the text presents as necessary, in the order of
  the map. -/
  steps : List StepResult
  /-- What the tier knows of the commitments of the author. -/
  commitments : Commitments
  /-- What the tier knows of the pairs of units that are held to say one thing. -/
  drifts : List Drift := []
  /-- Each form of the reading in words, with the units of its proposition: what a reader
  needs for a review of the forms. -/
  renderings : List Rendering := []
  /-- The reviews of the forms of the reading, by the other readers. -/
  reviews : List Reviewed := []
  /-- Has the reading forms: a symbol, a form or a bridge premise? The tier has nothing to
  check in a reading with none. -/
  formal : Bool := false
  /-- The paragraphs that an open obligation blocks for the reading, each with the number of
  its obligations with no answer: the findings have no finding at their words. -/
  blocked : List (ParaId × Nat) := []
  deriving DecidableEq, Repr

/-- The verdicts of the logic for the labelling of the steps (the specification, section
11.2): a step with the verdict `valid` has a certificate of its validity, and the logic
refutes a step with a countermodel. A step with no verdict is in no list. -/
def Known.verdicts (known : Known) : Arg.Verdicts :=
  let named (name : String) : List String :=
    (known.steps.filter (·.verdictName == name)).map (·.step.id)
  { valid := named "valid", invalid := named "invalid" }

/-- What the logic knows of the reading, for the checks of tier T3: the verdicts of the
steps, and the commitments of the author if the logic refutes them. -/
def Known.proved (known : Known) : State.Proved :=
  { verdicts := known.verdicts, clash := known.commitments.clash? }

/-- The proof files that the result waits for, each as the premises and the conclusion of
the file: those of the steps, the file of the commitments of the author, and those of the
pairs of units that are held to say one thing. -/
def Known.awaited (known : Known) : List (List Logic.Form × Logic.Form) :=
  known.steps.flatMap (·.awaited known.sig) ++
    (known.commitments.awaited known.sig).toList ++
    known.drifts.flatMap (·.awaited known.sig)

/-- What the logic knows of a reading, for the checks of tier T3: the result of its reader
in `known`. A reading that is not well-formed has no result. -/
def provedOf (known : List Known) (reading : Reading) : State.Proved :=
  ((known.find? (·.reader == reading.reader.id)).map (·.proved)).getD {}

/-- The obligation of the marker of a step, if the step has a marker and the document has
its obligation. -/
def markerOf (found : Asked) (step : Arg.Step) : Option Obligation :=
  step.marker.bind fun key => found.obligations.find? (·.key == key)

/-- The words of a step for a finding of the logic: the words of its marker or, for a step
with no marker, the last unit that expresses its conclusion, in the order of the text. A
step with no marker and no such unit has no words. -/
def placeOf (doc : Doc) (found : Asked) (reading : Reading) (step : Arg.Step) : Option Place :=
  match markerOf found step with
  | some obligation => some ⟨obligation.para, obligation.span⟩
  | none =>
    ((doc.blocks.flatMap fun block => reading.units.filter fun unit =>
      unit.place.para == block.id && unit.props.contains step.concl).getLast?).map (·.place)

/-- The words of the conclusion of a step: the last unit that expresses the conclusion, in
the order of the text. A step whose conclusion no unit expresses has the words of its
marker. -/
def conclusionPlace (doc : Doc) (found : Asked) (reading : Reading) (step : Arg.Step) :
    Option Place :=
  (placeOf doc { found with raised := {} } reading step).orElse fun _ =>
    placeOf doc found reading step

/-- A finding of a check of tier T4 about a step, at the words `place`: it rests on the
reading and, if only a syntax annotation raises the obligation of the marker of the step, on
the reader of this annotation. `alsoBy` has the other readers that it rests on. It has the
repairs of its check. -/
private def faultAt (place : Option Place) (doc : Doc) (found : Asked) (reading : Reading)
    (step : Arg.Step) (check : String) (severity : Severity) (message : String)
    (evidence : List (String × Datum)) (alsoBy : List String := []) : Finding :=
  let reader := reading.reader.id
  let others := (annotators doc found.bySyntax (markerOf found step).toList ++ alsoBy).eraseDups
  { check, severity, message, place
    evidence := ("step", .text step.id) :: evidence
    repairs := repairsOf check
    readers := reader :: sortBy (· < ·) (others.filter (· != reader)) }

/-- A finding of a check of tier T4 about a step, at the words of the step (`placeOf`). -/
private def fault (doc : Doc) (found : Asked) (reading : Reading) (step : Arg.Step) :
    String → Severity → String → List (String × Datum) → Finding :=
  faultAt (placeOf doc found reading step) doc found reading step

/-- Some propositions as a part of a sentence: `the proposition P1`, or `the propositions P1
and P2`. -/
private def named (props : List String) : String :=
  s!"the proposition{if props.length == 1 then "" else "s"} {joined props}"

/-- What the search for a countermodel gave, as a part of a sentence. `exhausted` says if
the search read each domain to its end. The models of a modal step are Kripke models, and
their things are worlds. -/
private def searchText (limits : Logic.Search.Limits) (exhausted modal : Bool) : String :=
  if !exhausted then "the search for a countermodel used its budget"
  else if modal then
    s!"no Kripke model with {counted limits.maxDomain "world"} or less is a countermodel"
  else s!"no model with {counted limits.maxDomain "thing"} or less is a countermodel"

/-- Why a step has no verdict, as the end of a sentence, with the evidence for it. A step
with a verdict has no such reason. -/
private def unknownReason (reading : Reading) (limits : Logic.Search.Limits)
    (result : StepResult) : Option (String × List (String × Datum)) :=
  let noProof (exhausted : Bool) (last : String) : String :=
    "the truth table does not show that the step is valid, " ++
    s!"{searchText limits exhausted result.isModal}, and {last}"
  match result.judged with
  | .unformalised props =>
    let stated := props.filter fun prop => (reading.forms.of? prop).any (·.text.isNone)
    let absent := props.filter (!stated.contains ·)
    some (" and ".intercalate <|
      (if absent.isEmpty then [] else [s!"the reading has no form of {named absent}"]) ++
      (if stated.isEmpty then [] else
        [s!"the reader cannot state {named stated} in the language of the forms"]),
      [("props", .texts props)])
  | .judged _ _ found =>
    match found.verdict with
    | .unknown .modal =>
      let props := ((result.step.prems ++ [result.step.concl]).eraseDups.filter fun prop =>
        (formOf? reading prop).any (!·.isModalProp))
      some ("the step has a modal operator, and the form of " ++
            s!"{named props} has a term, an equality or a quantifier. This build has a " ++
            "check for a modal step with letters only", [("props", .texts props)])
    | .unknown (.pending exhausted) =>
      some (noProof exhausted "Lean did not run the proof of the step", [])
    | .unknown (.unproved exhausted stopped) =>
      some (noProof exhausted <|
        if stopped then "the run of the proof used its time"
        else "the tactic set found no proof of the step", [])
    | _ => none

/-- The finding of `LOG-UNKNOWN` for a step with no verdict. -/
private def unknownFinding (doc : Doc) (found : Asked) (reading : Reading)
    (limits : Logic.Search.Limits) (result : StepResult) : Option Finding :=
  (unknownReason reading limits result).map fun (reason, evidence) =>
    fault doc found reading result.step "LOG-UNKNOWN" .note
      s!"The step {result.step.id} has no verdict: {reason}."
      (("stage", .text (result.stage?.getD "")) :: evidence)

/-- The assumptions of the verdict of a modal step, as a sentence: the frame condition of
each modality of its forms. Each other step has no such sentence. -/
def framesText (frames : List (String × Logic.Frame)) : Option String :=
  match frames with
  | [] => none
  | [(name, frame)] =>
    some s!"The verdict assumes the frame condition {frame.name} for the modality {name}."
  | _ =>
    some <| "The verdict assumes these frame conditions: " ++
      joined (frames.map fun (name, frame) => s!"{frame.name} for the modality {name}") ++ "."

/-- The assumptions of the verdict of a modal step, as evidence of a finding: the name and
the frame condition of each modality of its forms. Each other step has no such evidence. -/
def framesEvidence (frames : List (String × Logic.Frame)) : List (String × Datum) :=
  if frames.isEmpty then [] else
    [("frames", .texts (frames.map fun (name, frame) => s!"{name} {frame.name}"))]

/-- The finding of `LOG-INCONSISTENT` for a step with premises that are inconsistent. The
message of a modal step has the frame conditions that the verdict assumes. -/
private def inconsistentFinding (doc : Doc) (found : Asked) (reading : Reading)
    (result : StepResult) : Option Finding :=
  match result.judged with
  | .judged _ _ { consistency := .inconsistent how, .. } =>
    let premises := result.step.prems.eraseDups
    let one := premises.length == 1
    some <| fault doc found reading result.step "LOG-INCONSISTENT" .error
      (s!"The premise{if one then "" else "s"} {joined premises} of the step " ++
       s!"{result.step.id} {if one then "is" else "are"} inconsistent: no situation makes " ++
       s!"{if one then "it" else "each of them"} true. So the step is valid for a trivial " ++
       "reason, and it gives no support to its conclusion." ++
       ((framesText result.frames).map (" " ++ ·)).getD "")
      ([("props", .texts premises),
        ("by", .text (match how with | .table => "table" | .script => "script"))] ++
       framesEvidence result.frames)
  | _ => none

/-- The start of a sentence about a step: `The` for its first forms, and for the forms of an
alternative, the words that name this reading and then `the`. -/
private def lead (step : Arg.Step) : Option Alternative → String
  | none => "The"
  | some alt =>
    s!"On the reading that makes the step {step.id} valid (the alternative {alt.number} of " ++
    s!"{alt.prop}), the"

/-- The evidence that names the alternative of a finding about the forms of an
alternative. -/
private def altEvidence : Option Alternative → List (String × Datum)
  | none => []
  | some alt => [("prop", .text alt.prop), ("alt", .count alt.number)]

/-- The finding of `LOG-IDLE` for a valid step with premises that its conclusion does not
need: `needs` has the answers of step 4. With `alt`, the answers are those of the step with
the forms of this alternative. -/
private def idleFinding (doc : Doc) (found : Asked) (reading : Reading) (step : Arg.Step)
    (needs : List PremiseNeed) (alt : Option Alternative := none) : Option Finding :=
  let idle := needs.filterMap fun item =>
    match item.need with
    | .idle _ => some item.prop
    | _ => none
  if idle.isEmpty then none else
    let reason :=
      if needs.length == 1 then "its conclusion is true in each situation."
      else if idle.length == 1 then "its other premises entail its conclusion."
      else "for each of them, the other premises of the step entail its conclusion."
    some <| fault doc found reading step "LOG-IDLE" .note
      (s!"{lead step alt} step {if alt.isSome then "" else s!"{step.id} "}does not need its " ++
       s!"premise{if idle.length == 1 then "" else "s"} {joined idle}: {reason}")
      (("props", .texts idle) :: altEvidence alt)

/-- The finding of `LOG-CIRCULAR` for a valid step with a conclusion that repeats the
premises `repeated`. With `alt`, the step is valid with the forms of this alternative. -/
private def repeatFinding (doc : Doc) (found : Asked) (reading : Reading) (step : Arg.Step)
    (repeated : List String) (alt : Option Alternative := none) : Option Finding :=
  if repeated.isEmpty then none else
    let one := repeated.length == 1
    let conclusion :=
      s!"{lead step alt} conclusion {step.concl}" ++
      (if alt.isSome then "" else s!" of the step {step.id}")
    some <| faultAt (conclusionPlace doc found reading step) doc found reading step
      "LOG-CIRCULAR" .note
      ((if repeated.contains step.concl then s!"{conclusion} is one of its premises."
        else
          s!"{conclusion} says what its premise{if one then "" else "s"} {joined repeated} " ++
          s!"say{if one then "s" else ""}: the {if one then "two" else "forms"} have one form.") ++
       s!" The step is {if alt.isSome then "then " else ""}valid, and it gives no new support " ++
       "to its conclusion.")
      (("props", .texts repeated) :: altEvidence alt)

/-- The findings of `LOG-CIRCULAR` for the valid steps of a reading that form a circle: each
step of the circle has a premise that another step of the circle concludes. A circle has one
finding, at the conclusion of its first step. -/
private def circleFindings (doc : Doc) (found : Asked) (reading : Reading)
    (results : List StepResult) : List Finding :=
  let valid := (results.filter fun result =>
    (result.verdict?.map (·.isValid)).getD false).map (·.step)
  let uses := valid.map fun step =>
    (step.id, (valid.filter fun other =>
      other.id != step.id && step.prems.contains other.concl).map (·.id))
  (circles uses).filterMap fun circle =>
    (circle.head?.bind fun first => valid.find? (·.id == first)).map fun step =>
      faultAt (conclusionPlace doc found reading step) doc found reading step
        "LOG-CIRCULAR" .note
        (s!"The steps {joined circle} form a circle: each of them has a premise that " ++
         "another of them concludes. The steps are valid, and they give no support to " ++
         "their conclusions.")
        [("steps", .texts circle)]

/-- A liberty as text for the evidence of a finding: its name, and the note of the liberty
`other`. -/
def libertyText : Liberty → String
  | .other note => s!"{Liberty.otherName}: {note}"
  | plain => plain.name

/-- What the bridge premises of the reading do to the gap of a step that is not valid, as
sentences: the number of the premises, and a sentence for each of them, with the premise in
controlled English. A step with no bridge premise has no sentence. -/
private def bridgeSentences (reading : Reading) (result : StepResult) : List String :=
  if result.bridges.isEmpty then [] else
    s!"The reading proposes {counted result.bridges.length "bridge premise"} for the step." ::
    result.bridges.zipIdx.map fun (bridge, index) =>
      let said := s!"ridge premise {index + 1} (\"{Logic.say reading.forms.sig bridge.form}\")"
      match bridge.outcome with
      | .closes => s!"B{said} closes the gap: with it, the step is valid."
      | .trivial =>
        s!"B{said} is the step itself as a premise: it closes the gap for a trivial reason."
      | .clashes => s!"B{said} is inconsistent with the premises of the step."
      | .stays => s!"B{said} does not close the gap."
      | .unknown => s!"The checks do not know if b{said} closes the gap."

/-- The finding of `LOG-GAP` for a step that is not valid, with its countermodel in words:
the things of a situation, its atomic facts, and what is true and false in it. The
countermodel of a modal step is a Kripke model: the worlds of a situation, the letters that
are true in each world, and the worlds that are possible from each world. The message says
too what each bridge premise of the reading does to the gap, and the frame conditions that
the verdict of a modal step assumes. -/
private def gapFinding (doc : Doc) (found : Asked) (reading : Reading) (result : StepResult) :
    Option Finding :=
  result.countermodel?.map fun model =>
    let step := result.step
    let premises := step.prems.eraseDups
    let conclusion := reading.map.propText step.concl
    let situation := " ".intercalate <|
      if result.isModal then Logic.sayKripke reading.forms.sig model
      else Logic.sayModel reading.forms.sig model
    let where_ := if result.isModal then "in one world of one situation" else "in one situation"
    let start :=
      match premises with
      | [] =>
        s!"The conclusion {conclusion} of the step {step.id} is false {where_}, and " ++
        "the step has no premise."
      | [only] =>
        s!"The conclusion {conclusion} of the step {step.id} does not follow from its " ++
        s!"premise {reading.map.propText only}: {where_}, the premise is true and " ++
        "the conclusion is false."
      | _ =>
        s!"The conclusion {conclusion} of the step {step.id} does not follow from its " ++
        s!"premises {joined (premises.map reading.map.propText)}: {where_}, each " ++
        "premise is true and the conclusion is false."
    let texts (outcome : BridgeOutcome) : List String :=
      (result.bridges.filter (·.outcome == outcome)).map (·.text)
    let named (name : String) (found : List String) : List (String × Datum) :=
      if found.isEmpty then [] else [(name, .texts found)]
    fault doc found reading step "LOG-GAP" .error
      (" ".intercalate (start :: situation :: (framesText result.frames).toList ++
        bridgeSentences reading result))
      ([("props", .texts premises), ("verdict", .text "invalid"),
        ("countermodel", .text situation)] ++ framesEvidence result.frames ++
       [("liberties", .texts (result.liberties.map libertyText))] ++
       named "bridges" (texts .closes) ++ named "trivial" (texts .trivial))

/-- The words of a proposition for a finding: the first unit that expresses it, in the order
of the text. -/
def propPlace (doc : Doc) (reading : Reading) (prop : String) : Option Place :=
  ((doc.blocks.flatMap fun block => reading.units.filter fun unit =>
    unit.place.para == block.id && unit.props.contains prop).head?).map (·.place)

/-- The findings of the live alternatives of the forms of a step (step 6). `LOG-ALT`: an
alternative makes valid a step that is not valid, or it makes not valid a step that is
valid. The finding is at the first unit that expresses the proposition of the alternative:
the reading of this unit decides the matter. An alternative that makes the step valid has
the findings of step 4 for its forms too. -/
private def alternativeFindings (doc : Doc) (found : Asked) (reading : Reading)
    (result : StepResult) : List Finding :=
  let step := result.step
  result.alternatives.flatMap fun alt =>
    let nowValid : Option Bool :=
      match result.verdict?, alt.result.verdict with
      | some (.invalid _), .valid _ => some true
      | some (.valid _), .invalid _ => some false
      | _, _ => none
    match nowValid with
    | none => []
    | some valid =>
      let place := (propPlace doc reading alt.prop).orElse fun _ =>
        placeOf doc found reading step
      [faultAt place doc found reading step "LOG-ALT" .warn
        (s!"The step {step.id} is {if valid then "valid" else "not valid"} if " ++
         s!"{reading.map.propText alt.prop} is read as its alternative {alt.number}: " ++
         s!"\"{Logic.say reading.forms.sig alt.form}\". The reader gave this alternative as " ++
         "live.")
        [("prop", .text alt.prop), ("alt", .count alt.number), ("form", .text alt.text),
         ("verdict", .text (verdictName alt.result.verdict))]] ++
      (idleFinding doc found reading step alt.needs (some alt)).toList ++
      (repeatFinding doc found reading step alt.repeats (some alt)).toList

/-- The findings of `LOG-EQUIVOC` for a step that is not valid (step 7): the step is valid
with one symbol for two symbols that the reading gives to one word in two places. The
finding is at the later of the two places in the text. It rests on the reader of the syntax
annotation of each of the two paragraphs too: the lemma of a word is from this annotation. -/
private def equivocFindings (doc : Doc) (found : Asked) (reading : Reading)
    (result : StepResult) : List Finding :=
  let step := result.step
  let order (place : Place) : Nat × Nat :=
    ((doc.paras.findIdx? (·.block.id == place.para)).getD 0, place.span.start)
  let text (place : Place) : String :=
    s!"{place.para} [{place.span.start}, {place.span.stop})"
  result.identified.filterMap fun pair =>
    match pair.result.verdict with
    | .valid _ =>
      let (first, second) := (pair.first, pair.second)
      let (para, word) := order first.place
      let (otherPara, otherWord) := order second.place
      let later :=
        if otherPara < para || (otherPara == para && otherWord < word) then first.place
        else second.place
      some <| faultAt (some later) doc found reading step "LOG-EQUIVOC" .warn
        (s!"The step {step.id} is not valid, and it is valid if the symbols {first.sym} and " ++
         s!"{second.sym} are one symbol. The reading gives the two symbols to the word " ++
         s!"\"{first.lemma}\": {first.sym} at {text first.place}, and {second.sym} at " ++
         s!"{text second.place}. So the step works only if the word means one thing in the " ++
         "two places, and the reading says that it does not.")
        [("symbols", .texts [first.sym, second.sym]), ("lemma", .text first.lemma),
         ("places", .texts [text first.place, text second.place])]
        ([first.place, second.place].filterMap fun place => doc.readerOf place.para)
    | _ => none

/-- The findings of the checks of tier T4 for the result of a step. -/
def findingsOf (doc : Doc) (found : Asked) (reading : Reading) (limits : Logic.Search.Limits)
    (result : StepResult) : List Finding :=
  (inconsistentFinding doc found reading result).toList ++
    (idleFinding doc found reading result.step result.needs).toList ++
    (repeatFinding doc found reading result.step result.repeats).toList ++
    (gapFinding doc found reading result).toList ++
    alternativeFindings doc found reading result ++
    equivocFindings doc found reading result ++
    (unknownFinding doc found reading limits result).toList

/-- The findings of `LOG-DRIFT`: a pair of units that are held to say one thing, where the
forms of the reading say that the second unit says more, says less, or says another thing.
The finding is at the second unit, with a situation for each direction that fails. It rests
on the reading and on the reading of each other reader who gives the two units one
proposition. For forms with a modal operator, a situation is a Kripke model, and the message
has the frame conditions that the answer assumes. -/
private def driftFindings (reading : Reading) (drifts : List Drift) : List Finding :=
  drifts.filterMap fun drift =>
    let (first, second) := (drift.first, drift.second)
    let named (unit : TextUnit) : String := joined unit.props.eraseDups
    let texts (unit : TextUnit) : String :=
      joined (unit.props.eraseDups.map reading.map.propText)
    let situation (start : String) (true_ false_ : TextUnit) (result : Logic.Result) :
        List String :=
      match result.verdict with
      | .invalid model =>
        [s!"{start}, {named true_} is true and {named false_} is false.",
         " ".intercalate <|
           if drift.frames.isEmpty then Logic.sayModel reading.forms.sig model
           else Logic.sayKripke reading.forms.sig model]
      | _ => []
    let why :=
      (if drift.marked then
        [s!"The reading gives the unit {second.id} as a restatement of the unit {first.id}"]
       else []) ++
      (match drift.readers with
       | [] => []
       | [only] => [s!"reader {only} gives one proposition to"]
       | more => [s!"readers {joined more} give one proposition to"]).map fun said =>
        if drift.marked then s!"the {said} the two units"
        else s!"The {said} the units {first.id} and {second.id}"
    let body : Option String :=
      match drift.relation with
      | .stronger =>
        some (s!"the unit {second.id} says more: {texts second} entails {texts first}, and " ++
              s!"{named first} does not entail {named second}.")
      | .weaker =>
        some (s!"the unit {second.id} says less: {texts first} entails {texts second}, and " ++
              s!"{named second} does not entail {named first}.")
      | .unrelated =>
        some (s!"the two units say two things: {texts first} does not entail {texts second}, " ++
              s!"and {named second} does not entail {named first}.")
      | .same | .unknown => none
    body.map fun said =>
      let forward := situation "In one situation" first second drift.forward
      let backward :=
        situation (if forward.isEmpty then "In one situation" else "In another situation")
          second first drift.backward
      let reader := reading.reader.id
      { check := "LOG-DRIFT", severity := .warn, place := some second.place
        message := " ".intercalate
          (s!"{", ".intercalate why}, and with the forms of the reading {said}" ::
            forward ++ backward ++ (framesText drift.frames).toList)
        evidence := [("units", .texts [first.id, second.id]),
                     ("relation", .text drift.relation.name),
                     ("marked", .text (if drift.marked then "yes" else "no")),
                     ("readers", .texts drift.readers)] ++ framesEvidence drift.frames
        repairs := repairsOf "LOG-DRIFT"
        readers := reader :: sortBy (· < ·) ((drift.readers.filter (· != reader)).eraseDups) }

/-- The findings of `LOG-ROUNDTRIP`: a reader who did not write a form says that the form
does not say what its words say (the specification, section 11.8). There is a finding for
each current review with an answer other than `same`, at the first unit that expresses the
proposition. It rests on the reading and on the reading of the reviewer. -/
private def roundtripFindings (doc : Doc) (reading : Reading) (reviews : List Reviewed) :
    List Finding :=
  reviews.filterMap fun found =>
    let review := found.review
    let said : Option String :=
      match review.answer with
      | .same => none
      | .more => some "says more than its words"
      | .less => some "says less than its words"
      | .different => some "says another thing than its words"
    if !found.current then none else
      said.map fun what =>
        let reader := reading.reader.id
        { check := "LOG-ROUNDTRIP", severity := .warn
          place := propPlace doc reading review.prop
          message :=
            s!"The form of {reading.map.propText review.prop} {what}, for the reader " ++
            s!"{found.reviewer}. The form in words: \"{review.say}\"." ++
            (if review.note.isEmpty then "" else s!" The reader says: \"{review.note}\"")
          evidence := [("prop", .text review.prop), ("answer", .text review.answer.name),
                       ("reviewer", .text found.reviewer), ("say", .text review.say)]
          repairs := repairsOf "LOG-ROUNDTRIP"
          readers := reader :: (if found.reviewer == reader then [] else [found.reviewer]) }

/-- What tier T4 knows of a well-formed reading of a document, with the runs of proof files
that the server has. `found` has the obligations of the document, and `others` has the
readings of the other readers. -/
def validityOf (doc : Doc) (found : Asked) (runs : Logic.Runs) (reading : Reading)
    (limits : Logic.Search.Limits := {}) (others : List Reading := []) : Known :=
  let blocked := blockedParas doc found reading
  let steps := resultsOf runs doc reading limits
  let drifts := driftsOf runs limits doc reading others
  let renderings := renderingsOf doc reading
  let reviews := reviewsOf reading renderings others
  { reader := reading.reader.id
    sig := reading.forms.sig
    steps
    commitments := commitmentsOf runs limits doc found reading
    drifts
    renderings
    reviews
    formal := !reading.forms.isEmpty
    blocked
    findings := (steps.flatMap (findingsOf doc found reading limits) ++
        circleFindings doc found reading steps ++ driftFindings reading drifts ++
        roundtripFindings doc reading reviews).filter
      fun finding =>
      !finding.place.any fun place => blocked.any (·.1 == place.para) }

/-- What tier T4 knows of a version of a document: the result of each well-formed reading,
in the order of `readings`. Each finding has the flag for the independence of its readers. -/
def validity (doc : Doc) (found : Asked) (runs : Logic.Runs) (readings : List Reading)
    (limits : Logic.Search.Limits := {}) : List Known :=
  let sound := wellFormed doc.blocks readings
  let each := sound.map fun reading =>
    validityOf doc found runs reading limits (sound.filter (·.reader.id != reading.reader.id))
  (each.zip (flaggedEach readings (each.map (·.findings)))).map fun (one, findings) =>
    { one with findings }

end Baroco.Validity
