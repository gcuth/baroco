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
# Validity checks: tier T4

Tier T4 reads one reader's reading: the steps of its argument map that the text presents as
necessary, and the forms of their propositions. `validityOf` computes what the tier knows of
one reading, and `validity` does so for every reading of a version.

* A reading that is not well-formed takes no part in the tier.
* An unanswered obligation blocks the tier for its paragraph, as it blocks tier T3: the tier
  reports no finding at the words of such a paragraph. The result still carries the verdict
  of every step.
* A finding sits at the words of its step's marker, the connective that signals the step. A
  step without a marker has its findings at the last unit that expresses its conclusion.
  `LOG-CIRCULAR` is about what the conclusion says, so its finding sits at the last unit that
  expresses the conclusion, and at the marker only if the conclusion has no unit.
* Every finding carries the independence flag of its readers (`Baroco.Read.Flag`).

The checks:

* `LOG-INCONSISTENT`, an error: the premises of a step are inconsistent. The step is valid for
  a trivial reason and gives its conclusion no support.
* `LOG-IDLE`, a note: the conclusion of a valid step does not need one of its premises,
  because the other premises entail it.
* `LOG-CIRCULAR`, a note: the conclusion of a valid step is one of its premises or has the
  form of one; or valid steps form a circle, in which every step has a premise that another
  step of the circle concludes. A step whose conclusion repeats a premise gets no `LOG-IDLE`
  finding.
* `LOG-GAP`, an error: a step is invalid. The finding gives the countermodel in words: a
  situation in which every premise is true and the conclusion is false. It also reports what
  each bridge premise of the reading does to the gap: the premise closes it, closes it for a
  trivial reason, is inconsistent with the step's premises, or does not close it.
* `LOG-ALT`, a warning: a live alternative form of a proposition changes a step's verdict.
  With this alternative and the first form of every other proposition, an invalid step
  becomes valid, or a valid step becomes invalid. An alternative that makes the step valid
  also gets `LOG-IDLE` and `LOG-CIRCULAR` findings for its forms.
* `LOG-EQUIVOC`, a warning: an invalid step becomes valid when two symbols that the reading
  ties to the same word at two places are merged into one. The step works only if the word
  means the same thing in both places, and the reading says that it does not.
* `LOG-DRIFT`, a warning: two units are held to say the same thing, and the reading's forms
  say that the second says more, says less or says something else
  (`Baroco/Validity/Drift.lean`).
* `LOG-ROUNDTRIP`, a warning: a reader who did not write a form says that the form says more
  than its words, less, or something else (`Baroco/Validity/Rendering.lean`).
* `LOG-UNKNOWN`, a note: a step that the text presents as necessary has no verdict. The
  message names the stage at which the procedure stopped: a proposition has no form, the step
  has a modal operator that the checks do not read, the step's proof file has not been run,
  or the search and the run found no answer.

All the repairs live in one table (`repairs`), as they do for tier T3.
-/

namespace Baroco.Validity

open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report

/-- The repairs for every tier T4 check: the check id, and what an author or reader can do
about one of its findings. -/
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

/-- The repairs for a tier T4 check. -/
def repairsOf (check : String) : List String := (repairs.lookup check).getD []

/-- The ids of the tier T4 checks, in the order of the repairs table. -/
def checks : List String := repairs.map (·.1)

/-- What tier T4 knows of one reader's reading. -/
structure Known where
  /-- The reader. -/
  reader : String
  /-- The signature of the reading's forms. -/
  sig : Logic.Signature := {}
  /-- The findings of the checks, except those at the words of a blocked paragraph. -/
  findings : List Finding
  /-- What the tier knows of every step that the text presents as necessary, in map order. -/
  steps : List StepResult
  /-- What the tier knows of the author's commitments. -/
  commitments : Commitments
  /-- What the tier knows of the pairs of units held to say the same thing. -/
  drifts : List Drift := []
  /-- Every form of the reading in words, with the units of its proposition: what a reader
  needs to review the forms. -/
  renderings : List Rendering := []
  /-- The other readers' reviews of the reading's forms. -/
  reviews : List Reviewed := []
  /-- Whether the reading has any forms: a symbol, a form or a bridge premise. The tier has
  nothing to check in a reading without them. -/
  formal : Bool := false
  /-- The paragraphs that an open obligation blocks for the reading, each with its number of
  unanswered obligations. No finding sits at their words. -/
  blocked : List (ParaId × Nat) := []
  deriving DecidableEq, Repr

/-- The logic's verdicts, for labelling the steps: a step with the verdict `valid` has a
certificate of its validity, and a step that the logic refutes has a countermodel. A step
without a verdict is in neither list. -/
def Known.verdicts (known : Known) : Arg.Verdicts :=
  let named (name : String) : List String :=
    (known.steps.filter (·.verdictName == name)).map (·.step.id)
  { valid := named "valid", invalid := named "invalid" }

/-- What the logic knows of the reading, for the tier T3 checks: the step verdicts, and the
author's commitments if the logic refutes them. -/
def Known.proved (known : Known) : State.Proved :=
  { verdicts := known.verdicts, clash := known.commitments.clash? }

/-- The proof files that the result waits for, each given as its premises and conclusion:
those of the steps, the file for the author's commitments, and those of the pairs of units
held to say the same thing. -/
def Known.awaited (known : Known) : List (List Logic.Form × Logic.Form) :=
  known.steps.flatMap (·.awaited known.sig) ++
    (known.commitments.awaited known.sig).toList ++
    known.drifts.flatMap (·.awaited known.sig)

/-- What the logic knows of a reading, for the tier T3 checks: its reader's result in
`known`. A reading that is not well-formed has no result. -/
def provedOf (known : List Known) (reading : Reading) : State.Proved :=
  ((known.find? (·.reader == reading.reader.id)).map (·.proved)).getD {}

/-- The obligation for a step's marker, if the step has a marker and the document has that
obligation. -/
def markerOf (found : Asked) (step : Arg.Step) : Option Obligation :=
  step.marker.bind fun key => found.obligations.find? (·.key == key)

/-- Where a logic finding about a step sits: the words of its marker or, for a step without a
marker, the last unit in text order that expresses its conclusion. A step with neither has
no place. -/
def placeOf (doc : Doc) (found : Asked) (reading : Reading) (step : Arg.Step) : Option Place :=
  match markerOf found step with
  | some obligation => some ⟨obligation.para, obligation.span⟩
  | none =>
    ((doc.blocks.flatMap fun block => reading.units.filter fun unit =>
      unit.place.para == block.id && unit.props.contains step.concl).getLast?).map (·.place)

/-- Where a step's conclusion sits: the last unit in text order that expresses it. If no unit
expresses the conclusion, the words of the step's marker. -/
def conclusionPlace (doc : Doc) (found : Asked) (reading : Reading) (step : Arg.Step) :
    Option Place :=
  (placeOf doc { found with raised := {} } reading step).orElse fun _ =>
    placeOf doc found reading step

/-- Builds a tier T4 finding about a step, at the words `place`. It rests on the reading and,
if only a syntax annotation raises the obligation for the step's marker, also on the reader
of that annotation. `alsoBy` lists any other readers it rests on. The finding carries its
check's repairs. -/
private def faultAt (place : Option Place) (doc : Doc) (found : Asked) (reading : Reading)
    (step : Arg.Step) (check : String) (severity : Severity) (message : String)
    (evidence : List (String × Datum)) (alsoBy : List String := []) : Finding :=
  let reader := reading.reader.id
  let others := (annotators doc found.bySyntax (markerOf found step).toList ++ alsoBy).eraseDups
  { check, severity, message, place
    evidence := ("step", .text step.id) :: evidence
    repairs := repairsOf check
    readers := reader :: sortBy (· < ·) (others.filter (· != reader)) }

/-- Builds a tier T4 finding about a step, at the step's words (`placeOf`). -/
private def fault (doc : Doc) (found : Asked) (reading : Reading) (step : Arg.Step) :
    String → Severity → String → List (String × Datum) → Finding :=
  faultAt (placeOf doc found reading step) doc found reading step

/-- Names some propositions as part of a sentence: `the proposition P1`, or
`the propositions P1 and P2`. -/
private def named (props : List String) : String :=
  s!"the proposition{if props.length == 1 then "" else "s"} {joined props}"

/-- What the countermodel search found, as part of a sentence. `exhausted` tells whether the
search covered every domain completely. The models of a modal step are Kripke models, whose
things are worlds. -/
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

/-- The `LOG-UNKNOWN` finding for a step without a verdict. -/
private def unknownFinding (doc : Doc) (found : Asked) (reading : Reading)
    (limits : Logic.Search.Limits) (result : StepResult) : Option Finding :=
  (unknownReason reading limits result).map fun (reason, evidence) =>
    fault doc found reading result.step "LOG-UNKNOWN" .note
      s!"The step {result.step.id} has no verdict: {reason}."
      (("stage", .text (result.stage?.getD "")) :: evidence)

/-- The assumptions of a modal step's verdict, as a sentence: the frame condition of every
modality in its forms. Any other step has no such sentence. -/
def framesText (frames : List (String × Logic.Frame)) : Option String :=
  match frames with
  | [] => none
  | [(name, frame)] =>
    some s!"The verdict assumes the frame condition {frame.name} for the modality {name}."
  | _ =>
    some <| "The verdict assumes these frame conditions: " ++
      joined (frames.map fun (name, frame) => s!"{frame.name} for the modality {name}") ++ "."

/-- The assumptions of a modal step's verdict, as evidence for a finding: the name and frame
condition of every modality in its forms. Any other step has no such evidence. -/
def framesEvidence (frames : List (String × Logic.Frame)) : List (String × Datum) :=
  if frames.isEmpty then [] else
    [("frames", .texts (frames.map fun (name, frame) => s!"{name} {frame.name}"))]

/-- The `LOG-INCONSISTENT` finding for a step whose premises are inconsistent. For a modal
step, the message lists the frame conditions that the verdict assumes. -/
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

/-- The opening of a sentence about a step: `The` for its first forms or, for the forms of an
alternative, words that name that reading followed by `the`. -/
private def lead (step : Arg.Step) : Option Alternative → String
  | none => "The"
  | some alt =>
    s!"On the reading that makes the step {step.id} valid (the alternative {alt.number} of " ++
    s!"{alt.prop}), the"

/-- The evidence that names the alternative behind a finding about an alternative's
forms. -/
private def altEvidence : Option Alternative → List (String × Datum)
  | none => []
  | some alt => [("prop", .text alt.prop), ("alt", .count alt.number)]

/-- The `LOG-IDLE` finding for a valid step with premises that its conclusion does not need.
`needs` holds the answers about premise need from `stepFour`. With `alt`, they are the
answers for the step under that alternative's forms. -/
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

/-- The `LOG-CIRCULAR` finding for a valid step whose conclusion repeats the premises
`repeated`. With `alt`, the step is valid under that alternative's forms. -/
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

/-- The `LOG-CIRCULAR` findings for valid steps of a reading that form a circle, in which
every step has a premise that another step of the circle concludes. Each circle gets one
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

/-- A liberty as text for the evidence of a finding: its name, plus the note for the liberty
`other`. -/
def libertyText : Liberty → String
  | .other note => s!"{Liberty.otherName}: {note}"
  | plain => plain.name

/-- What the reading's bridge premises do to an invalid step's gap, as sentences: one that
counts the premises, then one for each premise, rendered in controlled English. A step
without bridge premises gets no sentences. -/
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

/-- The `LOG-GAP` finding for an invalid step, with its countermodel in words: the things in
a situation, its atomic facts, and what is true and false in it. A modal step's countermodel
is a Kripke model: the worlds of a situation, the letters true in each world, and the worlds
possible from each world. The message also reports what each bridge premise of the reading
does to the gap, and the frame conditions that a modal step's verdict assumes. -/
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

/-- Where a finding about a proposition sits: the first unit in text order that expresses
it. -/
def propPlace (doc : Doc) (reading : Reading) (prop : String) : Option Place :=
  ((doc.blocks.flatMap fun block => reading.units.filter fun unit =>
    unit.place.para == block.id && unit.props.contains prop).head?).map (·.place)

/-- The findings for the live alternatives of a step's forms. `LOG-ALT` reports an
alternative that makes an invalid step valid, or a valid step invalid. The finding sits at
the first unit that expresses the alternative's proposition, because the reading of that
unit decides the matter. An alternative that makes the step valid also gets the `LOG-IDLE`
and `LOG-CIRCULAR` findings for its forms. -/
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

/-- The `LOG-EQUIVOC` findings for an invalid step: the step becomes valid when two symbols
that the reading ties to the same word at two places are merged into one. The finding sits
at the later of the two places. It also rests on the reader of the syntax annotation for
each of the two paragraphs, since the word's lemma comes from that annotation. -/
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

/-- The tier T4 findings for a step's result. -/
def findingsOf (doc : Doc) (found : Asked) (reading : Reading) (limits : Logic.Search.Limits)
    (result : StepResult) : List Finding :=
  (inconsistentFinding doc found reading result).toList ++
    (idleFinding doc found reading result.step result.needs).toList ++
    (repeatFinding doc found reading result.step result.repeats).toList ++
    (gapFinding doc found reading result).toList ++
    alternativeFindings doc found reading result ++
    equivocFindings doc found reading result ++
    (unknownFinding doc found reading limits result).toList

/-- The `LOG-DRIFT` findings: pairs of units held to say the same thing, where the reading's
forms say that the second unit says more, says less, or says something else. The finding
sits at the second unit, with a situation for each direction that fails. It rests on the
reading and on the reading of every other reader who gives both units one proposition. For
forms with a modal operator, a situation is a Kripke model, and the message lists the frame
conditions that the answer assumes. -/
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

/-- The `LOG-ROUNDTRIP` findings: a reader who did not write a form says that the form does
not say what its words say. Every current review with an answer other than `same` yields a
finding, at the first unit that expresses the proposition. It rests on the reading and on
the reviewer's reading. -/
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

/-- What tier T4 knows of a well-formed reading, given the runs of proof files that the
server holds. `found` holds the document's obligations, and `others` the other readers'
readings. -/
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

/-- What tier T4 knows of a version of a document: the result for every well-formed reading,
in the order of `readings`. Every finding carries the independence flag of its readers. -/
def validity (doc : Doc) (found : Asked) (runs : Logic.Runs) (readings : List Reading)
    (limits : Logic.Search.Limits := {}) : List Known :=
  let sound := wellFormed doc.blocks readings
  let each := sound.map fun reading =>
    validityOf doc found runs reading limits (sound.filter (·.reader.id != reading.reader.id))
  (each.zip (flaggedEach readings (each.map (·.findings)))).map fun (one, findings) =>
    { one with findings }

end Baroco.Validity
