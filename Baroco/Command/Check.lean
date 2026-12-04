import Baroco.Counted
import Baroco.State.Check
import Baroco.Style.Rule
import Baroco.Validity.Text
import Baroco.Wire.Annotations
import Baroco.Wire.Lexicon
import Baroco.Wire.Log
import Baroco.Wire.Profile
import Baroco.Wire.Proofs
import Baroco.Wire.Reading

/-!
# The subcommand `check`

`check` runs the checks of some tiers on the reading of one reader (the
specification, section 14). The request names the reader in the field
`reader` and the tiers in the field `tiers`, and it has the document of a
profile in the field `profile`.

* Tier T3 is the coherence of a text: the checks read what a reader with a
  profile has at each place of the text, if the reader takes the text as the
  reading says.
* Tier T4 is the validity of the steps: the checks read the forms of the
  propositions of each step that the text presents as necessary, and give
  the step a verdict (`Baroco.Validity`).

The response has the findings in the order of the text. An obligation with
no answer blocks the tiers for its paragraph: the response names each such
paragraph in the field `blocked`, with the number of its open obligations,
and it has no finding at the words of such a paragraph. The field `checks`
names the checks of the tiers, so that a response with no finding says what
it covers.

The text of a response has a line for each listed finding, and then the
repairs of each check that has a finding among them (the specification,
section 10.2). The record of each finding has its repairs too.

The field `steps` has the labels of the steps of the argument map of the
reading: the label of each step under the attacks of the map, and its label
with the critical questions that the reader raises (the specification,
section 11.2). The text has one line for them, which names each step that is
not `in`. With tier T4, the record of a step that the text presents as
necessary has its verdict too, and the text has a line with the verdicts.

The executable starts no process. A verdict can need a proof that Lean
checks: the response of tier T4 has the proof files that the verdicts wait
for in its field `prove`, and the request has the runs of proof files that
the server has in its field `proofs` (`Baroco.Wire.Proofs`). A step that
waits for a proof has the verdict `unknown`.

A finding has its id from the findings log: the request holds the log, and
the field `append` of the response holds the new records. It has the flag
for the independence of its readers, as in the report of the version.

A reading with a fault of its form has no part in the tier.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.State
open Baroco.Validity (StepResult)

/-- The tiers whose checks `check` runs in this build. -/
def checkTiers : List String := ["T3", "T4"]

/-- The tiers in the field `tiers` of a request: one tier or more, each named once. -/
private def tiersOf (fields : Wire.Fields) : Wire.Decoded (List String) := do
  let cursor ← fields.required "tiers"
  let items ← cursor.array
  let names ← items.mapM fun item => do
    let name ← item.string
    unless checkTiers.contains name do
      item.mustBe (Wire.alternatives checkTiers)
    pure name
  if names.isEmpty then
    throw <| Wire.badRequest s!"The field \"{cursor.path}\" must name one tier at least."
  for (item, index) in items.zipIdx do
    let name := names.getD index ""
    if (names.take index).contains name then
      throw <| Wire.badRequest s!"The field \"{item.path}\" repeats the tier \"{name}\"."
  pure (checkTiers.filter names.contains)

/-- The steps that a request names in its field `steps`, each one time: the response then
asks only for the proof files of these steps. A request with no such field names none. -/
private def stepsOf (fields : Wire.Fields) : Wire.Decoded (Option (List String)) :=
  match fields.optional "steps" with
  | none => pure none
  | some cursor => do
    let ids ← (← cursor.array).mapM (·.id)
    pure (some ids.eraseDups)

/-- The labels of some steps as a part of a sentence: each step that is not `in` with its
label, as in `s2 out, s4 undecided; each other step is in`. -/
private def labelText (labels : List (String × Arg.Label)) : String :=
  let named := (labels.filter (·.2 != .accepted)).map fun (step, label) =>
    s!"{step} {label.name}"
  if named.isEmpty then "each step is in"
  else ", ".intercalate named ++
    (if named.length == labels.length then "" else "; each other step is in")

/-- The line of the labels of the steps of a map. A map with no step has no such line. The
line names the steps `refuted` that the logic refutes: such a step is out before the
labelling starts. -/
private def stepsLine (steps : List (String × Arg.Label × Arg.Label)) (refuted : List String) :
    List String :=
  if steps.isEmpty then [] else
    let first := steps.map fun (step, label, _) => (step, label)
    let second := steps.map fun (step, _, label) => (step, label)
    [s!"Steps: {steps.length}. Under the attacks of the map: {labelText first}. With the " ++
       "critical questions that the reader raises: " ++
       s!"{if second == first then "the same labels" else labelText second}." ++
       (if refuted.isEmpty then "" else s!" A step that is not valid is out: {joined refuted}.")]

/-- The lines of the forms of a reading in words: the number of the forms, and for each
proposition its units with their words, the form in controlled English, and the answers of
the current reviews. A last line names the reviews that are for another form. A reading with
no form has no such line. -/
private def renderingLines (blocks : List Source.Block) (known : Validity.Known) : List String :=
  let renderings := known.renderings
  let stale := (known.reviews.filter (!·.current)).map fun found =>
    s!"{found.reviewer} of {found.review.prop}"
  if renderings.isEmpty then [] else
    s!"Forms in words: {renderings.length}." ::
    (renderings.map fun rendering =>
      let places := match rendering.units with
        | [] => "in no unit"
        | units =>
          "; ".intercalate (units.map fun (unit : Read.TextUnit) =>
            Read.placeText blocks unit.place)
      let answers := (known.reviews.filter fun found =>
        found.current && found.review.prop == rendering.prop).map fun found =>
          s!"{found.reviewer} {found.review.answer.name}"
      s!"- {rendering.prop}, {places}: {rendering.say}." ++
      (if answers.isEmpty then "" else s!" Reviews: {", ".intercalate answers}.")) ++
    (if stale.isEmpty then [] else
      [s!"Reviews of another form: {", ".intercalate stale}. A review is for the words that " ++
       "its reader read: review the new form."])

/-- The subcommand `check`. -/
def check : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    (["lexicon", "syntax", "log", "readings", "reader", "tiers", "profile", "proofs", "steps"] ++
      Wire.documentFields)
  let document ← fields.document
  let lexicon ← fields.lexicon
  let layer := Wire.currentAnnotations document.blocks (← fields.annotations document)
  let log ← fields.log
  let blocks := document.blocks
  let current := Wire.currentReadings blocks (← fields.readings)
  let reader ← fields.required "reader"
  let tiers ← tiersOf fields
  let profile ← fields.profile
  let proofs ← fields.proofs
  let steps ← stepsOf fields
  let (reading, _) ← reader.readingOf blocks current
  let doc := Doc.of blocks lexicon (Wire.parsesOf layer)
  let asked := Oblig.asked doc
  let readings := current.map (·.1)
  -- What tier T4 knows of each reading: the labelling of tier T3 reads the verdicts.
  let known := Validity.validity doc asked (Wire.runsOf proofs) readings
  let own := ((coherence doc asked profile readings (Validity.provedOf known)).find?
    (·.reader == reading.reader.id)).getD
    { reader := reading.reader.id, findings := [], blocked := [], steps := [] }
  -- The findings and the verdicts of tier T4 are in the response if the request names this
  -- tier.
  let logic := if tiers.contains "T4" then known.find? (·.reader == reading.reader.id)
    else none
  let results := (logic.map (·.steps)).getD []
  -- The proof files that the response asks for: those of the steps of the field `steps`, or
  -- each file that an answer of the tier waits for.
  let wanted ← match logic, steps with
    | none, _ => pure []
    | some found, none => pure found.awaited
    | some found, some ids =>
      match ids.find? fun id => !found.steps.any (·.step.id == id) with
      | some id =>
        throw ⟨"unknown-step",
          s!"The reading of the reader \"{reading.reader.id}\" has no step \"{id}\" that the " ++
          "text presents as necessary. " ++
          (if found.steps.isEmpty then "The map has no such step."
           else s!"Such steps are: {", ".intercalate (found.steps.map (·.step.id))}.")⟩
      | none => pure ((found.steps.filter (ids.contains ·.step.id)).flatMap (·.awaited))
  let wantedLine := match logic, steps with
    | some _, some ids =>
      let named := match ids with
        | [] => "no step"
        | [only] => s!"the step {only}"
        | more => s!"the steps {joined more}"
      [s!"Proof files of {named} with no run: {wanted.eraseDups.length}. The response asks " ++
       "for these files only."]
    | _, _ => []
  let checks := (if tiers.contains "T3" then checks else []) ++
    (if logic.isSome then Validity.checks else [])
  let all := (if tiers.contains "T3" then own.findings else []) ++
    (logic.map (·.findings)).getD []
  let found := Style.placedInOrder doc all ++ all.filter (·.place.isNone)
  let entries := log.record blocks found
  let stillOpen := (entries.filter (·.status == .open)).length
  let blockedParas := ", ".intercalate <| own.blocked.map fun (para, count) =>
    s!"{para} ({counted count "open obligation"})"
  let lines :=
    [s!"Checks of {if tiers.length == 1 then "tier" else "the tiers"} {joined tiers} on the " ++
       s!"reading of {reading.reader.id}, for the profile {profile.name}.",
     scopeLine blocks reading] ++
    (if own.blocked.isEmpty then [] else
      [s!"Not checked: {blockedParas}. Give each answer with reading_put, and call check again."]) ++
    stepsLine own.steps (Validity.provedOf known reading).verdicts.invalid ++
    ((logic.map fun found =>
      found.lines ++ wantedLine ++ renderingLines blocks found).getD []) ++
    [s!"Checks: {", ".intercalate checks}.",
     s!"Found: {counted entries.length "finding"}" ++
       (if stillOpen == entries.length then "." else s!"; {stillOpen} open.")] ++
    Wire.findingsLines blocks entries
  let listed := (entries.take Wire.findingLimit).map (·.finding.check)
  let repairLines := (checks.filter listed.contains).map fun check =>
    s!"- {check}: {" ".intercalate (repairsOf check ++ Validity.repairsOf check)}"
  let lines := lines ++ (if repairLines.isEmpty then [] else "Repairs:" :: repairLines)
  let texts (items : List String) : Json :=
    Json.arr (items.map fun (item : String) => (item : Json)).toArray
  pure <| Json.mkObj <|
    [("reader", (reading.reader.id : Json)),
     ("profile", profile.name),
     ("tiers", texts tiers),
     ("checks", texts checks),
     ("scope", texts ((readParas blocks reading).map (·.toString))),
     ("blocked", Json.arr (own.blocked.map fun (para, count) =>
        Json.mkObj [("para", para.toString), ("open", count)]).toArray),
     ("steps", Json.arr (own.steps.map fun (step, label, second) =>
        Json.mkObj <|
          [("id", (step : Json)), ("label", label.name), ("with_questions", second.name)] ++
          ((results.find? (·.step.id == step)).map Wire.verdictFields).getD []).toArray)] ++
    ((logic.map fun found =>
      [("renderings", Wire.renderingsJson blocks found.renderings found.reviews),
       ("stale_reviews", Wire.staleReviewsJson found.reviews),
       ("commitments", Wire.commitmentsJson found.commitments),
       ("restated", Wire.restatedJson found.drifts),
       ("prove", Wire.proveJson wanted)]).getD []) ++
    [("text", (("\n".intercalate lines : String) : Json))] ++
    Wire.findingsFields blocks entries entries

end Baroco.Command
