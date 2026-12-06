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
# The `check` subcommand

`check` runs the checks of the requested tiers on one reader's reading. The request names the
reader in `reader` and the tiers in `tiers`, and carries a profile document in `profile`.

* Tier T3 is coherence: the checks track the state of a reader with the profile at each place
  in the text, assuming that the reader takes the text as the reading says.
* Tier T4 is validity: the checks read the forms of the propositions in every step that the
  text presents as necessary, and give each such step a verdict (`Baroco.Validity`).

The response lists the findings in text order. An obligation without an answer blocks the tiers
for its paragraph: the response names every such paragraph in `blocked`, with its number of open
obligations, and reports no finding on its words. The `checks` field names the checks of the
requested tiers, so that a response without findings still says what it covers.

The response text has one line per listed finding, followed by the repairs of every check that
has a listed finding. The record of each finding carries its repairs too.

The `steps` field contains the labels of the steps in the reading's argument map: each step's
label under the map's attacks, and its label once the critical questions that the reader raises
are added. The text has one line for these, which names every step that is not `in`. With tier
T4, the record of a step that the text presents as necessary also carries its verdict, and the
text has a line with the verdicts.

The executable starts no process. A verdict may need a proof that Lean checks: a T4 response
lists in `prove` the proof files that its verdicts wait for, and the request carries in `proofs`
the runs of proof files that the server holds (`Baroco.Wire.Proofs`). A step that still waits
for a proof gets the verdict `unknown`.

Finding ids come from the findings log: the request carries the log, and the response's `append`
field contains the new records. Every finding carries the independence flag of its readers, as
in the version's report.

A malformed reading takes no part in either tier.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.State
open Baroco.Validity (StepResult)

/-- Tiers whose checks `check` runs. -/
def checkTiers : List String := ["T3", "T4"]

/-- Parses the `tiers` field of a request: at least one tier, none named twice. Returns the
tiers in the order of `checkTiers`. -/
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

/-- Parses the `steps` field of a request, without duplicates. If the field is present, the
response asks only for the proof files of these steps; if it is missing, the result is
`none`. -/
private def stepsOf (fields : Wire.Fields) : Wire.Decoded (Option (List String)) :=
  match fields.optional "steps" with
  | none => pure none
  | some cursor => do
    let ids ← (← cursor.array).mapM (·.id)
    pure (some ids.eraseDups)

/-- The line with the labels of a map's steps, or no line for a map without steps. The line also
names the steps in `refuted`, which the logic refutes: such a step is out before labelling
starts. -/
private def stepsLine (steps : List (String × Arg.Label × Arg.Label)) (refuted : List String) :
    List String :=
  if steps.isEmpty then [] else
    let first := steps.map fun (step, label, _) => (step, label)
    let second := steps.map fun (step, _, label) => (step, label)
    [s!"Steps: {steps.length}. Under the attacks of the map: {Arg.labelText first}. With the " ++
       "critical questions that the reader raises: " ++
       s!"{if second == first then "the same labels" else Arg.labelText second}." ++
       (if refuted.isEmpty then "" else s!" A step that is not valid is out: {joined refuted}.")]

/-- Lines that render a reading's forms in words: the number of forms and, for every
proposition, its units with their words, the form in controlled English, and the answers of its
current reviews. A final line names the reviews that were made for another form. A reading
without forms gets no lines. -/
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

/-- The `check` subcommand. -/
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
  -- Tier T4 results for every reading, computed first because the T3 labelling reads the
  -- verdicts.
  let known := Validity.validity doc asked (Wire.runsOf proofs) readings
  let own := ((coherence doc asked profile readings (Validity.provedOf known)).find?
    (·.reader == reading.reader.id)).getD
    { reader := reading.reader.id, findings := [], blocked := [], steps := [] }
  -- The response includes the T4 findings and verdicts only if the request names tier T4.
  let logic := if tiers.contains "T4" then known.find? (·.reader == reading.reader.id)
    else none
  let results := (logic.map (·.steps)).getD []
  -- Proof files the response asks for: those of the steps named in `steps`, or otherwise every
  -- file that a T4 result waits for.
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
      | none =>
        pure ((found.steps.filter (ids.contains ·.step.id)).flatMap (·.awaited found.sig))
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
