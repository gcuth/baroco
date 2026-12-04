import Baroco.Counted
import Baroco.State.Check
import Baroco.Style.Rule
import Baroco.Validity.Check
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

/-- The verdict of a step as a part of a line of text, with what the verdict rests on, and
with each live alternative that changes the verdict. -/
private def verdictText (result : StepResult) : String :=
  let basis :=
    match result.certificate?, result.stage? with
    | some "table", _ => "truth table"
    | some "script", _ => "proof that Lean checked"
    | some "trivial", _ => "inconsistent premises"
    | some _, _ =>
      let things := (result.countermodel?.map fun (model : Logic.FinModel) => model.n + 1).getD 0
      s!"countermodel with {counted things "thing"}"
    | none, some "unformalised" => "no form"
    | none, some "unsupported" => "modal operator"
    | none, some "pending" => "proof not run"
    | none, _ => "no proof"
  -- The live alternatives that change a verdict from invalid to valid, or from valid to
  -- invalid.
  let changes := result.alternatives.filterMap fun alt =>
    let other := Validity.verdictName alt.result.verdict
    if other != result.verdictName && other != "unknown" && result.verdictName != "unknown" &&
        Validity.certificateOf? alt.result.verdict != some "trivial" &&
        result.certificate? != some "trivial" then
      some s!"; {other} with the alternative {alt.number} of {alt.prop}"
    else none
  s!"{result.step.id} {result.verdictName} ({basis}{"".intercalate changes})"

/-- The line of the commitments of the author: the number of the commitments with a form,
and what the checks know of the consistency of these forms. -/
private def commitmentsLine (known : Validity.Commitments) : String :=
  let basis :=
    match known.consistency with
    | .consistent model => s!"consistent (model with {counted (model.n + 1) "thing"})"
    | .inconsistent .table => "inconsistent (truth table)"
    | .inconsistent .script => "inconsistent (proof that Lean checked)"
    | .unknown .modal => "consistency unknown (modal operator)"
    | .unknown (.pending _) => "consistency unknown (proof not run)"
    | .unknown (.unproved ..) => "consistency unknown (no proof)"
  if known.claims.isEmpty then "Commitments of the author: none with a form."
  else s!"Commitments of the author: {known.claims.length} with a form; {basis}."

/-- What the forms say of a pair of units that are held to say one thing, as a part of a
line of text. -/
private def driftText (drift : Validity.Drift) : String :=
  let (first, second) := (drift.first.id, drift.second.id)
  match drift.relation with
  | .same => s!"{second} says what {first} says"
  | .stronger => s!"{second} says more than {first}"
  | .weaker => s!"{second} says less than {first}"
  | .unrelated => s!"{second} and {first} say two things"
  | .unknown => s!"{second} and {first} have no answer"

/-- The lines of tier T4 about what it knows of a reading: the verdict of each step that the
text presents as necessary, the consistency of the commitments of the author, the pairs of
units that are held to say one thing, and the number of the proof files that the answers
wait for. A reading with no such pair has no line for them. -/
private def verdictLines (known : Validity.Known) : List String :=
  let awaited := known.awaited.eraseDups.length
  [if known.steps.isEmpty then "Verdicts: no step of the map has the mode deductive."
   else s!"Verdicts: {", ".intercalate (known.steps.map verdictText)}.",
   commitmentsLine known.commitments] ++
  (if known.drifts.isEmpty then [] else
    [s!"Restatements: {"; ".intercalate (known.drifts.map driftText)}."]) ++
  (if awaited == 0 then [] else [s!"Proof files with no run: {awaited}."])

/-- The subcommand `check`. -/
def check : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    (["lexicon", "syntax", "log", "readings", "reader", "tiers", "profile", "proofs"] ++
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
    ((logic.map verdictLines).getD []) ++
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
      [("commitments", Wire.commitmentsJson found.commitments),
       ("restated", Wire.restatedJson found.drifts),
       ("prove", Wire.proveJson found.awaited)]).getD []) ++
    [("text", (("\n".intercalate lines : String) : Json))] ++
    Wire.findingsFields blocks entries entries

end Baroco.Command
