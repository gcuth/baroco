import Baroco.Counted
import Baroco.State.Check
import Baroco.Style.Rule
import Baroco.Wire.Annotations
import Baroco.Wire.Lexicon
import Baroco.Wire.Log
import Baroco.Wire.Profile
import Baroco.Wire.Reading

/-!
# The subcommand `check`

`check` runs the checks of a tier on the reading of one reader (the
specification, section 14). This build has tier T3, the coherence of a text:
the checks read what a reader with a profile has at each place of the text,
if the reader takes the text as the reading says. The request names the
reader in the field `reader` and the tiers in the field `tiers`, and it has
the document of a profile in the field `profile`.

The response has the findings in the order of the text. An obligation with
no answer blocks the tier for its paragraph: the response names each such
paragraph in the field `blocked`, with the number of its open obligations,
and it has no finding at the words of such a paragraph. The field `checks`
names the checks of the tier, so that a response with no finding says what
it covers.

The text of a response has a line for each listed finding, and then the
repairs of each check that has a finding among them (the specification,
section 10.2). The record of each finding has its repairs too.

The field `steps` has the labels of the steps of the argument map of the
reading: the label of each step under the attacks of the map, and its label
with the critical questions that the reader raises (the specification,
section 11.2). The text has one line for them, which names each step that is
not `in`.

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

/-- The tiers whose checks `check` runs in this build. -/
def checkTiers : List String := ["T3"]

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

/-- The line of the labels of the steps of a map. A map with no step has no such line. -/
private def stepsLine (steps : List (String × Arg.Label × Arg.Label)) : List String :=
  if steps.isEmpty then [] else
    let first := steps.map fun (step, label, _) => (step, label)
    let second := steps.map fun (step, _, label) => (step, label)
    [s!"Steps: {steps.length}. Under the attacks of the map: {labelText first}. With the " ++
       "critical questions that the reader raises: " ++
       s!"{if second == first then "the same labels" else labelText second}."]

/-- The subcommand `check`. -/
def check : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    (["lexicon", "syntax", "log", "readings", "reader", "tiers", "profile"] ++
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
  let (reading, _) ← reader.readingOf blocks current
  let doc := Doc.of blocks lexicon (Wire.parsesOf layer)
  let known := coherence doc (Oblig.asked doc) profile (current.map (·.1))
  let own := (known.find? (·.reader == reading.reader.id)).getD
    { reader := reading.reader.id, findings := [], blocked := [], steps := [] }
  let found := Style.placedInOrder doc own.findings ++ own.findings.filter (·.place.isNone)
  let entries := log.record blocks found
  let stillOpen := (entries.filter (·.status == .open)).length
  let blockedParas := ", ".intercalate <| own.blocked.map fun (para, count) =>
    s!"{para} ({counted count "open obligation"})"
  let lines :=
    [s!"Checks of tier {", ".intercalate tiers} on the reading of {reading.reader.id}, for " ++
       s!"the profile {profile.name}.",
     scopeLine blocks reading] ++
    (if own.blocked.isEmpty then [] else
      [s!"Not checked: {blockedParas}. Give each answer with reading_put, and call check again."]) ++
    stepsLine own.steps ++
    [s!"Checks: {", ".intercalate checks}.",
     s!"Found: {counted entries.length "finding"}" ++
       (if stillOpen == entries.length then "." else s!"; {stillOpen} open.")] ++
    Wire.findingsLines blocks entries
  let listed := (entries.take Wire.findingLimit).map (·.finding.check)
  let repairLines := (checks.filter listed.contains).map fun check =>
    s!"- {check}: {" ".intercalate (repairsOf check)}"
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
        Json.mkObj
          [("id", step), ("label", label.name), ("with_questions", second.name)]).toArray),
     ("text", ("\n".intercalate lines : String))] ++
    Wire.findingsFields blocks entries entries

end Baroco.Command
