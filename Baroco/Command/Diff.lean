import Baroco.Counted
import Baroco.Oblig.Gen
import Baroco.Read.Check
import Baroco.Wire.Annotations
import Baroco.Wire.Comparison
import Baroco.Wire.Intent
import Baroco.Wire.Lexicon
import Baroco.Wire.Log

/-!
# The `diff` subcommand

`diff` compares two sides of a version: the readings of two readers, or the author's intent sheet
and one reader's reading. The fields `a` and `b` name the sides, each either a reader with a
reading or the word `intent` for the sheet. Both sides may name the same reader: the comparison
then returns the live alternatives of that reading. Two readers are compared in the order of
their names, so swapping `a` and `b` returns the same comparison. A malformed reading takes no
part in a comparison.

For every kind of item, the response reports the agreement: how many items a rule compares, and
on how many of them the sides agree. Every item on which the sides differ is a finding of the
check `DIFF-<KIND>`, with what each side says. An answer with a live alternative is a finding
too, because it rests on one reader's reading alone. Finding ids come from the findings log: the
request carries the log, and the response's `append` field contains the new records. A finding
carries the same flags as in the version's report, because `not-independent` and `corroborated`
depend on every reading of the version.

The request may name kinds, in which case the response contains only items of those kinds.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source
open Baroco.Oblig
open Baroco.Read

/-- A side of a comparison. -/
private inductive Side where
  /-- The intent sheet. -/
  | sheet (intent : Intent)
  /-- A reader's reading. -/
  | reading (reading : Reading)

/-- Item kinds that a request can name: the kinds that a rule compares, and every other kind of
obligation with an answer, for its live alternatives. -/
def diffKinds : List String :=
  itemKinds ++ ((Kind.all.filter fun kind => kind != .unit && !hasRule kind).map (·.name))

/-- Parses the side named by the request field `name`. `blocks` are the document's blocks. -/
private def side (fields : Wire.Fields) (name : String) (blocks : List Block)
    (current : List (Reading × List ParaId)) (sheet : Option Intent) : Wire.Decoded Side := do
  let cursor ← fields.required name
  let text ← cursor.string
  if text == sheetName then
    match sheet with
    | some intent => pure (.sheet intent)
    | none => throw ⟨"no-intent",
        "The version has no intent sheet. Call intent_put first, or compare the readings of " ++
        "two readers."⟩
  else
    pure (.reading (← cursor.readingOf blocks current).1)

/-- Parses the `kinds` field of a request and returns the kinds in the order of `diffKinds`.
Without the field, the result is every kind. -/
private def kindsOf (fields : Wire.Fields) : Wire.Decoded (List String) :=
  match fields.optional "kinds" with
  | none => pure diffKinds
  | some cursor => do
    let items ← cursor.array
    let names ← items.mapM fun item => do
      let name ← item.string
      unless diffKinds.contains name do
        item.mustBe (Wire.alternatives diffKinds)
      pure name
    if names.isEmpty then
      throw <| Wire.badRequest s!"The field \"{cursor.path}\" must name one kind at least."
    for (item, index) in items.zipIdx do
      let name := names.getD index ""
      if (names.take index).contains name then
        throw <| Wire.badRequest s!"The field \"{item.path}\" repeats the kind \"{name}\"."
    pure (diffKinds.filter names.contains)

/-- The `diff` subcommand. -/
def diff : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    (["lexicon", "syntax", "log", "readings", "intent", "a", "b", "kinds"] ++
      Wire.documentFields)
  let document ← fields.document
  let lexicon ← fields.lexicon
  let layer := Wire.currentAnnotations document.blocks (← fields.annotations document)
  let log ← fields.log
  let current := Wire.currentReadings document.blocks (← fields.readings)
  let readings := current.map (·.1)
  let sheet := (Wire.currentIntent document.blocks (← fields.storedIntent)).map (·.1)
  let kinds ← kindsOf fields
  let blocks := document.blocks
  let first ← side fields "a" blocks current sheet
  let second ← side fields "b" blocks current sheet
  let doc := Doc.of blocks lexicon (Wire.parsesOf layer)
  let asked := Oblig.asked doc
  let obligations := asked.obligations
  let whole ← match first, second with
    | .sheet _, .sheet _ =>
      throw <| Wire.badRequest <|
        "The fields \"a\" and \"b\" must not both be \"intent\": compare the intent sheet " ++
        "with the reading of a reader."
    | .sheet intent, .reading reading | .reading reading, .sheet intent =>
      pure (compareSheet blocks obligations intent reading)
    | .reading one, .reading other =>
      pure <| if one.reader.id ≤ other.reader.id then compareReadings blocks obligations one other
        else compareReadings blocks obligations other one
  let comparison := whole.ofKinds kinds
  let readers := readings.filter fun reading =>
    reading.reader.id == comparison.first || reading.reader.id == comparison.second
  let open_ := (readers.flatMap (liveFindings blocks obligations)).filter fun finding =>
    kinds.any fun kind => finding.check == s!"DIFF-{kind}"
  -- The version's findings carry the flags, and every finding of this comparison is among
  -- them, so take each finding from there.
  let known := (uptake doc asked sheet readings).findings
  let mine := (comparison.findings ++ open_).map fun finding =>
    (known.find? finding.isSame).getD finding
  let entries := log.record blocks (Style.placedInOrder doc mine)
  let stillOpen := (entries.filter (·.status == .open)).length
  let unaligned :=
    if comparison.firstOnly + comparison.secondOnly == 0 || !kinds.contains Kind.unit.name
    then []
    else if comparison.first == sheetName then
      [s!"Claims of the sheet with a place and no aligned unit: {comparison.firstOnly}."]
    else
      [s!"Units with no aligned unit: {comparison.firstOnly} of {comparison.first}, " ++
       s!"{comparison.secondOnly} of {comparison.second}."]
  let lines :=
    [s!"Comparison of {comparison.sidesText}.",
     s!"Agreement: {comparison.agreementText kinds}."] ++ unaligned ++
    [s!"Contested: {counted entries.length "finding"}" ++
       (if stillOpen == entries.length then "." else s!"; {stillOpen} open.")] ++
    Wire.findingsLines blocks entries
  pure <| Json.mkObj <|
    Wire.comparisonFields comparison kinds ++ [("text", ("\n".intercalate lines : Json))] ++
    Wire.findingsFields blocks entries entries

end Baroco.Command
