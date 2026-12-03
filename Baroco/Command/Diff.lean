import Baroco.Counted
import Baroco.Oblig.Gen
import Baroco.Read.Check
import Baroco.Wire.Annotations
import Baroco.Wire.Comparison
import Baroco.Wire.Intent
import Baroco.Wire.Lexicon
import Baroco.Wire.Log

/-!
# The subcommand `diff`

`diff` compares two sides of a version (the specification, section 9.4): the
readings of two readers, or the intent sheet of the author and the reading of
a reader. The fields `a` and `b` name the sides: the name of a reader with a
reading, or the word `intent` for the sheet. A reader can be the two sides:
the comparison then gives the live alternatives of its reading. Two readers
are compared in the order of their names, so each order of the request gives
the same comparison. A reading with a fault of its form takes no part in a
comparison.

The response has the agreement for each kind of item: the number of items
that a rule compares, and the number of them in which the sides agree. Each
item in which the sides differ is a finding of the check `DIFF-<KIND>`, with
what each side says. An answer of a reader with a live alternative is a
finding too: it rests on the reading of this reader alone. A finding has its
id from the findings log: the request holds the log, and the field `append`
of the response holds the new records. It has the flags that it has in the
report of the version: `not-independent` and `corroborated` are facts about
each reading of the version.

The request can name kinds. The response then has the items of these kinds
only.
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
  /-- The reading of a reader. -/
  | reading (reading : Reading)

/-- The kinds of items that a request can name: the kinds with a rule, and each other kind
of obligation with an answer, for its live alternatives. -/
def diffKinds : List String :=
  itemKinds ++ ((Kind.all.filter fun kind => kind != .unit && !hasRule kind).map (·.name))

/-- The side that the field `name` of a request names. `blocks` are the blocks of the
document. -/
private def side (fields : Wire.Fields) (name : String) (blocks : List Block)
    (readings : List Reading) (sheet : Option Intent) : Wire.Decoded Side := do
  let cursor ← fields.required name
  let text ← cursor.string
  if text == sheetName then
    match sheet with
    | some intent => pure (.sheet intent)
    | none => throw ⟨"no-intent",
        "The version has no intent sheet. Call intent_put first, or compare the readings of " ++
        "two readers."⟩
  else
    let reader ← cursor.reader
    match readings.find? (·.reader.id == reader) with
    | some reading =>
      unless (validate blocks reading).isEmpty do
        throw ⟨"bad-reading",
          s!"The reading of the reader \"{reader}\" has a fault of its form. Call report " ++
          "for its findings, and send the reading again with reading_put."⟩
      pure (.reading reading)
    | none =>
      let names := readings.map (·.reader.id)
      throw ⟨"unknown-reader",
        s!"There is no reading of the reader \"{reader}\". " ++
        (if names.isEmpty then "No reader has a reading."
         else s!"The readers with a reading are: {", ".intercalate names}.")⟩

/-- The kinds in the field `kinds` of a request, in the order of `diffKinds`. A request with
no such field names each kind. -/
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

/-- The subcommand `diff`. -/
def diff : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    (["lexicon", "syntax", "log", "readings", "intent", "a", "b", "kinds"] ++
      Wire.documentFields)
  let document ← fields.document
  let lexicon ← fields.lexicon
  let layer := Wire.currentAnnotations document.blocks (← fields.annotations document)
  let log ← fields.log
  let readings := (Wire.currentReadings document.blocks (← fields.readings)).map (·.1)
  let sheet := (Wire.currentIntent document.blocks (← fields.storedIntent)).map (·.1)
  let kinds ← kindsOf fields
  let blocks := document.blocks
  let first ← side fields "a" blocks readings sheet
  let second ← side fields "b" blocks readings sheet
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
  -- The findings of the version have the flags: each finding of this comparison is one of
  -- them.
  let known := (uptake doc asked sheet readings).findings
  let mine := (comparison.findings ++ open_).map fun finding =>
    (known.find? fun other =>
      other.check == finding.check && other.place == finding.place &&
      other.readers == finding.readers && other.evidence == finding.evidence).getD finding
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
