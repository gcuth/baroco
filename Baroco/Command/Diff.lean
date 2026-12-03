import Baroco.Counted
import Baroco.Oblig.Gen
import Baroco.Read.Comparison
import Baroco.Wire.Annotations
import Baroco.Wire.Intent
import Baroco.Wire.Lexicon
import Baroco.Wire.Log

/-!
# The subcommand `diff`

`diff` compares two sides of a version (the specification, section 9.4): the
readings of two readers, or the intent sheet of the author and the reading of
a reader. The fields `a` and `b` name the sides: the name of a reader with a
reading, or the word `intent` for the sheet. A reader can be the two sides:
the comparison then gives the live alternatives of its reading.

The response has the agreement for each kind of item: the number of items
that a rule compares, and the number of them in which the sides agree. Each
contested item is a finding of the check `DIFF-<KIND>`, with what each side
says. A finding has its id from the findings log: the request holds the log,
and the field `append` of the response holds the new records.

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

/-- The side that the field `name` of a request names. -/
private def side (fields : Wire.Fields) (name : String) (readings : List Reading)
    (sheet : Option Intent) : Wire.Decoded Side := do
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
    | some reading => pure (.reading reading)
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

/-- The two sides of a comparison in a sentence: `the intent sheet and the reading of b1`. -/
private def sidesText (comparison : Comparison) : String :=
  if comparison.first == sheetName then
    s!"the intent sheet and the reading of {comparison.second}"
  else if comparison.first == comparison.second then
    s!"the reading of {comparison.first} and the same reading"
  else s!"the readings of {comparison.first} and {comparison.second}"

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
  let first ← side fields "a" readings sheet
  let second ← side fields "b" readings sheet
  let blocks := document.blocks
  let obligations := (Oblig.gen (Doc.of blocks lexicon (Wire.parsesOf layer))).obligations
  let whole ← match first, second with
    | .sheet _, .sheet _ =>
      throw <| Wire.badRequest <|
        "The fields \"a\" and \"b\" must not both be \"intent\": compare the intent sheet " ++
        "with the reading of a reader."
    | .sheet intent, .reading reading | .reading reading, .sheet intent =>
      pure (compareSheet blocks obligations intent reading)
    | .reading one, .reading other => pure (compareReadings blocks obligations one other)
  let comparison := whole.ofKinds kinds
  let entries := log.record blocks comparison.findings
  let stillOpen := (entries.filter (·.status == .open)).length
  let rates := comparison.rates.filter fun (kind, _, _) => kinds.contains kind
  let compared := rates.filter (·.2.1 > 0)
  let agreement :=
    if compared.isEmpty then "Agreement: no item that a rule compares."
    else "Agreement: " ++ ", ".intercalate (compared.map fun (kind, both, agreed) =>
      s!"{kind} {agreed} of {both}") ++ "."
  let unaligned :=
    if comparison.firstOnly + comparison.secondOnly == 0 || !kinds.contains Kind.unit.name
    then []
    else if comparison.first == sheetName then
      [s!"Claims of the sheet with a place and no aligned unit: {comparison.firstOnly}."]
    else
      [s!"Units with no aligned unit: {comparison.firstOnly} of {comparison.first}, " ++
       s!"{comparison.secondOnly} of {comparison.second}."]
  let lines :=
    [s!"Comparison of {sidesText comparison}.", agreement] ++ unaligned ++
    [s!"Contested: {counted entries.length "finding"}" ++
       (if stillOpen == entries.length then "." else s!"; {stillOpen} open.")] ++
    Wire.findingsLines blocks entries
  pure <| Json.mkObj <|
    [("a", (comparison.first : Json)), ("b", (comparison.second : Json)),
     ("rates", Json.arr (rates.map fun (kind, both, agreed) => Json.mkObj
        [("kind", kind), ("compared", both), ("agreed", agreed)]).toArray),
     ("unaligned", Json.mkObj [("a", comparison.firstOnly), ("b", comparison.secondOnly)]),
     ("text", "\n".intercalate lines)] ++
    Wire.findingsFields blocks entries entries

end Baroco.Command
