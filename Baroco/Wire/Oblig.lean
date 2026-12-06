import Baroco.Oblig.Discharge
import Baroco.Wire.Decode

/-!
# Obligation record

`schema/obligation.json` describes the format. The words of an obligation are in the field
`span`, as for a finding. The field `source` says what raised the obligation: a sentence, a
clause of a syntax annotation, the subject of such a clause, or a lexicon trigger. For a
trigger, the field `trigger` holds its text. A `SCOPE` obligation lists the words of each of
its scope-bearing items in the field `items`. A `TERM` obligation has the source `term` and
the key of its term in the field `term`; if the lexicon gives the term senses, the field
`senses` holds their ids.

A response does not list the places where a narrow trigger raised nothing, since a long text
has many of them. It reports only how many there are for each trigger.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Oblig

/-- Encodes an obligation record. -/
def obligationJson (obligation : Obligation) : Json :=
  let fields : List (String × Json) :=
    [("id", obligation.id), ("kind", obligation.kind.name), ("para", obligation.para.toString),
     ("span", Json.arr #[obligation.span.start, obligation.span.stop]),
     ("question", obligation.question), ("answer_type", obligation.answerType),
     ("source", obligation.origin.name)]
  let items : List (String × Json) :=
    if obligation.kind == .scope then
      [("items", Json.arr (obligation.items.map fun item =>
        Json.arr #[item.start, item.stop]).toArray)]
    else []
  Json.mkObj <|
    fields ++ (obligation.origin.triggerText.map fun text => ("trigger", (text : Json))).toList ++
      (obligation.origin.termKey.map fun key => ("term", (key : Json))).toList ++
      (if obligation.origin.senses.isEmpty then []
       else [("senses", Json.arr (obligation.origin.senses.map Json.str).toArray)]) ++ items

/-- One line of text for an obligation: its id, its words and its question. -/
def obligationLine (obligation : Obligation) : String :=
  s!"{obligation.id} [{obligation.span.start}, {obligation.span.stop}) {obligation.question}"

/-- Counts obligations by kind, as text such as `UNIT 4, REF 1`. Kinds with no obligations
are left out. -/
def kindCounts (obligations : List Obligation) : String :=
  ", ".intercalate <| Kind.all.filterMap fun kind =>
    let count := (obligations.filter (·.kind == kind)).length
    if count == 0 then none else some s!"{kind.name} {count}"

/-- The text line that counts the obligations, in total and by kind. -/
def obligationsLine (obligations : List Obligation) : String :=
  if obligations.isEmpty then "Obligations: 0."
  else s!"Obligations: {obligations.length} ({kindCounts obligations})."

/-- The number of silent places of each narrow trigger, as response JSON. -/
def silentJson (counts : List (Kind × String × Nat)) : Json :=
  Json.arr (counts.map fun (kind, trigger, count) =>
    Json.mkObj [("kind", kind.name), ("trigger", trigger), ("count", count)]).toArray

/-- The text line that counts the silent places of the narrow triggers, in total and per
trigger. -/
def silentLine (counts : List (Kind × String × Nat)) : String :=
  let total := (counts.map (·.2.2)).sum
  let named := counts.map fun (kind, trigger, count) => s!"{kind.name} {trigger} {count}"
  s!"Places where a narrow form raised no obligation: {total}" ++
  (if counts.isEmpty then "." else s!" ({", ".intercalate named}).")

/-- The number of obligations of each kind, as report JSON. -/
def kindCountsJson (obligations : List Obligation) : Json :=
  Json.mkObj <| Kind.all.map fun kind =>
    (kind.name, ((obligations.filter (·.kind == kind)).length : Json))

/-- Renders counts by kind as text, such as `REF 1, CONN 3`. Zero counts are left out. -/
def byKind (numbers : List (Kind × Nat)) : String :=
  ", ".intercalate <| numbers.filterMap fun (kind, number) =>
    if number == 0 then none else some s!"{kind.name} {number}"

/-- Renders a total with its breakdown by kind, such as `3 (REF 1, CONN 2)`, or `0`. -/
def withKinds (numbers : List (Kind × Nat)) : String :=
  let total := (numbers.map (·.2)).sum
  if total == 0 then "0" else s!"{total} ({byKind numbers})"

/-- A reading's tallies for each obligation kind, as response JSON. -/
def tallyJson (numbers : List Tally) : Json :=
  Json.arr (numbers.map fun item => Json.mkObj
    [("kind", item.kind.name), ("total", item.total), ("na", item.na),
     ("open", item.unanswered)]).toArray

/-- The kinds named in the request field `kinds`, in the order of `Kind.all`. Without the
field, every kind is selected. The list must name at least one kind and none twice. -/
def Fields.kinds (fields : Fields) : Decoded (List Kind) :=
  match fields.optional "kinds" with
  | none => pure Kind.all
  | some cursor => do
    let items ← cursor.array
    let names ← items.mapM fun item => do
      let name ← item.string
      unless (Kind.parse name).isSome do
        item.mustBe (alternatives (Kind.all.map (·.name)))
      pure name
    if names.isEmpty then
      throw <| badRequest s!"The field \"{cursor.path}\" must name one kind at least."
    for (item, index) in items.zipIdx do
      let name := names.getD index ""
      if (names.take index).contains name then
        throw <| badRequest s!"The field \"{item.path}\" repeats the kind \"{name}\"."
    pure (Kind.all.filter fun kind => names.contains kind.name)

end Baroco.Wire
