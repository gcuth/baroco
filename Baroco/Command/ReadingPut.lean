import Baroco.Counted
import Baroco.Oblig.Discharge
import Baroco.Read.Wf
import Baroco.Wire.Annotations
import Baroco.Wire.Lexicon
import Baroco.Wire.Log
import Baroco.Wire.Oblig
import Baroco.Wire.Reading

/-!
# The subcommand `reading_put`

`reading_put` takes sections of the reading of a version by one reader: the
record of the reader, and chains, units, answers and a gist. It merges them
into the reading that the workspace has for the reader, by id, and it can
remove items by their ids.

The request holds the stored reading in the field `reading`. A paragraph of
the stored reading whose text is another text now is stale: its items are
removed before the merge, and the response names the paragraph.

A reading with an error of its form is a result with `accepted: false`:
a name that names nothing, words that the paragraph does not have, units
that overlap, or an antecedent that is not before its word. The findings say
what to correct. They have no id, and the workspace does not store the
reading.

A reading with no such error is accepted. The response then has the record
for the file of the workspace, in the field `reading`, and the answer to
"did the stored reading change?". A reader can read a part of a document: the
reading reads the paragraphs in which it has a unit or an answer. The response
names these paragraphs. It has the numbers of their obligations for each kind
and the first of them that are open: a reader sends a reading in more than
one call, so an open obligation is no finding here. A warning
about the reading, such as an answer to no obligation, is a finding of the
document with its id from the findings log.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source
open Baroco.Oblig
open Baroco.Read

/-- The ids in the field `remove` of a request: each is the id of a chain or of a unit, or
the id of an obligation whose answer the call removes. -/
private def removed (fields : Wire.Fields) : Wire.Decoded (List String) :=
  match fields.optional "remove" with
  | none => pure []
  | some cursor => do
    (← cursor.array).mapM fun item => do
      let text ← item.string
      unless Wire.isId text || (Key.parse text).any (·.kind != .unit) do
        item.mustBe s!"the id of a chain or of a unit, or {Wire.answerKeyRule}"
      pure text

/-- The numbers of the items of a reading, as text: `1 chain, 4 units, 4 answers, a gist`. -/
private def sizeText (reading : Reading) : String :=
  s!"{counted reading.chains.length "chain"}, {counted reading.units.length "unit"}, " ++
  s!"{counted reading.answers.length "answer"}{if reading.gist.isSome then ", a gist" else ""}"

/-- The numbers of the items of a reading, as a response has them. -/
private def sizeJson (reading : Reading) : Json :=
  Json.mkObj [("chains", reading.chains.length), ("units", reading.units.length),
    ("answers", reading.answers.length), ("gist", reading.gist.isSome)]

/-- The numbers of a reading for each kind of obligation, as a response has them. -/
private def tallyJson (numbers : List Tally) : Json :=
  Json.arr (numbers.map fun item => Json.mkObj
    [("kind", item.kind.name), ("total", item.total), ("na", item.na),
     ("open", item.unanswered)]).toArray

/-- Some numbers by kind, as text: `REF 1, CONN 3`. A kind with the number 0 is not in the
text. -/
private def byKind (numbers : List (Kind × Nat)) : String :=
  ", ".intercalate <| numbers.filterMap fun (kind, number) =>
    if number == 0 then none else some s!"{kind.name} {number}"

/-- A number with its parts by kind, as text: `3 (REF 1, CONN 2)`, or `0`. -/
private def withKinds (numbers : List (Kind × Nat)) : String :=
  let total := (numbers.map (·.2)).sum
  if total == 0 then "0" else s!"{total} ({byKind numbers})"

/-- The line of text with the numbers of the obligations: all of them, the open ones, and
the reasons for no answer if the reading has one. -/
private def tallyLine (numbers : List Tally) : String :=
  let reasons := numbers.map fun item => (item.kind, item.na)
  s!"Obligations: {withKinds (numbers.map fun item => (item.kind, item.total))}. " ++
  s!"Open: {withKinds (numbers.map fun item => (item.kind, item.unanswered))}." ++
  (if (reasons.map (·.2)).sum == 0 then "" else s!" Reasons for no answer: {withKinds reasons}.")

/-- The subcommand `reading_put`. -/
def readingPut : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    (["lexicon", "syntax", "log", "reading", "remove"] ++ Wire.readingFields ++
      Wire.documentFields)
  let document ← fields.document
  let lexicon ← fields.lexicon
  let layer := Wire.currentAnnotations document.blocks (← fields.annotations document)
  let log ← fields.log
  let sent ← fields.reading
  let remove ← removed fields
  let before ← (fields.optional "reading").mapM (·.stored)
  if let some stored := before then
    unless stored.reading.reader.id == sent.reader.id do
      throw ⟨"other-reader",
        s!"The stored reading is the reading of the reader \"{stored.reading.reader.id}\", " ++
        s!"and the request is for the reader \"{sent.reader.id}\". Give the stored reading of " ++
        "the same reader, or no stored reading."⟩
  let stampOf := Wire.stampOf document.blocks
  let (current, stale) := match before with
    | some stored => let (kept, gone) := stored.current stampOf; (some kept, gone)
    | none => (none, [])
  let merged := Reading.merge current sent remove
  let named := s!"the reading of the reader {merged.reader.id}"
  let common : List (String × Json) := [("reader", merged.reader.id)]
  let finish (accepted : Bool) (more : List (String × Json)) (lines : List String) : Json :=
    Json.mkObj <|
      ("text", ("\n".intercalate lines : Json)) :: ("accepted", (accepted : Json)) :: common ++ more
  let doc := Doc.of document.blocks lexicon (Wire.parsesOf layer)
  let obligations := (Oblig.gen doc).obligations
  let formErrors := Read.validate document.blocks merged
  let errors := if formErrors.isEmpty then
      overlapFindings merged ++ anteFindings doc merged obligations
    else formErrors
  if !errors.isEmpty then
    let (found, lines) := Wire.rejectedFindings document.blocks errors
    pure <| finish false found <|
      (s!"Rejected {named}: {counted errors.length "error"}. Correct the sections and send " ++
       "them again.") :: lines
  else
    let record := stamp stampOf merged
    let changed := before != some record
    let scope := merged.scope
    let asked := obligations.filter fun obligation => scope.contains obligation.para
    let numbers := tally asked merged
    let unanswered := asked.filter fun obligation => stateOf merged obligation == .unanswered
    let read := (document.blocks.filter fun block => scope.contains block.id).map (·.id.toString)
    let withWords := (document.blocks.filter (!·.words.isEmpty)).length
    let scopeLine :=
      if read.isEmpty then "The reading has no unit and no answer."
      else if read.length == withWords then "The reading has units or answers for each paragraph."
      else
        s!"The reading has units or answers for {read.length} of " ++
        s!"{counted withWords "paragraph"}: {", ".intercalate read}."
    let rest := unanswered.length - Wire.findingLimit
    let entries := log.record document.blocks (unknownFindings doc merged obligations)
    let stillOpen := (entries.filter (·.status == .open)).length
    pure <| finish true
      ([("changed", (changed : Json)),
        ("reading", Wire.storedJson record),
        ("stale", Json.arr (stale.map fun para => (para.toString : Json)).toArray),
        ("scope", Json.arr (read.map Json.str).toArray),
        ("counts", sizeJson merged),
        ("obligations", tallyJson numbers),
        ("open", Json.arr ((unanswered.take Wire.findingLimit).map Wire.obligationJson).toArray),
        ("open_total", unanswered.length)] ++
       Wire.findingsFields document.blocks entries entries)
      ([s!"Accepted {named}{if changed then "" else ", with no change"}: {sizeText merged}."] ++
       (if stale.isEmpty then [] else
         [s!"Removed the stored items for {", ".intercalate (stale.map (·.toString))}: the " ++
          "text of " ++ (if stale.length == 1 then "this paragraph" else "these paragraphs") ++
          " is another text now."]) ++
       [scopeLine, tallyLine numbers] ++
       (unanswered.take Wire.findingLimit).map Wire.obligationLine ++
       (if rest == 0 then [] else [s!"... and {counted rest "more open obligation"}."]) ++
       [s!"Reading: {counted entries.length "finding"}" ++
          (if stillOpen == entries.length then "." else s!"; {stillOpen} open.")] ++
       Wire.findingsLines document.blocks entries)

end Baroco.Command
