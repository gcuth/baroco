import Baroco.Report.Finding
import Baroco.Wire.Envelope
import Baroco.Wire.Sha256

/-!
# Finding record

`schema/finding.json` describes the format. The encoder cuts the quote from the source and
gives every finding a key.

The key stays the same when the same check reports the same finding again, so the workspace
can keep one id and one disposition for it. The key is built from the check, the place, the
quoted words, the readers and the evidence. The message and the severity are left out, so
rewording a message keeps the key.

A paragraph keeps its id in later versions of a document. Because the quoted words are part
of the key, a decision about a finding does not carry over to different words at the same
place in the paragraph.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Source
open Baroco.Report

/-- Encodes a list of strings. -/
private def textsJson (values : List String) : Json := Json.arr (values.map Json.str).toArray

/-- Encodes one value of a finding's evidence. -/
private def datumJson : Datum → Json
  | .text value => value
  | .count value => value
  | .texts values => textsJson values

/-- The evidence of a finding, as a JSON object. -/
private def evidenceJson (finding : Finding) : Json :=
  Json.mkObj (finding.evidence.map fun (name, datum) => (name, datumJson datum))

/-- The fields that locate a finding: its paragraph and span. -/
private def placeFields (place : Place) : List (String × Json) :=
  [("para", place.para.toString),
   ("span", Json.arr #[place.span.start, place.span.stop])]

end Baroco.Wire

namespace Baroco.Report

open Lean (Json)
open Baroco.Source

/-- The fields for a finding's place and its quote, which is the words at that place cut from
`blocks`. A finding with no place gets none of these fields. -/
def Finding.placed (finding : Finding) (blocks : List Block) : List (String × Json) :=
  match finding.place with
  | some place =>
    Wire.placeFields place ++ ((quote blocks place).map fun text => ("quote", (text : Json))).toList
  | none => []

/-- The key of a finding: 16 hexadecimal digits that stay the same when the same check reports
the same finding again. `blocks` are the blocks of the document. -/
def Finding.key (finding : Finding) (blocks : List Block) : String :=
  let identity := Json.mkObj <|
    [("check", (finding.check : Json)),
     ("readers", Wire.textsJson finding.readers),
     ("evidence", Wire.evidenceJson finding)] ++ finding.placed blocks
  String.ofList ((Wire.sha256 identity.compress).toList.take 16)

end Baroco.Report

namespace Baroco.Wire

open Lean (Json)
open Baroco.Source
open Baroco.Report

/-- Encodes the record of a finding, cutting its quote from `blocks`. A new finding is open,
and nothing is blamed yet. -/
def encodeFinding (blocks : List Block) (finding : Finding) : Json :=
  Json.mkObj <|
    [("key", (finding.key blocks : Json)),
     ("check", finding.check),
     ("severity", finding.severity.toString),
     ("message", finding.message),
     ("evidence", evidenceJson finding),
     ("repairs", textsJson finding.repairs),
     ("readers", textsJson finding.readers),
     ("flags", textsJson finding.flags),
     ("blame", "open"),
     ("status", "open")] ++ finding.placed blocks

end Baroco.Wire
