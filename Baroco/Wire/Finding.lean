import Baroco.Report.Finding
import Baroco.Wire.Envelope
import Baroco.Wire.Sha256

/-!
# The record of a finding

`schema/finding.json` describes the format. The encoder cuts the quote from
the source, and gives each finding a key.

The key is the same when the same check gives the same finding again, so the
workspace can keep one id and one disposition for it. The check, the place,
the quoted words, the readers and the evidence make the key. The message and
the severity do not, so a change of wording keeps the key.

A paragraph keeps its id in a later version of a document. The quoted words
are in the key, so a decision about a finding does not go to other words at
the same place of the paragraph.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Source
open Baroco.Report

/-- A list of texts. -/
private def textsJson (values : List String) : Json := Json.arr (values.map Json.str).toArray

/-- One value of the evidence of a finding. -/
private def datumJson : Datum → Json
  | .text value => value
  | .count value => value
  | .texts values => textsJson values

/-- The evidence of a finding, as a JSON object. -/
private def evidenceJson (finding : Finding) : Json :=
  Json.mkObj (finding.evidence.map fun (name, datum) => (name, datumJson datum))

/-- The fields that give the place of a finding. -/
private def placeFields (place : Place) : List (String × Json) :=
  [("para", place.para.toString),
   ("span", Json.arr #[place.span.start, place.span.stop])]

end Baroco.Wire

namespace Baroco.Report

open Lean (Json)
open Baroco.Source

/-- The fields that give the place of a finding and its quote: the words of the place, cut
from the blocks `blocks` of the document. A finding with no place has none of them. -/
def Finding.placed (finding : Finding) (blocks : List Block) : List (String × Json) :=
  match finding.place with
  | some place =>
    Wire.placeFields place ++ ((quote blocks place).map fun text => ("quote", (text : Json))).toList
  | none => []

/-- The key of a finding: 16 hexadecimal digits that are the same when the same check gives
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

/-- The record of a finding. `blocks` are the blocks of the document: the quote of the
finding is cut from them. A new finding is open, and nothing is blamed yet. -/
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
