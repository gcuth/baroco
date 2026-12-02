import Baroco.Report.Finding
import Baroco.Wire.Envelope
import Baroco.Wire.Sha256

/-!
# The record of a finding

`schema/finding.json` describes the format. The encoder cuts the quote from
the source, and gives each finding a key.

The key is the same when the same check gives the same finding again, so the
workspace can keep one id and one disposition for it. The check, the place,
the readers and the evidence make the key. The message and the severity do
not, so a change of wording keeps the key.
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

/-- The key of a finding: 16 hexadecimal digits that are the same when the same check gives
the same finding again. -/
def Finding.key (finding : Finding) : String :=
  let identity := Json.mkObj <|
    [("check", (finding.check : Json)),
     ("readers", Wire.textsJson finding.readers),
     ("evidence", Wire.evidenceJson finding)] ++
    (finding.place.map Wire.placeFields).getD []
  String.ofList ((Wire.sha256 identity.compress).toList.take 16)

end Baroco.Report

namespace Baroco.Wire

open Lean (Json)
open Baroco.Source
open Baroco.Report

/-- The record of a finding. `blocks` are the blocks of the document: the quote of the
finding is cut from them. A new finding is open, and nothing is blamed yet. -/
def encodeFinding (blocks : List Block) (finding : Finding) : Json :=
  let placed := match finding.place with
    | some place =>
      placeFields place ++ ((quote blocks place).map fun text => ("quote", (text : Json))).toList
    | none => []
  Json.mkObj <|
    [("key", (finding.key : Json)),
     ("check", finding.check),
     ("severity", finding.severity.toString),
     ("message", finding.message),
     ("evidence", evidenceJson finding),
     ("repairs", textsJson finding.repairs),
     ("readers", textsJson finding.readers),
     ("flags", textsJson finding.flags),
     ("blame", "open"),
     ("status", "open")] ++ placed

/-- The largest number of findings in a response. The subcommand `report` gives every
finding. -/
def findingLimit : Nat := 30

/-- One line of text for a finding: its check, its severity, its place and its message. -/
def findingLine (finding : Finding) : String :=
  let place := match finding.place with
    | some place => s!" {place.para} [{place.span.start}, {place.span.stop})"
    | none => ""
  s!"{finding.check} {finding.severity}{place}: {finding.message}"

/-- The fields of a response that hold findings: the first `findingLimit` findings and the
number of all findings. -/
def findingsFields (blocks : List Block) (findings : List Finding) : List (String × Json) :=
  [("findings", Json.arr ((findings.take findingLimit).map (encodeFinding blocks)).toArray),
   ("findings_total", findings.length)]

/-- The lines of text for some findings: the first `findingLimit` findings, and a line that
counts the rest. -/
def findingsLines (findings : List Finding) : List String :=
  let rest := findings.length - findingLimit
  (findings.take findingLimit).map findingLine ++
  (if rest == 0 then [] else
    [s!"... and {rest} more finding{if rest == 1 then "" else "s"}. Call report for all findings."])

end Baroco.Wire
