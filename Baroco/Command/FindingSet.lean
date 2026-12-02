import Baroco.Wire.Log

/-!
# The subcommand `finding_set`

`finding_set` records what the owner decided about a finding: that the text
was corrected, that the reading was wrong, or that the finding is accepted
with a reason. The decision is a new record of the findings log; no record
changes.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Report

/-- The statuses that a caller can set. The status `stale` is not a decision. -/
def settable : List Status := [.open, .fixed, .readingError, .waived]

/-- The subcommand `finding_set`. -/
def findingSet : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object ["log", "finding", "status", "blame", "reason"]
  let log ← fields.log
  let finding ← (← fields.required "finding").findingId
  let statusCursor ← fields.required "status"
  let status ← statusCursor.status
  unless settable.contains status do
    statusCursor.mustBe "\"open\", \"fixed\", \"reading-error\" or \"waived\""
  let reason := ((← (fields.optional "reason").mapM (·.string)).getD "").trimAscii.toString
  let blame := (← (fields.optional "blame").mapM (·.blame)).getD (Wire.defaultBlame status)
  unless log.findings.any (·.1 == finding) do
    throw ⟨"unknown-finding",
      s!"There is no finding \"{Wire.findingId finding}\". " ++
      (match log.findings.map (·.1) with
       | [] => "The document has no finding."
       | first :: more =>
         s!"The findings have the ids {Wire.findingId (more.foldl min first)} to " ++
         s!"{Wire.findingId (more.foldl max first)}.")⟩
  if status == .waived && reason.isEmpty then
    throw ⟨"reason-required",
      "A waiver needs a reason. Give the reason in the field \"reason\"."⟩
  let decision : Wire.Disposition := { finding, status, blame, reason }
  let record := Wire.encodeDisposition decision
  pure <| Json.mkObj [
    ("record", record),
    ("append", Json.arr #[record]),
    ("text", s!"{Wire.findingId finding} is now {status}" ++
      (if reason.isEmpty then "." else s!": {reason}"))]

end Baroco.Command
