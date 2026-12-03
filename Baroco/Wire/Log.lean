import Baroco.Wire.Decode
import Baroco.Wire.Finding

/-!
# The findings log

`findings.jsonl` in the directory of a version is the findings log. A line is
the record of a finding, with its id, or the record of a decision about a
finding. The file only grows.

A finding keeps its id: when a check gives a finding whose key is in the log,
the finding has the id and the last decision of the log. A new finding gets
the next id. The checks compute the current findings again in each call; the
log gives them ids and decisions.

A request carries the log in the field `log`, as a list of records. A response
carries the new records in the field `append`. The MCP server appends them to
the file.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Source
open Baroco.Report

/-- The text of the id of the finding with the number `number`: `F-` and four digits or
more. -/
def findingId (number : Nat) : String :=
  let digits := toString number
  s!"F-{String.ofList (List.replicate (4 - digits.length) '0')}{digits}"

/-- The number of the finding id `text`, if `text` is a finding id. -/
def parseFindingId (text : String) : Option Nat :=
  match text.splitOn "F-" with
  | ["", digits] =>
    match digits.toNat? with
    | some number => if number > 0 && findingId number == text then some number else none
    | none => none
  | _ => none

/-- A decision about a finding. -/
structure Disposition where
  /-- The number of the finding. -/
  finding : Nat
  /-- What was decided. -/
  status : Status
  /-- What is at fault. -/
  blame : Blame
  /-- The reason for the decision. -/
  reason : String
  deriving DecidableEq, Repr

/-- The blame that a status has when the caller gives none. -/
def defaultBlame : Status → Blame
  | .readingError => .reading
  | .fixed | .waived => .text
  | .open | .stale => .open

/-- The findings log: the number and the key of each recorded finding, and the decisions,
in the order of the file. -/
structure Log where
  /-- The number and the key of each recorded finding. -/
  findings : List (Nat × String)
  /-- The decisions. -/
  dispositions : List Disposition
  deriving DecidableEq, Repr

namespace Log

/-- The log with no record. -/
def empty : Log := { findings := [], dispositions := [] }

/-- The number of the recorded finding with the key `key`. -/
def idOf (log : Log) (key : String) : Option Nat :=
  (log.findings.find? (·.2 == key)).map (·.1)

/-- The status and the blame of a finding: those of its last decision. A finding with no
decision is open. -/
def state (log : Log) (finding : Nat) : Status × Blame :=
  match (log.dispositions.filter (·.finding == finding)).getLast? with
  | some decision => (decision.status, decision.blame)
  | none => (.open, .open)

/-- The number for the next new finding. -/
def nextId (log : Log) : Nat := (log.findings.map (·.1)).foldl max 0 + 1

end Log

/-- A current finding with its id and its state. -/
structure Entry where
  /-- The finding. -/
  finding : Finding
  /-- The number of the finding. -/
  id : Nat
  /-- What the owner decided. -/
  status : Status
  /-- What is at fault. -/
  blame : Blame
  /-- Is the finding new: must its record go to the log? -/
  isNew : Bool
  deriving DecidableEq, Repr

/-- Give each finding its id and state. `known` holds the findings of the log and the new
findings so far; `next` is the number for the next new finding. Each finding comes with its
key. -/
private def recordFrom (log : Log) (known : List (Nat × String)) (next : Nat) :
    List (Finding × String) → List Entry
  | [] => []
  | (finding, key) :: rest =>
    match (known.find? (·.2 == key)).map (·.1) with
    | some id =>
      let (status, blame) := log.state id
      { finding, id, status, blame, isNew := false } :: recordFrom log known next rest
    | none =>
      { finding, id := next, status := .open, blame := .open, isNew := true } ::
        recordFrom log ((next, key) :: known) (next + 1) rest

/-- The current findings, each with its id and state. A finding whose key is in the log
keeps its id; a new finding gets the next number. `blocks` are the blocks of the document:
the key of a finding has its quoted words. -/
def Log.record (log : Log) (blocks : List Block) (findings : List Finding) : List Entry :=
  recordFrom log log.findings log.nextId (findings.map fun finding => (finding, finding.key blocks))

/-- The record of a current finding, with its id and its state. -/
def encodeEntry (blocks : List Block) (entry : Entry) : Json :=
  match encodeFinding blocks entry.finding with
  | .obj fields => .obj <| fields
      |>.insert "id" (findingId entry.id)
      |>.insert "status" entry.status.toString
      |>.insert "blame" entry.blame.toString
  | other => other

/-- The largest number of findings in a response. The subcommand `report` gives every
finding. -/
def findingLimit : Nat := 30

/-- The text of a finding for a line: its check, its severity, its place with the quoted
words, and its message. A long quote has its short form. The text does not name the readers
of the finding. -/
def findingText (blocks : List Block) (finding : Finding) : String :=
  let place := match finding.place with
    | some place =>
      s!" {place.para} [{place.span.start}, {place.span.stop})" ++
      ((shortQuote blocks place).map fun text => s!" \"{text}\"").getD ""
    | none => ""
  s!"{finding.check} {finding.severity}{place}: {finding.message}"

/-- One line of text for a finding of the log: its id, the text of the finding, its readers
and its flags if it has them, and its status if a decision was made. -/
def findingLine (blocks : List Block) (entry : Entry) : String :=
  let decided := if entry.status == .open then "" else s!" [{entry.status}]"
  s!"{findingId entry.id} {findingText blocks entry.finding}{entry.finding.provenance}{decided}"

/-- The record of a decision. -/
def encodeDisposition (decision : Disposition) : Json :=
  Json.mkObj [
    ("finding", findingId decision.finding),
    ("status", decision.status.toString),
    ("blame", decision.blame.toString),
    ("reason", decision.reason)]

/-- The fields of a response that hold findings: the first `findingLimit` of the findings
`listed`, their number, and in `append` the new records for the log. These are the
decisions `decisions` that the subcommand made, and the records of the new findings among
`all` current findings. -/
def findingsFields (blocks : List Block) (listed all : List Entry)
    (decisions : List Disposition := []) : List (String × Json) :=
  [("findings", Json.arr ((listed.take findingLimit).map (encodeEntry blocks)).toArray),
   ("findings_total", listed.length),
   ("append", Json.arr (decisions.map encodeDisposition ++
      (all.filter (·.isNew)).map (encodeEntry blocks)).toArray)]

/-- The lines of text for some findings: the first `findingLimit` findings, and a line that
counts the rest. -/
def findingsLines (blocks : List Block) (entries : List Entry) : List String :=
  let rest := entries.length - findingLimit
  (entries.take findingLimit).map (findingLine blocks) ++
  (if rest == 0 then [] else
    [s!"... and {rest} more finding{if rest == 1 then "" else "s"}. Call report for all findings."])

/-- The fields and the lines of text for the errors of a layer that a subcommand rejects: a
syntax annotation, a reading or an intent sheet. The findings have no id, and the log gets no
record, because the workspace does not store the layer. -/
def rejectedFindings (blocks : List Block) (errors : List Finding) :
    List (String × Json) × List String :=
  let rest := errors.length - findingLimit
  ([("findings", Json.arr ((errors.take findingLimit).map (encodeFinding blocks)).toArray),
    ("findings_total", errors.length)],
   (errors.take findingLimit).map (findingText blocks) ++
   (if rest == 0 then [] else [s!"... and {rest} more error{if rest == 1 then "" else "s"}."]))

/-- The field `append` of a response that has no new record for the findings log. -/
def noAppend : String × Json := ("append", Json.arr #[])

/-- A list of names for a message: `"a", "b"`. -/
private def quotedNames (names : List String) : String :=
  ", ".intercalate (names.map fun name => s!"\"{name}\"")

/-- The finding id at a cursor. -/
def Cursor.findingId (cursor : Cursor) : Decoded Nat := do
  let some number := parseFindingId (← cursor.string)
    | cursor.mustBe "a finding id such as \"F-0001\""
  pure number

/-- The status at a cursor. -/
def Cursor.status (cursor : Cursor) : Decoded Status := do
  let some status := Status.parse (← cursor.string)
    | cursor.mustBe s!"one of {quotedNames (Status.all.map (·.toString))}"
  pure status

/-- The blame at a cursor. -/
def Cursor.blame (cursor : Cursor) : Decoded Blame := do
  let some blame := Blame.parse (← cursor.string)
    | cursor.mustBe s!"one of {quotedNames (Blame.all.map (·.toString))}"
  pure blame

/-- One record of the log: a finding (its number and key) or a decision. -/
private def logRecord (cursor : Cursor) : Decoded (Sum (Nat × String) Disposition) := do
  let fields ← cursor.anyObject
  match fields.optional "finding", fields.optional "id" with
  | some finding, _ =>
    let strict ← cursor.object ["finding", "status", "blame", "reason"]
    pure <| .inr {
      finding := ← finding.findingId
      status := ← (← strict.required "status").status
      blame := ← (← strict.required "blame").blame
      reason := ← (← strict.required "reason").string }
  | none, some id => pure <| .inl (← id.findingId, ← (← fields.required "key").string)
  | none, none => cursor.mustBe "a finding with an id or a decision about a finding"

/-- The log in the list of records at a cursor. -/
def decodeLog (cursor : Cursor) : Decoded Log := do
  let records ← (← cursor.array).mapM logRecord
  pure {
    findings := records.filterMap fun record => match record with
      | .inl finding => some finding
      | .inr _ => none
    dispositions := records.filterMap fun record => match record with
      | .inl _ => none
      | .inr decision => some decision }

/-- The log in the field `log` of a request. A request with no log has the empty log. -/
def Fields.log (fields : Fields) : Decoded Log :=
  match fields.optional "log" with
  | some cursor => decodeLog cursor
  | none => pure Log.empty

end Baroco.Wire
