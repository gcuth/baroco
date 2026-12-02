import Baroco.Wire.Log

/-!
# Tests for the findings log
-/

namespace BarocoTest.Report.Log

open Lean (Json)
open Baroco.Report
open Baroco.Wire

deriving instance DecidableEq for Except

/-- A log with three findings and two decisions about the second finding. -/
def log : Log :=
  { findings := [(1, "aaaa"), (2, "bbbb"), (5, "cccc")]
    dispositions :=
      [{ finding := 2, status := .waived, blame := .text, reason := "A quoted title." },
       { finding := 2, status := .fixed, blame := .text, reason := "" }] }

/-- A finding with the check `check` and no place. Its key is its only identity here. -/
def finding (check : String) : Finding :=
  { check, severity := .warn, place := none, message := "m" }

/-! ## Ids -/

#guard findingId 1 = "F-0001" && findingId 42 = "F-0042" && findingId 12345 = "F-12345"
#guard parseFindingId "F-0001" = some 1 && parseFindingId "F-0042" = some 42
#guard parseFindingId "F-12345" = some 12345
#guard ["F-1", "F-00001", "F-0000", "0001", "f-0001", "F-00a1", "F-", ""].all
  (parseFindingId · |>.isNone)

/-! ## The state of a finding: its last decision -/

#guard log.idOf "bbbb" = some 2 && log.idOf "zzzz" = none
#guard log.state 1 = (.open, .open)
#guard log.state 2 = (.fixed, .text)
#guard log.state 9 = (.open, .open)
#guard log.nextId = 6
#guard Log.empty.nextId = 1

/-! ## Recording: a known finding keeps its id; a new finding gets the next id -/

/-- The log of the tests with the keys of two real findings. -/
def seeded : Log :=
  { findings := [(1, (finding "STY-W01").key []), (2, (finding "STY-W02").key [])]
    dispositions := [{ finding := 2, status := .waived, blame := .text, reason := "r" }] }

#guard (seeded.record [] [finding "STY-W02", finding "STY-W03", finding "STY-W01", finding "STY-W04"]).map
    (fun entry => (entry.id, entry.finding.check, entry.status, entry.isNew)) =
  [(2, "STY-W02", .waived, false), (3, "STY-W03", .open, true), (1, "STY-W01", .open, false),
   (4, "STY-W04", .open, true)]
-- The same finding twice in one run is one finding.
#guard ((Log.empty.record [] [finding "STY-W02", finding "STY-W02"]).map (·.id)) = [1, 1]
#guard ((Log.empty.record [] [finding "STY-W02", finding "STY-W02"]).map (·.isNew)) = [true, false]
#guard Log.empty.record [] [] = []

/-! ## Decisions -/

#guard defaultBlame .readingError = .reading && defaultBlame .fixed = .text
#guard defaultBlame .waived = .text && defaultBlame .open = .open

#guard (["open", "fixed", "reading-error", "waived", "stale"].map Status.parse) =
  [some .open, some .fixed, some .readingError, some .waived, some .stale]
#guard Status.parse "done" = none
#guard (["open", "text", "reading", "lexicon", "tool"].map Blame.parse).all (·.isSome)
#guard Blame.parse "author" = none

/-! ## The log on the wire: a list of records -/

/-- The JSON value in `text`, or `null` if `text` is not JSON. -/
def json (text : String) : Json := (Json.parse text).toOption.getD .null

/-- Decode a log, with the message of a rejection. -/
def decode (text : String) : Except String Log :=
  (decodeLog { path := "log", value := json text }).mapError (·.message)

#guard decode "[]" = .ok Log.empty
#guard decode ("[{\"id\": \"F-0001\", \"key\": \"aaaa\", \"check\": \"STY-W02\"}, " ++
               "{\"finding\": \"F-0001\", \"status\": \"waived\", \"blame\": \"text\", " ++
               "\"reason\": \"A quoted title.\"}]") =
  .ok { findings := [(1, "aaaa")]
        dispositions := [{ finding := 1, status := .waived, blame := .text,
                           reason := "A quoted title." }] }

#guard decode "{}" = .error "The field \"log\" must be a list."
#guard decode "[{\"key\": \"aaaa\"}]" =
  .error "The field \"log[0]\" must be a finding with an id or a decision about a finding."
#guard decode "[{\"id\": \"F-1\", \"key\": \"aaaa\"}]" =
  .error "The field \"log[0].id\" must be a finding id such as \"F-0001\"."
#guard decode "[{\"finding\": \"F-0001\", \"status\": \"done\", \"blame\": \"text\", \"reason\": \"\"}]" =
  .error ("The field \"log[0].status\" must be one of \"open\", \"fixed\", \"reading-error\", " ++
          "\"waived\", \"stale\".")

/-! ## The record of a decision -/

#guard (encodeDisposition { finding := 7, status := .readingError, blame := .reading,
                            reason := "The reader took `it` for the wrong noun." }).compress =
  "{\"blame\":\"reading\",\"finding\":\"F-0007\"," ++
  "\"reason\":\"The reader took `it` for the wrong noun.\",\"status\":\"reading-error\"}"

end BarocoTest.Report.Log
