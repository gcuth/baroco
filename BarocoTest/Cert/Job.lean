import Baroco.Command.Job
import Baroco.Wire.Job

/-!
# Tests for the job of a certificate

The golden tests in `fixtures/golden/job` compare whole responses. These
tests look at the state of a job, at the lines of its text and at the wire
format of its record.
-/

namespace BarocoTest.Cert.Job

open Lean (Json)
open Baroco
open Baroco.Cert
open Baroco.Wire

/-- The three permitted axioms. -/
def permitted : List String := ["propext", "Classical.choice", "Quot.sound"]

/-- The record of a job with two theorems. -/
def job : Job :=
  { id := "essay-3f9a@v001#1a2b3c4d", doc := "essay-3f9a@v001", reader := "b1"
    baroco := "0.144.0", lean := "4.36.0"
    hashes := [("source", "0123456789abcdef0123"), ("reading", "aaaabbbbccccdddd"),
               ("lexicon", "ffff0000ffff0000")]
    theorems := [("cover_ok", "The blocks fit the source."), ("labels", "The map has no step.")]
    omitted := ["The step s1 has no theorem: C1 has no form."] }

/-- The end of a run that proves the theorems `proved`, after 8.9 seconds. -/
def ended (proved : List String) (elaborated : Bool := true) : Ended :=
  { run := { elaborated, axioms := proved.map fun name => (printedName name, permitted) }
    tenths := 89, output := "" }

/-! ## The handle of a job -/

-- The handle is the handle of the version and the first 8 digits of the hash of the file.
#guard jobId "essay-3f9a@v001" "import Baroco\n" ==
  "essay-3f9a@v001#" ++ String.ofList ((sha256 "import Baroco\n").toList.take 8)
#guard jobId "essay-3f9a@v001" "one file" != jobId "essay-3f9a@v001" "another file"
#guard Command.isJobId (jobId "essay-3f9a@v001" "one file")
#guard Command.isJobId "essay-3f9a@v001#1a2b3c4d"
#guard !Command.isJobId "essay-3f9a@v001" && !Command.isJobId "essay-3f9a@v001#1a2b3c4"
#guard !Command.isJobId "essay-3f9a@v001#1A2B3C4D" && !Command.isJobId "essay#1a2b3c4d"
#guard !Command.isJobId "essay-3f9a@v001#1a2b3c4d#1a2b3c4d"

/-! ## The state of a job -/

-- With no end of the run, the job runs if the server says so, and it is lost if not.
#guard job.stateOf none true == .running && job.stateOf none false == .lost

-- A run that proves each theorem certifies the file, if Lean accepted the file.
#guard job.stateOf (some (ended ["cover_ok", "labels"])) false == .certified
#guard job.stateOf (some (ended ["cover_ok", "labels"])) true == .certified
#guard job.stateOf (some (ended ["cover_ok"])) false == .failed
#guard job.stateOf (some (ended ["cover_ok", "labels"] false)) false == .failed

/-- The end of a run that proves each theorem, with a replay by the kernel checker. -/
def replayed (result : Replayed) (output : String := "") : Ended :=
  { ended ["cover_ok", "labels"] with replay := some { result, tenths := 537, output } }

-- A replay that the kernel checker did not accept is no certificate. A replay that passed,
-- a replay that used its time and a toolchain with no checker leave the state of the job.
#guard job.stateOf (some (replayed .failed)) false == .failed
#guard [Replayed.passed, .stopped, .absent].all fun result =>
  job.stateOf (some (replayed result)) false == .certified
#guard [Replayed.passed, .failed, .stopped, .absent].map (·.name) ==
  ["passed", "failed", "stopped", "absent"]

-- A run that used its time is stopped.
#guard job.stateOf (some { ended [] with run := { elaborated := false, stopped := true } })
  false == .stopped
#guard [State.running, .lost, .certified, .failed, .stopped].map (·.name) ==
  ["running", "lost", "certified", "failed", "stopped"]

/-! ## The text of a job -/

-- The sentence of a certificate has the first 12 digits of three hashes.
#guard job.sentence ==
  "For source 0123456789ab, reading b1@aaaabbbbcccc, lexicon ffff0000ffff and baroco 0.144.0 " ++
  "on Lean 4.36.0: the file states these results."
#guard Job.seconds 89 == "8.9" && Job.seconds 6000 == "600.0" && Job.seconds 3 == "0.3"

-- A job that runs has one line, and a lost job has one line.
#guard job.lines none true ==
  ["Lean checks the certificate file of essay-3f9a@v001 for the reading of b1: 2 theorems. " ++
   "Call job again with the handle essay-3f9a@v001#1a2b3c4d."]
#guard (job.lines none false).map (·.startsWith "The job essay-3f9a@v001#1a2b3c4d has no ") ==
  [true]

-- A certified job has its sentence, each theorem with its result, each step with no
-- theorem, and the files of the certificate.
#guard job.lines (some (ended ["cover_ok", "labels"])) false ==
  ["Certificate of essay-3f9a@v001 for the reading of b1: certified. Lean accepted the file " ++
   "in 8.9 seconds, and each of the 2 theorems is proved with permitted axioms only.",
   job.sentence,
   "- cover_ok: The blocks fit the source.",
   "- labels: The map has no step.",
   "- The step s1 has no theorem: C1 has no form.",
   "The files of the certificate are cert/Cert.lean and cert/certificate.json in the " ++
   "directory of the version."]

-- The replay by the kernel checker has a line after the first line.
#guard ((job.lines (some (replayed .passed)) false).drop 1).head? ==
  some "The kernel checker replayed the file and each module that it imports in 53.7 seconds."
#guard Job.replayLine { result := .stopped, tenths := 6000, output := "" } ==
  "The kernel checker used its time, and the server stopped it after 600.0 seconds: the file " ++
  "has no replay."
#guard Job.replayLine { result := .absent, tenths := 0, output := "" } ==
  "The toolchain has no kernel checker: the file has no replay."

-- A replay that failed gives the output of the checker, and not that of Lean.
#guard ((job.lines (some (replayed .failed "(kernel) fault")) false).drop 1).head? ==
  some "The kernel checker did not accept the replay of the file."
#guard ((job.lines (some (replayed .failed "(kernel) fault")) false).drop 6) ==
  ["The output of the kernel checker starts with these lines:", "(kernel) fault"]
#guard (job.lines (some (replayed .failed)) false).length == 6

-- A theorem that is not proved has no result: the line says why, and what the file states.
#guard Job.theoremLine { elaborated := false, axioms := [(printedName "labels", ["sorryAx"])] }
  "labels" "The map has no step." ==
  "- labels: not proved. Its proof has the axiom sorryAx outside the permitted axioms. The " ++
  "file states: The map has no step."
#guard Job.theoremLine { elaborated := true } "labels" "The map has no step." ==
  "- labels: not checked. Lean printed no axioms for it. The file states: The map has no step."

-- A job that failed has the number of the theorems that are proved, and the output of Lean.
#guard (job.lines (some { ended ["cover_ok"] false with output := "error: x\nmore" }) false
  ).head? == some (
  "Certificate of essay-3f9a@v001 for the reading of b1: not certified. Lean ran for 8.9 " ++
  "seconds and did not accept the file, and 1 of the 2 theorems is proved with permitted " ++
  "axioms only. If a file of the workspace changed after the call of certify, call certify " ++
  "again.")
#guard ((job.lines (some { ended ["cover_ok"] false with output := "error: x\nmore" }) false
  ).drop 5) == ["The output of Lean starts with these lines:", "error: x", "more"]
#guard (job.lines (some (ended ["cover_ok"])) false).length == 5

/-! ## The wire format -/

-- The record of a job is the same after it goes to JSON and back.
#guard (Cursor.job (Cursor.top (jobJson job))).toOption.map (fun found =>
  { found with hashes := found.hashes.map id }) == some
  { job with hashes := [("lexicon", "ffff0000ffff0000"), ("reading", "aaaabbbbccccdddd"),
                        ("source", "0123456789abcdef0123")] }

/-- The end of a run in the JSON text `text`, if the text is one. -/
def endedOf (text : String) : Option Ended :=
  (Json.parse text).toOption.bind fun json => (Cursor.ended (Cursor.top json)).toOption

-- The time of a run is a number of seconds, to the nearest tenth: a half goes up.
#guard ((endedOf ("{\"elaborated\": true, \"stopped\": false, \"axioms\": {\"Certificate.a\": " ++
  "[\"propext\"]}, \"seconds\": 8.85, \"output\": \"\"}")).map fun found =>
    (found.tenths, found.run.axioms)) == some (89, [("Certificate.a", ["propext"])])
#guard ((endedOf ("{\"elaborated\": true, \"stopped\": false, \"axioms\": {}, " ++
  "\"seconds\": 8.84, \"output\": \"\"}")).map (·.tenths)) == some 88
#guard ((endedOf ("{\"elaborated\": true, \"stopped\": false, \"axioms\": {}, " ++
  "\"seconds\": 600, \"output\": \"\"}")).map (·.tenths)) == some 6000
#guard (endedOf ("{\"elaborated\": true, \"stopped\": false, \"axioms\": {}, " ++
  "\"seconds\": -1, \"output\": \"\"}")).isNone

-- The certificate has the state of the job, the state of each theorem, and the axioms of
-- the theorems that are proved, each one time.
#guard ((certificateJson job (ended ["cover_ok"]) Json.null).getObjVal? "status").toOption ==
  some (Json.str "failed")
#guard ((certificateJson job (ended ["cover_ok", "labels"]) Json.null).getObjVal? "axioms"
  ).toOption == some (Json.arr (permitted.map Json.str).toArray)

-- The certificate has the result of the replay, and `null` for a run with no replay.
#guard ((certificateJson job (replayed .passed) Json.null).getObjVal? "replay").toOption ==
  some (Json.str "passed")
#guard ((certificateJson job (ended ["cover_ok"]) Json.null).getObjVal? "replay").toOption ==
  some Json.null

-- The end of a run can have a replay: its result, its time and its output.
#guard ((endedOf ("{\"elaborated\": true, \"stopped\": false, \"axioms\": {}, " ++
  "\"seconds\": 9, \"output\": \"\", \"replay\": {\"status\": \"failed\", " ++
  "\"seconds\": 53.74, \"output\": \"x\"}}")).map (·.replay)) ==
  some (some { result := .failed, tenths := 537, output := "x" })
#guard ((endedOf ("{\"elaborated\": true, \"stopped\": false, \"axioms\": {}, " ++
  "\"seconds\": 9, \"output\": \"\", \"replay\": null}")).map (·.replay)) == some none
#guard (endedOf ("{\"elaborated\": true, \"stopped\": false, \"axioms\": {}, " ++
  "\"seconds\": 9, \"output\": \"\", \"replay\": {\"status\": \"done\", " ++
  "\"seconds\": 1, \"output\": \"\"}}")).isNone

end BarocoTest.Cert.Job
