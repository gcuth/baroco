import Baroco.Cert.Run
import Baroco.Wire.Sha256

/-!
# The job of a certificate

`certify` writes a certificate file, and the MCP server runs Lean on it. This
run is a job: it can take minutes, so the client asks for its state with the
handle of the job (the specification, section 6.3 and 16).

A job has a record: the version and the reader that the certificate is for,
the versions of the executable and of Lean, the hashes of the data that the
file restates, and each theorem of the file with the result that it states.
The record does not change. With what the server read of the run of Lean,
it gives the state of the job and the certificate of the document.
-/

namespace Baroco.Cert

/-- The record of the job of a certificate file. -/
structure Job where
  /-- The handle of the job. -/
  id : String
  /-- The handle of the version of the document. -/
  doc : String
  /-- The name of the reader of the reading. -/
  reader : String
  /-- The version of the executable that wrote the file. -/
  baroco : String
  /-- The version of Lean that the executable was built with. -/
  lean : String
  /-- The SHA-256 of each part of the data: the name of the part, and the hash. -/
  hashes : List (String × String)
  /-- The theorems of the file: the name of each one, and the result that it states. -/
  theorems : List (String × String)
  /-- The reasons why a step or an alternative of a step has no theorem. -/
  omitted : List String
  deriving DecidableEq, Repr

/-- The handle of the job of a certificate file: the handle of the version, and the first
digits of the SHA-256 of the file. A second file for the version has another handle. -/
def jobId (doc cert : String) : String :=
  s!"{doc}#{String.ofList ((Wire.sha256 cert).toList.take 8)}"

/-- The state of a job. -/
inductive State where
  /-- Lean runs on the file. -/
  | running
  /-- The job has no result, and Lean does not run: the server that started the job stopped
  before the end of the run. -/
  | lost
  /-- Lean accepted the file, and each theorem is proved with permitted axioms only. -/
  | certified
  /-- The run ended, and it does not certify the file. -/
  | failed
  /-- The run used its time, and the server stopped it. -/
  | stopped
  deriving DecidableEq, Repr

/-- The name of a state on the wire. -/
def State.name : State → String
  | .running => "running"
  | .lost => "lost"
  | .certified => "certified"
  | .failed => "failed"
  | .stopped => "stopped"

/-- What the replay of a certificate file by the kernel checker gave. -/
inductive Replayed where
  /-- The checker accepted each declaration of the file and of the modules that it
  imports. -/
  | passed
  /-- The checker did not accept the replay. -/
  | failed
  /-- The checker used its time, and the server stopped it. -/
  | stopped
  /-- The toolchain has no kernel checker. -/
  | absent
  deriving DecidableEq, Repr

/-- The name of the result of a replay on the wire. -/
def Replayed.name : Replayed → String
  | .passed => "passed"
  | .failed => "failed"
  | .stopped => "stopped"
  | .absent => "absent"

/-- The replay of a certificate file by the kernel checker of the toolchain: a second check
of the file, after Lean accepted it (the specification, section 16). -/
structure Replay where
  /-- What the replay gave. -/
  result : Replayed
  /-- The time of the replay, in tenths of a second. -/
  tenths : Nat
  /-- The start of the output of the checker. -/
  output : String
  deriving DecidableEq, Repr

/-- What the server read of the end of a run of Lean on a certificate file. -/
structure Ended where
  /-- What Lean said of the file and of its theorems. -/
  run : Run
  /-- The time of the run, in tenths of a second. -/
  tenths : Nat
  /-- The start of the output of Lean, without the lines of axioms. -/
  output : String
  /-- The replay of the file by the kernel checker, if the server started one: it starts
  none for a file that Lean did not accept. -/
  replay : Option Replay := none
  deriving DecidableEq, Repr

namespace Job

/-- The names of the theorems of the job. -/
def names (job : Job) : List String := job.theorems.map (·.1)

/-- The state of the job. `ended` has the end of the run, if the run ended, and `running`
says if the server runs Lean for the job now. -/
def stateOf (job : Job) (ended : Option Ended) (running : Bool) : State :=
  match ended with
  | none => if running then .running else .lost
  | some found =>
    if found.run.stopped then .stopped
    else if found.run.certifies job.names && !found.replay.any (·.result == .failed) then
      .certified
    else .failed

/-- The first digits of the hash of a part of the data, for a sentence. -/
def shortHash (job : Job) (part : String) : String :=
  String.ofList (((job.hashes.lookup part).getD "").toList.take 12)

/-- The sentence of a certificate (the specification, section 4): what the theorems are
about. -/
def sentence (job : Job) : String :=
  s!"For source {job.shortHash "source"}, reading {job.reader}@{job.shortHash "reading"}, " ++
  s!"lexicon {job.shortHash "lexicon"} and baroco {job.baroco} on Lean {job.lean}: the file " ++
  "states these results."

/-- A time in tenths of a second, as seconds with one decimal place. -/
def seconds (tenths : Nat) : String := s!"{tenths / 10}.{tenths % 10}"

/-- The line of a theorem after a run: its result if the theorem is proved, and if not, why
the result is not established. -/
def theoremLine (run : Run) (name states : String) : String :=
  match run.statusOf name with
  | .proved _ => s!"- {name}: {states}"
  | .forbidden axioms =>
    s!"- {name}: not proved. Its proof has the axiom{if axioms.length == 1 then "" else "s"} " ++
    s!"{", ".intercalate axioms} outside the permitted axioms. The file states: {states}"
  | .unchecked =>
    s!"- {name}: not checked. Lean printed no axioms for it. The file states: {states}"

/-- The line of the text about the replay of the file by the kernel checker. -/
def replayLine (replay : Replay) : String :=
  let time := seconds replay.tenths
  match replay.result with
  | .passed =>
    s!"The kernel checker replayed the file and each module that it imports in {time} " ++
    "seconds."
  | .failed => "The kernel checker did not accept the replay of the file."
  | .stopped =>
    s!"The kernel checker used its time, and the server stopped it after {time} seconds: " ++
    "the file has no replay."
  | .absent => "The toolchain has no kernel checker: the file has no replay."

/-- The lines of the text about the job in a state. -/
def lines (job : Job) (ended : Option Ended) (running : Bool) : List String :=
  let count := job.theorems.length
  let theorems := s!"{count} theorem{if count == 1 then "" else "s"}"
  let subject := s!"Certificate of {job.doc} for the reading of {job.reader}"
  match ended with
  | none =>
    if running then
      [s!"Lean checks the certificate file of {job.doc} for the reading of {job.reader}: " ++
       s!"{theorems}. Call job again with the handle {job.id}."]
    else
      [s!"The job {job.id} has no result: the server that started it stopped before the end " ++
       "of the run of Lean. Call certify again."]
  | some found =>
    let run := found.run
    let time := seconds found.tenths
    let proved := (job.names.filter fun name => (run.statusOf name).name == "proved").length
    let first := match job.stateOf ended running with
      | .certified =>
        s!"{subject}: certified. Lean accepted the file in {time} seconds, and each of the " ++
        s!"{theorems} is proved with permitted axioms only."
      | .stopped =>
        s!"{subject}: not certified. Lean used its time, and the server stopped it after " ++
        s!"{time} seconds."
      | _ =>
        s!"{subject}: not certified. Lean ran for {time} seconds and " ++
        (if run.elaborated then "accepted the file" else "did not accept the file") ++
        s!", and {proved} of the {theorems} " ++
        s!"{if proved == 1 then "is" else "are"} proved with permitted axioms only." ++
        (if run.elaborated then ""
         else " If a file of the workspace changed after the call of certify, call certify " ++
              "again.")
    let shown := match found.replay with
      | some { result := .failed, output, .. } => output
      | _ => found.output
    let last :=
      if job.stateOf ended running == .certified then
        ["The files of the certificate are cert/Cert.lean and cert/certificate.json in the " ++
         "directory of the version."]
      else if shown.isEmpty then []
      else
        (if found.replay.any (·.result == .failed) then
           "The output of the kernel checker starts with these lines:"
         else "The output of Lean starts with these lines:") :: shown.splitOn "\n"
    [first] ++ (found.replay.map replayLine).toList ++ [job.sentence] ++
    (job.theorems.map fun (name, states) => theoremLine run name states) ++
    (job.omitted.map fun why => s!"- {why}") ++ last

end Job

end Baroco.Cert
