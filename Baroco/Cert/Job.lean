import Baroco.Cert.Run
import Baroco.Wire.Sha256

/-!
# Certificate jobs

`certify` writes a certificate file, and the MCP server runs Lean on it. The run is a job: it
can take minutes, so the client asks for its state by the job's handle.

A job has a record: the version and the reader that the certificate is for, the versions of
the executable and of Lean, the hashes of the data that the file restates, and every theorem
in the file with the result it states. The record never changes. Together with what the
server read from the Lean run, it determines the job's state and the document's certificate.
-/

namespace Baroco.Cert

/-- The record of a certificate file's job. -/
structure Job where
  /-- The job's handle. -/
  id : String
  /-- The handle of the document version. -/
  doc : String
  /-- Name of the reader whose reading the certificate covers. -/
  reader : String
  /-- The version of the executable that wrote the file. -/
  baroco : String
  /-- The version of Lean that the executable was built with. -/
  lean : String
  /-- The SHA-256 of each part of the data, as pairs of part name and hash. -/
  hashes : List (String × String)
  /-- The file's theorems, each as its name and the result it states. -/
  theorems : List (String × String)
  /-- The reasons why a step, or an alternative of a step, has no theorem. -/
  omitted : List String
  deriving DecidableEq, Repr

/-- The handle of a certificate file's job: the version handle followed by the first digits
of the file's SHA-256. A different file for the same version gets a different handle. -/
def jobId (doc cert : String) : String :=
  s!"{doc}#{String.ofList ((Wire.sha256 cert).toList.take 8)}"

/-- The state of a job. -/
inductive State where
  /-- Lean is running on the file. -/
  | running
  /-- The job has no result and Lean is not running: the server that started the job stopped
  before the run ended. -/
  | lost
  /-- Lean accepted the file, every theorem is proved with permitted axioms only, and the
  kernel checker did not reject its replay. -/
  | certified
  /-- The run ended, and it does not certify the file. -/
  | failed
  /-- The run used up its time, and the server stopped it. -/
  | stopped
  deriving DecidableEq, Repr

/-- The wire name of a state. -/
def State.name : State → String
  | .running => "running"
  | .lost => "lost"
  | .certified => "certified"
  | .failed => "failed"
  | .stopped => "stopped"

/-- The outcome of the kernel checker's replay of a certificate file. -/
inductive Replayed where
  /-- The checker accepted every declaration in the file and in the modules it imports. -/
  | passed
  /-- The checker rejected the replay. -/
  | failed
  /-- The checker used up its time, and the server stopped it. -/
  | stopped
  /-- The toolchain has no kernel checker. -/
  | absent
  deriving DecidableEq, Repr

/-- The wire name of a replay outcome. -/
def Replayed.name : Replayed → String
  | .passed => "passed"
  | .failed => "failed"
  | .stopped => "stopped"
  | .absent => "absent"

/-- The replay of a certificate file by the toolchain's kernel checker: a second check of the
file, after Lean has accepted it. -/
structure Replay where
  /-- The outcome of the replay. -/
  result : Replayed
  /-- How long the replay took, in tenths of a second. -/
  tenths : Nat
  /-- The start of the checker's output. -/
  output : String
  deriving DecidableEq, Repr

/-- What the server read when a Lean run on a certificate file ended. -/
structure Ended where
  /-- What Lean reported about the file and its theorems. -/
  run : Run
  /-- How long the run took, in tenths of a second. -/
  tenths : Nat
  /-- The start of Lean's output, without the axiom lines. -/
  output : String
  /-- The kernel checker's replay of the file, if the server started one; it starts none for
  a file that Lean rejected. -/
  replay : Option Replay := none
  deriving DecidableEq, Repr

namespace Job

/-- The names of the job's theorems. -/
def names (job : Job) : List String := job.theorems.map (·.1)

/-- The state of the job. `ended` holds the end of the run, if it has ended, and `running`
tells whether the server is running Lean for the job now. -/
def stateOf (job : Job) (ended : Option Ended) (running : Bool) : State :=
  match ended with
  | none => if running then .running else .lost
  | some found =>
    if found.run.stopped then .stopped
    else if found.run.certifies job.names && !found.replay.any (·.result == .failed) then
      .certified
    else .failed

/-- The first digits of a data part's hash, for use in a sentence. -/
def shortHash (job : Job) (part : String) : String :=
  String.ofList (((job.hashes.lookup part).getD "").toList.take 12)

/-- The certificate sentence: what the theorems are about. -/
def sentence (job : Job) : String :=
  s!"For source {job.shortHash "source"}, reading {job.reader}@{job.shortHash "reading"}, " ++
  s!"lexicon {job.shortHash "lexicon"} and baroco {job.baroco} on Lean {job.lean}: the file " ++
  "states these results."

/-- A time in tenths of a second, as seconds with one decimal place. -/
def seconds (tenths : Nat) : String := s!"{tenths / 10}.{tenths % 10}"

/-- The line for a theorem after a run: its result if the theorem is proved, otherwise why
the result is not established. -/
def theoremLine (run : Run) (name states : String) : String :=
  match run.statusOf name with
  | .proved _ => s!"- {name}: {states}"
  | .forbidden axioms =>
    s!"- {name}: not proved. Its proof has the axiom{if axioms.length == 1 then "" else "s"} " ++
    s!"{", ".intercalate axioms} outside the permitted axioms. The file states: {states}"
  | .unchecked =>
    s!"- {name}: not checked. Lean printed no axioms for it. The file states: {states}"

/-- The line of text about the kernel checker's replay of the file. -/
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

/-- The lines of text that describe the job, given how its run stands. -/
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
