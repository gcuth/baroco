import Baroco.Cert.Run

/-!
# Tests for the run of Lean on a certificate file
-/

namespace BarocoTest.Cert.Run

open Baroco.Cert

/-- The three permitted axioms. -/
def permitted : List String := ["propext", "Classical.choice", "Quot.sound"]

/-- A run that Lean ended with no error, with the axioms of three theorems. The name of the
third one has a hyphen. -/
def run : Run :=
  { elaborated := true
    axioms := [("Certificate.cover_ok", permitted), ("Certificate.labels", []),
               ("Certificate.«step_s-1_valid»", ["propext"])] }

-- A theorem is proved if Lean printed its axioms and each one is permitted. A theorem with
-- no axiom is proved.
#guard run.statusOf "cover_ok" == .proved permitted
#guard run.statusOf "labels" == .proved []
#guard run.statusOf "step_s-1_valid" == .proved ["propext"]
#guard printedName "step_s-1_valid" == "Certificate.«step_s-1_valid»"

-- A theorem with no line of axioms is not checked: the name of Lean has the namespace.
#guard run.statusOf "syntax_wf" == .unchecked
#guard ({ run with axioms := [("cover_ok", permitted)] } : Run).statusOf "cover_ok" == .unchecked

-- An axiom outside the permitted three is forbidden: the status names each such axiom. A
-- proof that Lean did not accept has the axiom `sorryAx`.
#guard ({ run with axioms := [("Certificate.cover_ok", ["propext", "sorryAx"])] } : Run).statusOf
  "cover_ok" == .forbidden ["sorryAx"]
#guard ({ run with axioms := [("Certificate.cover_ok", ["Lean.ofReduceBool", "propext"])]
        } : Run).statusOf "cover_ok" == .forbidden ["Lean.ofReduceBool"]

#guard (Status.proved []).name == "proved" && (Status.forbidden ["sorryAx"]).name == "forbidden"
#guard Status.unchecked.name == "unchecked"

-- A run certifies a file if Lean accepted the file and each theorem is proved.
#guard run.certifies ["cover_ok", "labels", "step_s-1_valid"]
#guard run.certifies []
#guard !run.certifies ["cover_ok", "syntax_wf"]
#guard !({ run with elaborated := false } : Run).certifies ["cover_ok"]
#guard !({ run with axioms := [("Certificate.cover_ok", ["sorryAx"])] } : Run).certifies ["cover_ok"]

end BarocoTest.Cert.Run
