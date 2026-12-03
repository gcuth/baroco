import Baroco.State.Check
import BarocoTest.State.Terms

/-!
# Tests for `Baroco.State.Probe`
-/

namespace BarocoTest.State.Probe

open Baroco
open Baroco.Report
open Baroco.State
open BarocoTest.State.Terms (lateWalk late lateReading lexicon walk)

/-- The background terms that the text of the tests of the terms needs, for a profile with
the background terms `background`. In that text, the term `machine` has its definition after
its first use, and the term `device` has no definition. -/
def needed (background : List String) : List String :=
  neededBackground faultFindings (lateWalk background)

-- The text needs a background term that it uses with no definition in time: without the
-- term in the profile, the checks give a finding more.
#guard needed ["device"] = ["device"]
#guard needed ["machine"] = ["machine"]
-- The terms are in the order of their first uses, and not in the order of the profile.
#guard needed ["device", "machine"] = ["machine", "device"]
-- A background term that the text does not use, and a term that is no background term, are
-- not in the list.
#guard needed ["qualia", "device"] = ["device"]
#guard needed [] = []
-- A background term that the text defines before its first use is not a term that the text
-- needs: the profile can do without it.
#guard neededBackground faultFindings
    (walk "A machine is a device. The machine works." (lexicon ["machine"])
      { lateReading with
        units := [{ BarocoTest.State.Step.unit "d1" 0 5 with force := .define },
                  BarocoTest.State.Step.unit "u2" 6 9]
        answers := [(⟨⟨1⟩, .term, 1⟩, .given (.defined "d1"))] } ["machine"]) = []
-- The probe reads the checks as a function: with no check, the text needs no term.
#guard neededBackground (fun _ => []) (lateWalk ["device", "machine"]) = []

/-! ## The finding -/

-- The finding is a note about the document as a whole, with the terms as its evidence.
#guard (backgroundFindings faultFindings (lateWalk ["device", "machine"])).map
    (fun finding => (finding.check, finding.severity.toString, finding.place, finding.evidence)) =
  [("READ-BACKGROUND", "note", none, [("terms", .texts ["machine", "device"])])]
#guard (backgroundFindings faultFindings (lateWalk ["device", "machine"])).map (·.message) =
  ["The text needs these background terms of the profile sceptic: \"machine\" and " ++
   "\"device\". A reader who does not know such a term has a finding at its first use."]
#guard (backgroundFindings faultFindings (lateWalk ["device"])).map (·.message) =
  ["The text needs this background term of the profile sceptic: \"device\". A reader who " ++
   "does not know such a term has a finding at its first use."]
#guard backgroundFindings faultFindings (lateWalk []) = []
-- The findings of the tier have the faults, and then the finding of the probe. A profile
-- with each term of the text has no fault of the terms, and the probe says what it needs.
#guard (walkFindings (lateWalk ["device", "machine"])).map (·.check) = ["READ-BACKGROUND"]
#guard (walkFindings (lateWalk ["device"])).map (·.check) = ["READ-TERM-LATE", "READ-BACKGROUND"]
#guard (backgroundFindings faultFindings (lateWalk ["device"])).all fun finding =>
  finding.readers == ["b1"] && finding.repairs == repairsOf "READ-BACKGROUND" &&
    !finding.repairs.isEmpty
#guard quoted ["a"] = "\"a\"" && quoted ["a", "b", "c"] = "\"a\", \"b\" and \"c\""

/-! ## The kernel evaluates the probe -/

example : needed ["device", "machine"] = ["machine", "device"] := by decide +kernel

end BarocoTest.State.Probe
