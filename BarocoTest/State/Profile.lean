import Baroco.State.Profile

/-!
# Tests for `Baroco.State.Profile`
-/

namespace BarocoTest.State.Profile

open Baroco.State

/-! ## Grounds -/

-- The sorts of ground, in the order of the specification, section 10.1. A ground that a
-- step gives has the id of the step.
#guard Ground.names =
  ["background", "defined", "argued", "sourced", "exemplified", "bare", "supposed"]
#guard [Ground.background, .defined, .argued "s1", .sourced, .exemplified, .bare, .supposed].map
    (·.name) = Ground.names
#guard (Ground.argued "s1").name = (Ground.argued "s2").name

/-! ## Profiles -/

/-- A reader who accepts no bare claim, and who knows one term. -/
def sceptic : Profile :=
  { name := "sceptic", background := ["supervenience"]
    grounds := ["background", "defined", "argued", "sourced"] }

/-- A reader who accepts each ground but a supposition. -/
def specialist : Profile :=
  { name := "specialist"
    grounds := ["background", "defined", "argued", "sourced", "exemplified", "bare"] }

-- A profile accepts the sorts of ground that it names. A step of each id is the same sort.
#guard sceptic.accepts .defined && sceptic.accepts (.argued "s7") && !sceptic.accepts .bare
#guard !sceptic.accepts .exemplified && !sceptic.accepts .supposed
#guard specialist.accepts .bare && specialist.accepts .exemplified && !specialist.accepts .supposed
-- A bare claim of the author is acceptable for a profile that accepts the ground `bare`.
#guard specialist.acceptsBare && !sceptic.acceptsBare
-- A profile knows its background terms, by the key of a form.
#guard sceptic.knows "Supervenience" && !sceptic.knows "qualia" && !specialist.knows "supervenience"

/-! ## The kernel evaluates a profile -/

example : (sceptic.accepts (.argued "s1"), sceptic.acceptsBare, sceptic.knows "supervenience") =
    (true, false, true) := by
  decide +kernel

end BarocoTest.State.Profile
