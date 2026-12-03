import Baroco.Wire.State

/-!
# Tests for `Baroco.Wire.State`
-/

namespace BarocoTest.Wire.State

open Baroco
open Baroco.State

/-- A profile that accepts an argument and a definition. -/
def sceptic : Profile := { name := "sceptic", grounds := ["defined", "argued"] }

/-- A commitment of a unit to the proposition `P`. -/
def commit (ground : Ground) (polarity : Bool := true) : Commit :=
  { holder := .named "smith", prop := "P", polarity, ground, unit := "u1" }

-- A commitment has its holder, its proposition, its polarity, the sort of its ground, its
-- unit, and the verdict of the profile on the ground.
#guard (Wire.commitJson sceptic (commit .bare)).compress =
  "{\"accepted\":false,\"ground\":\"bare\",\"holder\":\"smith\",\"polarity\":true," ++
  "\"prop\":\"P\",\"unit\":\"u1\"}"
#guard (Wire.commitJson sceptic (commit .defined false)).compress =
  "{\"accepted\":true,\"ground\":\"defined\",\"holder\":\"smith\",\"polarity\":false," ++
  "\"prop\":\"P\",\"unit\":\"u1\"}"
-- A ground of the sort `argued` has the id of its step.
#guard (Wire.commitJson sceptic (commit (.argued "s2"))).compress =
  "{\"accepted\":true,\"ground\":\"argued\",\"holder\":\"smith\",\"polarity\":true," ++
  "\"prop\":\"P\",\"step\":\"s2\",\"unit\":\"u1\"}"
-- A state has a list for each field. The empty state has seven empty lists.
#guard (Wire.stateJson sceptic {}).compress =
  "{\"chains\":[],\"commits\":[],\"defined\":[],\"objections\":[],\"path\":[]," ++
  "\"promises\":[],\"questions\":[]}"
#guard (Wire.stateJson sceptic
    { defined := ["machine"], chains := ["m1", "k1"], path := ["s2", "s1"]
      questions := ["O:p02:QUEST:0"], promises := ["O:p02:PROM:13"]
      objections := [("N", "u7")] }).compress =
  "{\"chains\":[\"m1\",\"k1\"],\"commits\":[],\"defined\":[\"machine\"]," ++
  "\"objections\":[{\"prop\":\"N\",\"unit\":\"u7\"}],\"path\":[\"s2\",\"s1\"]," ++
  "\"promises\":[\"O:p02:PROM:13\"],\"questions\":[\"O:p02:QUEST:0\"]}"

end BarocoTest.Wire.State
