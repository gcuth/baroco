import Baroco.State.RState
import Baroco.Wire.Decode

/-!
# Reader state JSON

`schema/reader_state.response.json` describes the format. Every field of a state is a list:

```json
{"defined": ["machine"], "chains": ["m1"],
 "commits": [{"holder": "author", "prop": "C", "polarity": true, "ground": "argued",
              "step": "s2", "unit": "u5", "accepted": true}],
 "path": [], "questions": ["O:p02:QUEST:0"], "promises": [],
 "objections": [{"prop": "N", "unit": "u7"}]}
```

The field `accepted` of a commitment says whether the profile accepts its kind of ground as
support. A ground of the kind `argued` also names its step in the field `step`.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.State

/-- Encodes a commitment for a response. `profile` is the profile the state is computed
for. -/
def commitJson (profile : Profile) (commit : Commit) : Json :=
  let step : List (String × Json) := match commit.ground with
    | .argued id => [("step", id)]
    | _ => []
  let first : List (String × Json) :=
    [("holder", commit.holder.name), ("prop", commit.prop), ("polarity", commit.polarity),
     ("ground", commit.ground.name)]
  let last : List (String × Json) :=
    [("unit", commit.unit), ("accepted", profile.accepts commit.ground)]
  Json.mkObj (first ++ step ++ last)

/-- Encodes a reader state for a response. `profile` is the profile the state is computed
for. -/
def stateJson (profile : Profile) (state : RState) : Json :=
  let texts (items : List String) : Json :=
    Json.arr (items.map fun (item : String) => (item : Json)).toArray
  Json.mkObj
    [("defined", texts state.defined),
     ("chains", texts state.chains),
     ("commits", Json.arr (state.commits.map (commitJson profile)).toArray),
     ("path", texts state.path),
     ("questions", texts state.questions),
     ("promises", texts state.promises),
     ("objections", Json.arr (state.objections.map fun (prop, unit) =>
        Json.mkObj [("prop", prop), ("unit", unit)]).toArray)]

end Baroco.Wire
