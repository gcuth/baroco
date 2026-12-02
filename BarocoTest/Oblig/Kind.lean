import Baroco.Oblig.Kind

/-!
# Tests for `Baroco.Oblig.Kind`
-/

namespace BarocoTest.Oblig.Kind

open Baroco.Oblig

/-! ## The kinds of obligation -/

-- The kinds of this build, in the order of the specification, with their names in an id.
#guard Kind.all.map (·.name) =
  ["UNIT", "REF", "CONN", "ATTR", "STANCE", "QUEST", "PROM", "BACK"]
#guard Kind.all.all fun kind => Kind.parse kind.name == some kind
-- A name is in upper case, and a kind of a later milestone is no kind of this build.
#guard Kind.parse "CONN" = some .conn && Kind.parse "conn" = none && Kind.parse "SCOPE" = none
-- A sentence raises the kinds `UNIT` and `QUEST`: they have no trigger forms.
#guard (Kind.all.filter (·.hasTriggers)).map (·.name) =
  ["REF", "CONN", "ATTR", "STANCE", "PROM", "BACK"]

/-! ## The relations that a connective can signal -/

#guard Link.all.map (·.name) =
  ["inference", "explanation", "condition", "concession", "contrast", "temporal", "purpose",
   "elaboration", "instance", "restatement", "alternative", "addition", "none"]
#guard Link.all.all fun link => Link.parse link.name == some link
#guard Link.parse "none" = some .unrelated && Link.parse "reason" = none

/-! ## The kernel evaluates the closed lists -/

example : (Kind.parse "REF", Link.parse "inference") = (some .ref, some .inference) := by
  decide +kernel

end BarocoTest.Oblig.Kind
