import Baroco.Read.Comparison
import Baroco.Wire.Decode

/-!
# The JSON form of a comparison

A response has a comparison as the names of its two sides, the agreement for
each kind of item, and the numbers of the units with no aligned unit.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Read

/-- The fields of a comparison in a response: the sides `a` and `b`, the agreement for each
of the kinds `kinds` that has a rate, and the numbers of the units with no aligned unit. -/
def comparisonFields (comparison : Comparison) (kinds : List String := itemKinds) :
    List (String × Json) :=
  let rates := comparison.rates.filter fun (kind, _, _) => kinds.contains kind
  [("a", (comparison.first : Json)), ("b", (comparison.second : Json)),
   ("rates", Json.arr (rates.map fun (kind, both, agreed) => Json.mkObj
      [("kind", kind), ("compared", both), ("agreed", agreed)]).toArray),
   ("unaligned", Json.mkObj [("a", comparison.firstOnly), ("b", comparison.secondOnly)])]

end Baroco.Wire
