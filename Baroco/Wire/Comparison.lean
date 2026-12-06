import Baroco.Read.Comparison
import Baroco.Wire.Decode

/-!
# Comparison JSON

A response encodes a comparison as the names of its two sides, the agreement rate for each
kind of item, and how many units on each side have no aligned unit on the other.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Read

/-- The response fields for a comparison: the sides `a` and `b`, the agreement for every kind
in `kinds` that has a rate, and the number of unaligned units on each side. -/
def comparisonFields (comparison : Comparison) (kinds : List String := itemKinds) :
    List (String × Json) :=
  let rates := comparison.rates.filter fun (kind, _, _) => kinds.contains kind
  [("a", (comparison.first : Json)), ("b", (comparison.second : Json)),
   ("rates", Json.arr (rates.map fun (kind, both, agreed) => Json.mkObj
      [("kind", kind), ("compared", both), ("agreed", agreed)]).toArray),
   ("unaligned", Json.mkObj [("a", comparison.firstOnly), ("b", comparison.secondOnly)])]

end Baroco.Wire
