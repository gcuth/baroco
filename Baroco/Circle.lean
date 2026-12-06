/-!
# Circles in a relation

Some checks look for names that lead to each other: definitions that use
each other, and steps that rest on each other. `circles` finds every such set
in a relation between names. Every function recurses structurally, with fuel
to bound the search, so the kernel can evaluate it.
-/

namespace Baroco

/-- Extends `found` with every name reachable from it along the relation. `uses` maps each
name to the names it leads to in one move. `fuel` must be at least the number of names in the
relation. -/
def reach (uses : List (String × List String)) : Nat → List String → List String
  | 0, found => found
  | fuel + 1, found =>
    let next := ((found.flatMap fun name => (uses.lookup name).getD []).filter
      (!found.contains ·)).eraseDups
    if next.isEmpty then found else reach uses fuel (found ++ next)

/-- Names that `name` leads to along the relation, in one move or more. `name` itself is in
the result only if some path leads from it back to itself. -/
def reached (uses : List (String × List String)) (name : String) : List String :=
  reach uses uses.length ((uses.lookup name).getD [])

/-- Every set of names that lead to each other, each listed once and in relation order. A
name that leads to itself, but to no other name that leads back, forms a circle of one. -/
def circles (uses : List (String × List String)) : List (List String) :=
  uses.filterMap fun (name, _) =>
    let circle := (uses.map (·.1)).filter fun other =>
      (reached uses name).contains other && (reached uses other).contains name
    if circle.head? == some name then some circle else none

end Baroco
