/-!
# The circles of a relation

Some checks look for things that lead to each other: definitions that use
each other, and steps that rest on each other. `circles` gives each such set
for a relation between names. Each function recurses structurally, with fuel
for the search, so the kernel can evaluate it.
-/

namespace Baroco

/-- The names that the names `found` lead to along a relation, with these names. The
relation has, for a name, the names that it leads to in one move. `fuel` is not smaller than
the number of the names of the relation. -/
def reach (uses : List (String × List String)) : Nat → List String → List String
  | 0, found => found
  | fuel + 1, found =>
    let next := ((found.flatMap fun name => (uses.lookup name).getD []).filter
      (!found.contains ·)).eraseDups
    if next.isEmpty then found else reach uses fuel (found ++ next)

/-- The names that a name leads to along a relation, in one move or in more. A name is in
the result only if a way goes from the name back to it. -/
def reached (uses : List (String × List String)) (name : String) : List String :=
  reach uses uses.length ((uses.lookup name).getD [])

/-- The circles of a relation: each set of names that lead to each other, in the order of
the relation. A name that leads to itself is a circle of one name. Each circle is in the
result one time. -/
def circles (uses : List (String × List String)) : List (List String) :=
  uses.filterMap fun (name, _) =>
    let circle := (uses.map (·.1)).filter fun other =>
      (reached uses name).contains other && (reached uses other).contains name
    if circle.head? == some name then some circle else none

end Baroco
