/-!
# The repairs of the checks of the coherence of a text

A finding says what an author can do about it (the specification, section
10.2). Each check has its repairs in one table, so each finding of a check
has the same repairs, and a test can read all of them.
-/

namespace Baroco.State

/-- The repairs of each check: the id of the check, and what an author can do about a
finding of it. -/
def repairs : List (String × List String) :=
  [("READ-TERM-UNDEF",
    ["Define the term before its first use.",
     "If the readers of the text know the term, add it to the background of the profile."]),
   ("READ-TERM-LATE",
    ["Move the definition before the first use of the term.",
     "Say at the first use that the definition comes later."]),
   ("READ-TERM-CIRC",
    ["Define one of the terms with words that the reader knows before the definition."]),
   ("READ-TERM-REDEF",
    ["Give the term one definition.", "Use a second term for the second sense."])]

/-- The repairs of a check. A check that the table does not have has none. -/
def repairsOf (check : String) : List String := (repairs.lookup check).getD []

end Baroco.State
