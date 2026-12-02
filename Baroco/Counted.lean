/-!
# A number and a noun

A line of text frequently gives a number of things. `counted` writes the
number with the noun in the singular or in the plural.
-/

namespace Baroco

/-- A number and a noun, such as `1 word` or `3 words`. The plural of the noun must be the
noun and `s`. -/
def counted (count : Nat) (noun : String) : String :=
  s!"{count} {noun}{if count == 1 then "" else "s"}"

end Baroco
