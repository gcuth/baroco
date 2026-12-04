/-!
# Numbers and lists in a line of text

A line of text frequently gives a number of things, or names some things.
`counted` writes a number with a noun in the singular or in the plural.
`joined` and `quoted` write a list of names with commas and the word `and`.
-/

namespace Baroco

/-- A number and a noun, such as `1 word` or `3 words`. The plural of the noun must be the
noun and `s`. -/
def counted (count : Nat) (noun : String) : String :=
  s!"{count} {noun}{if count == 1 then "" else "s"}"

/-- Some names in a message: `a and b`, or `a, b and c`. -/
def joined (names : List String) : String :=
  match names.reverse with
  | [] => ""
  | [only] => only
  | last :: before => s!"{", ".intercalate before.reverse} and {last}"

/-- Some terms in a message, each in quotation marks: `"a" and "b"`, or `"a", "b" and "c"`. -/
def quoted (terms : List String) : String := joined (terms.map fun term => s!"\"{term}\"")

end Baroco
