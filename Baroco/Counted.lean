/-!
# Counts and lists in messages

Messages often state how many things there are, or list them by name.
`counted` writes a number followed by a singular or plural noun. `joined` and
`quoted` write a list of names separated by commas, with `and` before the last.
-/

namespace Baroco

/-- A number and a noun, such as `1 word` or `3 words`. Works only for nouns whose plural
adds `s`. -/
def counted (count : Nat) (noun : String) : String :=
  s!"{count} {noun}{if count == 1 then "" else "s"}"

/-- Names joined for a message: `a and b`, or `a, b and c`. -/
def joined (names : List String) : String :=
  match names.reverse with
  | [] => ""
  | [only] => only
  | last :: before => s!"{", ".intercalate before.reverse} and {last}"

/-- Terms joined for a message, each in quotation marks: `"a" and "b"`, or `"a", "b" and "c"`. -/
def quoted (terms : List String) : String := joined (terms.map fun term => s!"\"{term}\"")

end Baroco
