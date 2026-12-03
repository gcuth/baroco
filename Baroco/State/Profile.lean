import Baroco.Source.Token

/-!
# Profiles: the readers that a check assumes

A text is coherent for a reader. The reader of a specialist journal knows the
terms of the field, and a sceptic accepts no claim on the word of the author.
A profile describes such a reader (the specification, section 10.1). It has
two lists:

* the background terms: the technical terms that the reader knows, so that
  the text can use them with no definition;
* the sorts of ground that count as support for a proposition. A proposition
  that no step concludes is established for the reader if the reader accepts
  its ground.

A ground says why a reader can take a proposition as established: the reader
knows it (`background`), the text defines it (`defined`), a step of the map
with a premise concludes it (`argued`), the text gives a source or an example
for it (`sourced`, `exemplified`), the author asserts it and gives nothing
more (`bare`), or the text supposes it for the sake of an argument
(`supposed`).

The specification also names, as a third part of a profile, the fact that a
bare claim of the author is acceptable. This fact is in the list of the
sorts: a profile accepts a bare claim if and only if it names the sort
`bare`. So a profile cannot say the two things in two ways.

Three profiles are in the directory `profiles/`: `specialist`, `layperson`
and `sceptic`.
-/

namespace Baroco.State

/-- The ground of a proposition for a reader: why the reader can take it as established. -/
inductive Ground where
  /-- The reader knows it before the text. -/
  | background
  /-- The text defines it. -/
  | defined
  /-- A step of the map with a premise concludes it: the id of the step. -/
  | argued (step : String)
  /-- The text gives a source for it. -/
  | sourced
  /-- The text gives an example for it. -/
  | exemplified
  /-- The author asserts it, and the text gives nothing more. -/
  | bare
  /-- The text supposes it for the sake of an argument. -/
  | supposed
  deriving DecidableEq, Repr

namespace Ground

/-- The name of the sort of a ground. A step of each id gives the same sort. -/
def name : Ground → String
  | .background => "background"
  | .defined => "defined"
  | .argued _ => "argued"
  | .sourced => "sourced"
  | .exemplified => "exemplified"
  | .bare => "bare"
  | .supposed => "supposed"

/-- The names of the sorts of ground, in the order of the specification. -/
def names : List String :=
  ["background", "defined", "argued", "sourced", "exemplified", "bare", "supposed"]

end Ground

/-- A profile: an assumed reader. -/
structure Profile where
  /-- The name of the profile, such as `sceptic`. -/
  name : String
  /-- The background terms: the technical terms that the reader knows, each as the key of a
  form. -/
  background : List String := []
  /-- The names of the sorts of ground that count as support for the reader. -/
  grounds : List String
  deriving DecidableEq, Repr

namespace Profile

/-- Does the ground count as support for the reader of the profile? -/
def accepts (profile : Profile) (ground : Ground) : Bool := profile.grounds.contains ground.name

/-- Is a bare claim of the author acceptable for the reader of the profile? -/
def acceptsBare (profile : Profile) : Bool := profile.accepts .bare

/-- Does the reader of the profile know the term? A term is compared by its key. -/
def knows (profile : Profile) (term : String) : Bool :=
  profile.background.contains (Source.formKey term)

end Profile

end Baroco.State
