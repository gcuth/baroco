import Baroco.Source.Token

/-!
# Profiles

A profile describes the reader that a coherence check assumes. A text is coherent only for
some reader: the reader of a specialist journal knows the terms of the field, while a sceptic
accepts no claim on the author's word alone. A profile has two lists:

* the background terms: technical terms the reader already knows, so the text can use them
  without a definition;
* the sorts of ground that count as support. A proposition that no step concludes is
  established for the reader if the reader accepts its ground.

A ground says why a reader can take a proposition as established: the reader already knows it
(`background`), the text defines it (`defined`), a step of the map with at least one premise
concludes it (`argued`), the text gives a source or an example for it (`sourced`,
`exemplified`), the author asserts it and offers nothing more (`bare`), or the text supposes
it for the sake of argument (`supposed`).

Whether the reader accepts a bare claim by the author is not a separate setting: a profile
accepts bare claims if and only if it lists the sort `bare`. That way a profile cannot say the
same thing in two ways.

The directory `profiles/` contains three profiles: `specialist`, `layperson` and `sceptic`.
-/

namespace Baroco.State

/-- The ground of a proposition for a reader: why the reader can take it as established. -/
inductive Ground where
  /-- The reader knows it before reading the text. -/
  | background
  /-- The text defines it. -/
  | defined
  /-- A step of the map with at least one premise concludes it; carries the step id. -/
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

/-- Name of the sort of a ground. Every `argued` ground has the same sort, whatever its
step. -/
def name : Ground → String
  | .background => "background"
  | .defined => "defined"
  | .argued _ => "argued"
  | .sourced => "sourced"
  | .exemplified => "exemplified"
  | .bare => "bare"
  | .supposed => "supposed"

/-- Names of all sorts of ground. -/
def names : List String :=
  ["background", "defined", "argued", "sourced", "exemplified", "bare", "supposed"]

end Ground

/-- A profile: an assumed reader. -/
structure Profile where
  /-- Name of the profile, such as `sceptic`. -/
  name : String
  /-- Background terms: the technical terms the reader knows, each as the key of a form. -/
  background : List String := []
  /-- Names of the sorts of ground that count as support for the reader. -/
  grounds : List String
  deriving DecidableEq, Repr

namespace Profile

/-- Whether the ground counts as support for the reader of the profile. -/
def accepts (profile : Profile) (ground : Ground) : Bool := profile.grounds.contains ground.name

/-- Whether the reader of the profile accepts a bare claim by the author. -/
def acceptsBare (profile : Profile) : Bool := profile.accepts .bare

/-- Whether the reader of the profile knows the term. Terms are compared by key. -/
def knows (profile : Profile) (term : String) : Bool :=
  profile.background.contains (Source.formKey term)

end Profile

end Baroco.State
