/-!
# The lexicon

The lexicon declares word classes as data. A style rule names a class, so a
change to the banned words is a change of data, not of code.

A member of a class is a form in lower case. Three lexicon documents merge:
the base lexicon holds the closed classes for every text, the house lexicon
holds the additions of the owner, and the local lexicon holds the decisions
for one workspace.
-/

namespace Baroco

/-- A lexicon: word classes, each with its member forms in lower case. -/
structure Lexicon where
  /-- The classes, each with its name and its members. -/
  classes : List (String × List String)
  deriving DecidableEq, Repr

namespace Lexicon

/-- The lexicon with no class. -/
def empty : Lexicon := { classes := [] }

/-- The members of the class `name`. A class that the lexicon does not have has no member. -/
def members (lexicon : Lexicon) (name : String) : List String :=
  (lexicon.classes.lookup name).getD []

/-- Is `form` a member of the class `name`? The form is compared in lower case. -/
def has (lexicon : Lexicon) (name form : String) : Bool :=
  (lexicon.members name).contains form.toLower

/-- `members` and each of `more` that is not yet in the list. -/
private def union (members more : List String) : List String :=
  more.foldl (fun all form => if all.contains form then all else all ++ [form]) members

/-- The classes `classes` with the members `more` added to the class `name`. -/
private def addClass (classes : List (String × List String)) (name : String)
    (more : List String) : List (String × List String) :=
  if classes.any (·.1 == name) then
    classes.map fun (other, members) => (other, if other == name then union members more else members)
  else classes ++ [(name, union [] more)]

/-- The lexicon with the classes and members of both. A later lexicon only adds. -/
def merge (lexicon addition : Lexicon) : Lexicon :=
  { classes := addition.classes.foldl (fun classes (name, more) => addClass classes name more)
      lexicon.classes }

end Lexicon

end Baroco
