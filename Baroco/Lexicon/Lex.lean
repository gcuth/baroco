/-!
# The lexicon

The lexicon declares word classes as data. A style rule names a class, so a
change to the banned words is a change of data, not of code.

A member of a class is one of three kinds: a form in lower case; a multiword
entry, which is a list of forms; or a lemma with a part of speech, such as
`leverage/VERB`. An entry with a part of speech applies only when a syntax
annotation gives lemmas and parts of speech.

Three lexicon documents merge: the base lexicon holds the closed classes for
every text, the house lexicon holds the additions of the owner, and the local
lexicon holds the decisions for one workspace.
-/

namespace Baroco

/-- A member of a class of the lexicon. -/
inductive Member where
  /-- A form in lower case, such as `delve`. -/
  | form (form : String)
  /-- A multiword entry: forms in lower case that follow each other in the text. -/
  | phrase (forms : List String)
  /-- A lemma with a part of speech, such as `leverage/VERB`. -/
  | tagged (lemma upos : String)
  deriving DecidableEq, Repr

instance : Coe String Member := ⟨Member.form⟩

/-- A lexicon: word classes, each with its members. -/
structure Lexicon where
  /-- The classes, each with its name and its members. -/
  classes : List (String × List Member)
  deriving DecidableEq, Repr

namespace Lexicon

/-- The lexicon with no class. -/
def empty : Lexicon := { classes := [] }

/-- The members of the class `name`. A class that the lexicon does not have has no member. -/
def entries (lexicon : Lexicon) (name : String) : List Member :=
  (lexicon.classes.lookup name).getD []

/-- The members of the class `name` that are single forms. -/
def members (lexicon : Lexicon) (name : String) : List String :=
  (lexicon.entries name).filterMap fun entry => match entry with
    | .form form => some form
    | _ => none

/-- The members of the class `name` that are multiword entries. -/
def phrases (lexicon : Lexicon) (name : String) : List (List String) :=
  (lexicon.entries name).filterMap fun entry => match entry with
    | .phrase forms => some forms
    | _ => none

/-- Is `form` a member of the class `name`? The form is compared in lower case. -/
def has (lexicon : Lexicon) (name form : String) : Bool :=
  (lexicon.members name).contains form.toLower

/-- The number of entries with a part of speech. Without a syntax annotation, these entries
do not apply. -/
def taggedCount (lexicon : Lexicon) : Nat :=
  ((lexicon.classes.flatMap (·.2)).filter fun entry => match entry with
    | .tagged _ _ => true
    | _ => false).length

/-- `members` and each of `more` that is not yet in the list. -/
private def union (members more : List Member) : List Member :=
  more.foldl (fun all member => if all.contains member then all else all ++ [member]) members

/-- The classes `classes` with the members `more` added to the class `name`. -/
private def addClass (classes : List (String × List Member)) (name : String)
    (more : List Member) : List (String × List Member) :=
  if classes.any (·.1 == name) then
    classes.map fun (other, members) => (other, if other == name then union members more else members)
  else classes ++ [(name, union [] more)]

/-- The lexicon with the classes and members of both. A later lexicon only adds. -/
def merge (lexicon addition : Lexicon) : Lexicon :=
  { classes := addition.classes.foldl (fun classes (name, more) => addClass classes name more)
      lexicon.classes }

end Lexicon

end Baroco
