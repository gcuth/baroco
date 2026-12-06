import Baroco.Lexicon.Trigger
import Baroco.Source.Token

/-!
# Lexicon

The lexicon declares word classes as data. A style rule names a class, so
changing the list of banned words changes data, not code.

A class member is one of three kinds: a lower-case form; a multiword entry,
which is a list of forms; or a lemma with a part of speech, such as
`leverage/VERB`. An entry with a part of speech applies only when a syntax
annotation supplies lemmas and parts of speech. With such an annotation, a
form is also matched against a word's lemma.

Every form is stored as its key (`Source.formKey`): lower-case ASCII letters
and, in forms of two or more characters, the typewriter apostrophe and the
hyphen-minus. Words of a text are compared by the key of their form, so
`Here’s` matches `here` and `'s`.

Three lexicon documents merge: the base lexicon holds the closed classes for
every text, the house lexicon holds the owner's additions, and the local
lexicon holds the decisions for one workspace. A later document adds members;
it removes a member only by an explicit drop, and every report lists the
drops.

The lexicon also assigns a register to a word: `technical`, `proper`, `rare`
or `plain`. A document can name the reader who decided a register.

A text can use a technical term in more than one sense. The lexicon then
lists the word's senses, each with an id; like a register, this is a decision
about one document.

The lexicon also holds the triggers: the forms that raise an obligation
(`Baroco.Lexicon.Trigger`).
-/

namespace Baroco

/-- A member of a lexicon class. -/
inductive Member where
  /-- Key of a form, such as `delve`. -/
  | form (form : String)
  /-- A multiword entry: keys of forms that occur in sequence in the text. -/
  | phrase (forms : List String)
  /-- A lemma with a part of speech, such as `leverage/VERB`. -/
  | tagged (lemma upos : String)
  deriving DecidableEq, Repr

instance : Coe String Member := ⟨Member.form⟩

/-- Displays a member: the form itself, the forms of a multiword entry separated by spaces, or
the lemma and part of speech separated by `/`. -/
def Member.text : Member → String
  | .form single => single
  | .phrase several => " ".intercalate several
  | .tagged lemma upos => s!"{lemma}/{upos}"

/-- Register of a word: a decision about a word that is not in common use. -/
inductive Register where
  /-- A term of a field. Either the text defines it or the reader must know it. -/
  | technical
  /-- A proper name. -/
  | proper
  /-- An uncommon word that is not a term. -/
  | rare
  /-- A word that needs no remark. -/
  | plain
  deriving DecidableEq, Repr

/-- The name of a register on the wire. -/
def Register.toString : Register → String
  | .technical => "technical"
  | .proper => "proper"
  | .rare => "rare"
  | .plain => "plain"

/-- All registers. -/
def Register.all : List Register := [.technical, .proper, .rare, .plain]

/-- Parses a register from its name. -/
def Register.parse (name : String) : Option Register := Register.all.find? (·.toString == name)

/-- A lexicon: word classes, registers of words, and the members that were dropped. -/
structure Lexicon where
  /-- The classes, each with its name and members. -/
  classes : List (String × List Member)
  /-- Register of every word that has one. A word here is the key of a form. -/
  register : List (String × Register) := []
  /-- The drops: each names a class and a member that is no longer in it. -/
  drops : List (String × Member) := []
  /-- Who decided a word's register: a reader's name, for every word whose decision names
  one. -/
  decided : List (String × String) := []
  /-- Sense ids of every word that the text uses in more than one sense. A word here is the
  key of a form. -/
  senses : List (String × List String) := []
  /-- Who added a member to a class: the class, the member and the reader's name, for every
  member that a reader added. -/
  added : List (String × Member × String) := []
  /-- The triggers: forms that raise an obligation. -/
  triggers : List Trigger := []
  deriving DecidableEq, Repr

namespace Lexicon

/-- The lexicon with no classes. -/
def empty : Lexicon := { classes := [] }

/-- Members of class `name`. A class that the lexicon lacks has no members. -/
def entries (lexicon : Lexicon) (name : String) : List Member :=
  (lexicon.classes.lookup name).getD []

/-- Members of class `name` that are single forms. -/
def members (lexicon : Lexicon) (name : String) : List String :=
  (lexicon.entries name).filterMap fun entry => match entry with
    | .form form => some form
    | _ => none

/-- Members of class `name` that are multiword entries. -/
def phrases (lexicon : Lexicon) (name : String) : List (List String) :=
  (lexicon.entries name).filterMap fun entry => match entry with
    | .phrase forms => some forms
    | _ => none

/-- Members of class `name` that are a lemma with a part of speech, as pairs of the lemma's
key and the part of speech. -/
def tagged (lexicon : Lexicon) (name : String) : List (String × String) :=
  (lexicon.entries name).filterMap fun entry => match entry with
    | .tagged lemma upos => some (lemma, upos)
    | _ => none

/-- Whether `form` is a member of class `name`. The form is compared by its key. -/
def has (lexicon : Lexicon) (name form : String) : Bool :=
  (lexicon.members name).contains (Source.formKey form)

/--
Codes (`Source.codeOfKey`) of the members of class `name` that are single
forms.

A check that reads every word of a text compares the code of each word's key
(`Word.code`) with these codes instead of comparing strings, because the Lean
kernel compares numbers fast. Such a check computes the codes once, before it
reads the words.
-/
def formCodes (lexicon : Lexicon) (name : String) : List Nat :=
  (lexicon.members name).map Source.codeOfKey

/-- Codes of the forms of every multiword member of class `name`. -/
def phraseCodes (lexicon : Lexicon) (name : String) : List (List Nat) :=
  (lexicon.phrases name).map (·.map Source.codeOfKey)

/-- Codes of the words with the register `technical`: the declared terms. -/
def termCodes (lexicon : Lexicon) : List Nat :=
  (lexicon.register.filter (·.2 == .technical)).map fun (key, _) => Source.codeOfKey key

/-- Number of entries with a part of speech. Without a syntax annotation, these entries do
not apply. -/
def taggedCount (lexicon : Lexicon) : Nat :=
  ((lexicon.classes.flatMap (·.2)).filter fun entry => match entry with
    | .tagged _ _ => true
    | _ => false).length

/-- Appends to `members` every member of `more` that is not already there. -/
private def union (members more : List Member) : List Member :=
  more.foldl (fun all member => if all.contains member then all else all ++ [member]) members

/-- Adds the members `more` to class `name`, appending the class if it is missing. -/
private def addClass (classes : List (String × List Member)) (name : String)
    (more : List Member) : List (String × List Member) :=
  if classes.any (·.1 == name) then
    classes.map fun (other, members) => (other, if other == name then union members more else members)
  else classes ++ [(name, union [] more)]

/-- Register of a word, compared by its key. -/
def registerOf (lexicon : Lexicon) (form : String) : Option Register :=
  lexicon.register.lookup (Source.formKey form)

/-- Sense ids of a word, compared by its key. A word with one sense has none. -/
def sensesOf (lexicon : Lexicon) (form : String) : List String :=
  (lexicon.senses.lookup (Source.formKey form)).getD []

/-- Whether the word is a declared term, that is, has the register `technical`. -/
def isTerm (lexicon : Lexicon) (form : String) : Bool :=
  lexicon.registerOf form == some .technical

/-- Reader who decided the register of a word, compared by its key, if the decision names a
reader. -/
def deciderOf (lexicon : Lexicon) (form : String) : Option String :=
  lexicon.decided.lookup (Source.formKey form)

/-- Removes the dropped members from the classes. -/
private def withoutDropped (classes : List (String × List Member))
    (drops : List (String × Member)) : List (String × List Member) :=
  classes.map fun (name, members) =>
    (name, members.filter fun member => !drops.contains (name, member))

/--
Merges a later lexicon, `addition`, into an earlier one.

The later lexicon adds classes and members, replaces word registers, and adds
drops. A dropped member is in no class of the result, even when the later
lexicon adds it again. Where the later lexicon replaces a word's register, it
also replaces who decided it. It replaces a word's senses too. The readers who
added members come from both, the later lexicon's first. A later trigger
replaces every earlier trigger of the same kind with the same forms: the
result lists the earlier lexicon's remaining triggers, then all later ones.
-/
def merge (lexicon addition : Lexicon) : Lexicon :=
  let drops := lexicon.drops ++ addition.drops.filter (!lexicon.drops.contains ·)
  let classes := addition.classes.foldl (fun classes (name, more) => addClass classes name more)
    lexicon.classes
  { classes := withoutDropped classes drops
    register := addition.register ++
      lexicon.register.filter fun (form, _) => !addition.register.any (·.1 == form)
    drops
    decided := addition.decided ++
      lexicon.decided.filter fun (form, _) => !addition.register.any (·.1 == form)
    senses := addition.senses ++
      lexicon.senses.filter fun (form, _) => !addition.senses.any (·.1 == form)
    added := addition.added ++ lexicon.added
    triggers :=
      (lexicon.triggers.filter fun trigger => !addition.triggers.any fun later =>
        later.kind == trigger.kind && later.forms == trigger.forms) ++ addition.triggers }

end Lexicon

end Baroco
