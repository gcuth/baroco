import Baroco.Lexicon.Trigger
import Baroco.Source.Token

/-!
# The lexicon

The lexicon declares word classes as data. A style rule names a class, so a
change to the banned words is a change of data, not of code.

A member of a class is one of three kinds: a form in lower case; a multiword
entry, which is a list of forms; or a lemma with a part of speech, such as
`leverage/VERB`. An entry with a part of speech applies only when a syntax
annotation gives lemmas and parts of speech. With such an annotation, a form
is also compared with the lemma of a word.

The lexicon writes each form as its key (`Source.formKey`): ASCII letters in
lower case and, in a form of two characters or more, the typewriter apostrophe
and the hyphen-minus. A word of a text is compared by the key of its form, so
`Here’s` matches `here` and `'s`.

Three lexicon documents merge: the base lexicon holds the closed classes for
every text, the house lexicon holds the additions of the owner, and the local
lexicon holds the decisions for one workspace. A later document adds members.
It removes a member of a class only with an explicit drop, and each report
lists the drops.

The lexicon also gives a register to a word: `technical`, `proper`, `rare` or
`plain`. A document can name the reader who decided a register.

A text can use a technical term in more than one sense. The lexicon then
names the senses of the word, each with an id: a decision about one document,
as a register is.

The lexicon holds the triggers too: the forms that raise an obligation
(`Baroco.Lexicon.Trigger`).
-/

namespace Baroco

/-- A member of a class of the lexicon. -/
inductive Member where
  /-- The key of a form, such as `delve`. -/
  | form (form : String)
  /-- A multiword entry: keys of forms that follow each other in the text. -/
  | phrase (forms : List String)
  /-- A lemma with a part of speech, such as `leverage/VERB`. -/
  | tagged (lemma upos : String)
  deriving DecidableEq, Repr

instance : Coe String Member := ⟨Member.form⟩

/-- A member as text for a reader: the form, the forms of a multiword member with spaces
between them, or the lemma and the part of speech with `/` between them. -/
def Member.text : Member → String
  | .form single => single
  | .phrase several => " ".intercalate several
  | .tagged lemma upos => s!"{lemma}/{upos}"

/-- The register of a word: a decision about a word that is not a common word. -/
inductive Register where
  /-- A term of a field. The text must define it or the reader must know it. -/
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

/-- Each register. -/
def Register.all : List Register := [.technical, .proper, .rare, .plain]

/-- The register with the name `name`. -/
def Register.parse (name : String) : Option Register := Register.all.find? (·.toString == name)

/-- A lexicon: word classes, registers of words, and the members that were dropped. -/
structure Lexicon where
  /-- The classes, each with its name and its members. -/
  classes : List (String × List Member)
  /-- The register of each word that has one. A word is the key of a form. -/
  register : List (String × Register) := []
  /-- The drops: each names a class and a member that is not in the class any more. -/
  drops : List (String × Member) := []
  /-- Who decided the register of a word: the name of a reader, for each word whose decision
  has a name. -/
  decided : List (String × String) := []
  /-- The senses of each word that the text uses in more than one sense: the id of each
  sense. A word is the key of a form. -/
  senses : List (String × List String) := []
  /-- Who added a member to a class: the class, the member and the name of the reader, for
  each member that a reader added. -/
  added : List (String × Member × String) := []
  /-- The triggers: the forms that raise an obligation. -/
  triggers : List Trigger := []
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

/-- The members of the class `name` that are a lemma with a part of speech: the key of the
lemma and the name of the part of speech. -/
def tagged (lexicon : Lexicon) (name : String) : List (String × String) :=
  (lexicon.entries name).filterMap fun entry => match entry with
    | .tagged lemma upos => some (lemma, upos)
    | _ => none

/-- Is `form` a member of the class `name`? The form is compared by its key. -/
def has (lexicon : Lexicon) (name form : String) : Bool :=
  (lexicon.members name).contains (Source.formKey form)

/--
The numbers of the members of the class `name` that are single forms
(`Source.codeOfKey`).

A check that reads each word of a text compares the number of the key of the
word (`Word.code`) with these numbers, and not the strings: the kernel of
Lean compares numbers fast. Such a check gets the numbers one time, before it
reads the words.
-/
def formCodes (lexicon : Lexicon) (name : String) : List Nat :=
  (lexicon.members name).map Source.codeOfKey

/-- The numbers of the forms of each multiword member of the class `name`. -/
def phraseCodes (lexicon : Lexicon) (name : String) : List (List Nat) :=
  (lexicon.phrases name).map (·.map Source.codeOfKey)

/-- The numbers of the words with the register `technical`: the declared terms. -/
def termCodes (lexicon : Lexicon) : List Nat :=
  (lexicon.register.filter (·.2 == .technical)).map fun (key, _) => Source.codeOfKey key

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

/-- The register of a word, compared by its key. -/
def registerOf (lexicon : Lexicon) (form : String) : Option Register :=
  lexicon.register.lookup (Source.formKey form)

/-- The ids of the senses of a word, compared by its key. A word with one sense has none. -/
def sensesOf (lexicon : Lexicon) (form : String) : List String :=
  (lexicon.senses.lookup (Source.formKey form)).getD []

/-- Is the word a declared term: has it the register `technical`? -/
def isTerm (lexicon : Lexicon) (form : String) : Bool :=
  lexicon.registerOf form == some .technical

/-- The reader who decided the register of a word, compared by its key, if the decision has
the name of a reader. -/
def deciderOf (lexicon : Lexicon) (form : String) : Option String :=
  lexicon.decided.lookup (Source.formKey form)

/-- The classes without the dropped members. -/
private def withoutDropped (classes : List (String × List Member))
    (drops : List (String × Member)) : List (String × List Member) :=
  classes.map fun (name, members) =>
    (name, members.filter fun member => !drops.contains (name, member))

/--
The lexicon with the content of both.

The later lexicon `addition` adds classes and members, replaces the register
of a word, and adds drops. A dropped member is in no class of the result, also
when the later lexicon adds it again. With the register of a word, the later
lexicon also replaces who decided it. The later lexicon replaces the senses of
a word too. The readers who added members are those
of both, with those of the later lexicon first. The later lexicon replaces a
trigger of the same kind with the same forms, and its other triggers come
after those of the earlier lexicon.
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
