import Baroco.Oblig.Kind
import Baroco.Source.Token
import Baroco.Syntax.Row

/-!
# Triggers

A trigger is a form, or forms that follow each other, that raise an
obligation of one kind. The triggers are data of the lexicon, so a new
connective is a change of data (the specification, section 8.1 and appendix
B).

The forms of the kind `SCOPE` raise no obligation of their own. They are
scope-bearing forms, as the modal words and the quantifiers are too: a
sentence with two of them or more raises one obligation. Such a form can be
`weak`, as the form `a` is: a sentence with weak forms only raises nothing.

The forms of the kind `NEGC` are of two sorts: a negation, such as `not`, and
a correction form, such as `but`. A negation with a correction form after it
raises one obligation. The forms of the kind `RANGE` are of two sorts too:
the start form `from`, and an end form, such as `to`. So are the forms of the
kind `CMP`: a comparative, such as `more`, and the end form `than`, which
gives the standard of a comparison.

A form of a trigger is the key of a form. The form `*` is any one word with
a letter or a digit, as in `on * 's account`.

Some triggers are `narrow`: most uses of the form raise no question. The form
`that` is the main case, because most of its uses are not referential. A
narrow trigger names parts of speech. It raises an obligation only in a
paragraph with a syntax annotation, where the row of its first word has one
of these parts of speech.
-/

namespace Baroco

open Baroco.Source

/-- A trigger of the lexicon. -/
structure Trigger where
  /-- The kind of obligation that the trigger raises. -/
  kind : Oblig.Kind
  /-- The forms of the trigger, each as its key. The form `*` is any one word. -/
  forms : List String
  /-- For a connective: the relations that it can signal. -/
  types : List Oblig.Link := []
  /-- The parts of speech of a narrow trigger. A trigger with no part of speech here is not
  narrow. -/
  narrow : List Syntax.Upos := []
  /-- For a form of the kind `SCOPE`: is the form weak? A weak form, such as `a`, counts
  only in a sentence that has a scope-bearing form that is not weak. -/
  weak : Bool := false
  /-- For a form of the kind `NEGC`: is the form a correction form, such as `but`? Each other
  form of the kind is a negation. -/
  correction : Bool := false
  /-- For a form of the kind `RANGE`: is the form an end form, such as `to`? Each other form
  of the kind is a start form. For a form of the kind `CMP`: is the form an end form, such
  as `than`? Each other form of the kind is a comparative. -/
  closing : Bool := false
  deriving DecidableEq, Repr

namespace Trigger

/-- The form of a trigger that is any one word. -/
def anyWord : String := "*"

/-- The number that stands for the form that is any one word. No key has this number. -/
def anyCode : Nat := 0

/-- The number of each form of a trigger (`Source.codeOfKey`), and `anyCode` for the form
that is any one word. A check compares a word with a form by their numbers. -/
def codes (trigger : Trigger) : List Nat :=
  trigger.forms.map fun form => if form == anyWord then anyCode else codeOfKey form

/-- The trigger as text for a reader: its forms with a space between each two of them. -/
def text (trigger : Trigger) : String := " ".intercalate trigger.forms

/-- Is the trigger narrow? -/
def isNarrow (trigger : Trigger) : Bool := !trigger.narrow.isEmpty

/-- Do the words start with the forms of a trigger, which are given by their numbers
(`codes`)? A word is compared by the number of its key. The form `*` is a word with a letter
or a digit. -/
def startsAt : List Nat → List Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | code :: more, word :: rest =>
    (if code == anyCode then word.isLexical else word.code == code) && startsAt more rest

/-- Does the trigger raise an obligation at a word with the row `row`? A trigger that is not
narrow does. A narrow trigger does if the word has a row with one of its parts of speech. -/
def raises (trigger : Trigger) (row : Option Syntax.Row) : Bool :=
  !trigger.isNarrow || row.any fun found => trigger.narrow.contains found.upos

end Trigger

/-- The triggers of the kinds `kinds` at the start of the words: the triggers with the most
forms among those that match, in the order of the list. Each trigger has the numbers of its
forms (`Trigger.codes`): a caller that reads many words computes them one time. -/
def triggersAt (triggers : List (Trigger × List Nat)) (kinds : List Oblig.Kind)
    (words : List Word) : List Trigger :=
  let found := (triggers.filter fun (trigger, codes) =>
    kinds.contains trigger.kind && Trigger.startsAt codes words).map (·.1)
  found.filter fun trigger => found.all (·.forms.length ≤ trigger.forms.length)

/-- The trigger of the kind `kind` at the start of the words: the trigger with the most
forms among those that match. Of two such triggers, the first one in the list wins. -/
def triggerAt (triggers : List Trigger) (kind : Oblig.Kind) (words : List Word) :
    Option Trigger :=
  (triggersAt (triggers.map fun trigger => (trigger, trigger.codes)) [kind] words).head?

end Baroco
