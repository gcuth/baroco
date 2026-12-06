import Baroco.Oblig.Kind
import Baroco.Source.Token
import Baroco.Syntax.Row

/-!
# Triggers

A trigger is a form, or a sequence of forms, that raises an obligation of one
kind. Triggers are lexicon data, so adding a connective changes data, not
code.

Forms of the kind `SCOPE` raise no obligation of their own. They are
scope-bearing forms, like modal words and quantifiers: a sentence with two or
more of them raises one obligation. Such a form can be `weak`, like `a`: a
sentence whose scope-bearing forms are all weak raises nothing.

Forms of the kind `NEGC` come in two sorts: a negation, such as `not`, and a
correction form, such as `but`. A negation followed by a correction form
raises one obligation. `RANGE` forms also come in two sorts: the start form
`from` and an end form such as `to`. So do `CMP` forms: a comparative such as
`more`, and the end form `than`, which introduces the standard of comparison.

Every form of a trigger is the key of a form. The form `*` matches any one
word with a letter or a digit, as in `on * 's account`.

Some triggers are `narrow`: most uses of the form raise no question. `that` is
the main case, because most of its uses are not referential. A narrow trigger
names parts of speech, and raises an obligation only in a paragraph with a
syntax annotation where the row of its first word has one of those parts of
speech.
-/

namespace Baroco

open Baroco.Source

/-- A trigger in the lexicon. -/
structure Trigger where
  /-- Kind of obligation that the trigger raises. -/
  kind : Oblig.Kind
  /-- Forms of the trigger, each as its key. The form `*` matches any one word. -/
  forms : List String
  /-- For a connective: the relations it can signal. -/
  types : List Oblig.Link := []
  /-- Parts of speech of a narrow trigger. A trigger with none here is not narrow. -/
  narrow : List Syntax.Upos := []
  /-- For a `SCOPE` form: whether the form is weak. A weak form, such as `a`, counts only in a
  sentence that also has a scope-bearing form that is not weak. -/
  weak : Bool := false
  /-- For a `NEGC` form: whether it is a correction form, such as `but`. Every other form of
  the kind is a negation. -/
  correction : Bool := false
  /-- For a `RANGE` form: whether it is an end form, such as `to`; every other form of the
  kind is a start form. For a `CMP` form: whether it is an end form, such as `than`; every
  other form of the kind is a comparative. -/
  closing : Bool := false
  deriving DecidableEq, Repr

namespace Trigger

/-- The trigger form that matches any one word. -/
def anyWord : String := "*"

/-- Code that stands for the form `*`. No key has this code. -/
def anyCode : Nat := 0

/-- Code of every form of the trigger (`Source.codeOfKey`), with `anyCode` for `*`. A check
compares a word with a form by their codes. -/
def codes (trigger : Trigger) : List Nat :=
  trigger.forms.map fun form => if form == anyWord then anyCode else codeOfKey form

/-- Displays the trigger: its forms separated by spaces. -/
def text (trigger : Trigger) : String := " ".intercalate trigger.forms

/-- Whether the trigger is narrow. -/
def isNarrow (trigger : Trigger) : Bool := !trigger.narrow.isEmpty

/-- Whether the words start with the forms of a trigger, given by their codes (`codes`). A
word is compared by the code of its key; `*` matches any word with a letter or a digit. -/
def startsAt : List Nat → List Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | code :: more, word :: rest =>
    (if code == anyCode then word.isLexical else word.code == code) && startsAt more rest

/-- Whether the trigger raises an obligation at a word with the row `row`. A trigger that is
not narrow always does; a narrow trigger does only if the word has a row with one of its parts
of speech. -/
def raises (trigger : Trigger) (row : Option Syntax.Row) : Bool :=
  !trigger.isNarrow || row.any fun found => trigger.narrow.contains found.upos

end Trigger

/-- Triggers of the kinds `kinds` that match at the start of the words, keeping only those
with the most forms, in list order. Every trigger comes paired with the codes of its forms
(`Trigger.codes`), so a caller that reads many words computes them once. -/
def triggersAt (triggers : List (Trigger × List Nat)) (kinds : List Oblig.Kind)
    (words : List Word) : List Trigger :=
  let found := (triggers.filter fun (trigger, codes) =>
    kinds.contains trigger.kind && Trigger.startsAt codes words).map (·.1)
  found.filter fun trigger => found.all (·.forms.length ≤ trigger.forms.length)

/-- Trigger of kind `kind` that matches at the start of the words with the most forms.
Between two such triggers, the first in the list wins. -/
def triggerAt (triggers : List Trigger) (kind : Oblig.Kind) (words : List Word) :
    Option Trigger :=
  (triggersAt (triggers.map fun trigger => (trigger, trigger.codes)) [kind] words).head?

end Baroco
