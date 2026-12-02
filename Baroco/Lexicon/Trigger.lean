import Baroco.Oblig.Kind
import Baroco.Source.Token
import Baroco.Syntax.Row

/-!
# Triggers

A trigger is a form, or forms that follow each other, that raise an
obligation of one kind. The triggers are data of the lexicon, so a new
connective is a change of data (the specification, section 8.1 and appendix
B).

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
  deriving DecidableEq, Repr

namespace Trigger

/-- The form of a trigger that is any one word. -/
def anyWord : String := "*"

/-- The trigger as text for a reader: its forms with a space between each two of them. -/
def text (trigger : Trigger) : String := " ".intercalate trigger.forms

/-- Is the trigger narrow? -/
def isNarrow (trigger : Trigger) : Bool := !trigger.narrow.isEmpty

/-- Do the words start with the forms of a trigger? A word is compared by its key. The form
`*` is a word with a letter or a digit. -/
def startsAt : List String → List Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | form :: more, word :: rest =>
    (if form == anyWord then word.isLexical else word.key == form) && startsAt more rest

/-- Does the trigger raise an obligation at a word with the row `row`? A trigger that is not
narrow does. A narrow trigger does if the word has a row with one of its parts of speech. -/
def raises (trigger : Trigger) (row : Option Syntax.Row) : Bool :=
  !trigger.isNarrow || row.any fun found => trigger.narrow.contains found.upos

end Trigger

/-- The trigger of the kind `kind` at the start of the words: the trigger with the most
forms among those that match. Of two such triggers, the first one in the list wins. -/
def triggerAt (triggers : List Trigger) (kind : Oblig.Kind) (words : List Word) :
    Option Trigger :=
  (triggers.filter fun trigger => trigger.kind == kind && Trigger.startsAt trigger.forms words).foldl
    (init := none) fun best trigger =>
      match best with
      | some found => if trigger.forms.length > found.forms.length then some trigger else best
      | none => some trigger

end Baroco
