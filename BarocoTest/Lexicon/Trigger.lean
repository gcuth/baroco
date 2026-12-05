import Baroco.Lexicon.Lex
import Baroco.Source.Block

/-!
# Tests for `Baroco.Lexicon.Trigger`
-/

namespace BarocoTest.Lexicon.Trigger

open Baroco
open Baroco.Source
open Baroco.Syntax

/-- The triggers of the tests: two triggers of the kind `CONN` that share a form, a `narrow`
trigger, a trigger of the kind `REF`, and a trigger with a place for any one word. -/
def triggers : List Trigger :=
  [{ kind := .conn, forms := ["if"], types := [.condition] },
   { kind := .conn, forms := ["only", "if"], types := [.condition] },
   { kind := .conn, forms := ["for"], types := [.inference, .explanation]
     narrow := [.sconj, .cconj] },
   { kind := .ref, forms := ["it"] },
   { kind := .attr, forms := ["on", "*", "'s", "account"] }]

/-- The words of the first block of a text. -/
def words (text : String) : List Word := ((segment text.toList).head?.map (·.words)).getD []

/-- The forms of the trigger of a kind at the start of the words of a text. -/
def found (kind : Oblig.Kind) (text : String) : Option (List String) :=
  (triggerAt triggers kind (words text)).map (·.forms)

/-! ## The trigger at a word -/

-- A trigger matches the words at the start of a list, each by its key.
#guard found .conn "if it holds" = some ["if"] && found .conn "If it holds" = some ["if"]
#guard found .ref "It holds" = some ["it"] && found .ref "holds it" = none
-- The longest trigger of the kind wins.
#guard found .conn "only if it holds" = some ["only", "if"]
#guard found .conn "only it holds" = none
-- A trigger of another kind is no trigger of the kind.
#guard found .ref "if it holds" = none && found .stance "if it holds" = none
-- The form `*` is any one word with a letter or a digit.
#guard found .attr "On Kant's account" = some ["on", "*", "'s", "account"]
#guard found .attr "on ,'s account" = none && found .attr "on Kant's view" = none
-- A list with fewer words than the trigger has no match.
#guard found .conn "only" = none && found .conn "" = none
#guard (triggers.map (·.text)) = ["if", "only if", "for", "it", "on * 's account"]

/-! ## The trigger of some kinds at a word -/

/-- Scope-bearing forms of three kinds. The form `a` is weak. -/
def bearing : List Trigger :=
  [{ kind := .scope, forms := ["a"], weak := true }, { kind := .scope, forms := ["no", "one"] },
   { kind := .quant, forms := ["a", "few"] }, { kind := .quant, forms := ["no"] },
   { kind := .modal, forms := ["must"] }, { kind := .scope, forms := ["must"], weak := true }]

/-- The triggers `bearing`, each with the numbers of its forms. -/
def coded : List (Trigger × List Nat) := bearing.map fun trigger => (trigger, trigger.codes)

-- The number of a form is the number of its key, and the form `*` has the number of no key.
#guard ({ kind := .conn, forms := ["only", "if"] } : Trigger).codes =
  ["only", "if"].map codeOfKey
#guard ({ kind := .negc, forms := ["not", "*", "but"] } : Trigger).codes =
  [codeOfKey "not", Trigger.anyCode, codeOfKey "but"]
#guard Trigger.startsAt [codeOfKey "not", Trigger.anyCode] (words "Not it.")
#guard !Trigger.startsAt [codeOfKey "not", Trigger.anyCode] (words "Not .")

/-- The kind and the forms of each trigger of the scope-bearing kinds at the start of the
words of a text. -/
def borne (text : String) : List (String × List String) :=
  (triggersAt coded Oblig.Kind.scopeBearing (words text)).map fun trigger =>
    (trigger.kind.name, trigger.forms)

-- The triggers of the kinds match as one list: the triggers with the most forms win.
#guard borne "a few dogs" = [("QUANT", ["a", "few"])] && borne "a dog" = [("SCOPE", ["a"])]
#guard borne "no one came" = [("SCOPE", ["no", "one"])] && borne "no dog" = [("QUANT", ["no"])]
-- Two triggers with the same number of forms are in the order of the list.
#guard borne "must go" = [("MODAL", ["must"]), ("SCOPE", ["must"])]
#guard (triggersAt coded [.scope] (words "must go")).map (·.weak) = [true]
#guard triggersAt coded [] (words "a few dogs") = [] && borne "dogs" = []

/-! ## Narrow triggers -/

/-- A row with the part of speech `upos`. -/
def row (upos : Upos) : Row :=
  { word := 0, sentence := 0, form := "for", lemma := "for", upos, features := []
    head := none, relation := .root }

/-- The trigger with the first form `form`. -/
def named (form : String) : Option Trigger := triggers.find? (·.forms.head? == some form)

-- A narrow trigger raises an obligation only with a row that has one of its parts of speech.
#guard (named "for").map (·.raises none) = some false
#guard (named "for").map (·.raises (some (row .sconj))) = some true
#guard (named "for").map (·.raises (some (row .adp))) = some false
-- A trigger that is not narrow raises an obligation with each row and with no row.
#guard (named "if").map (fun trigger => trigger.raises none && trigger.raises (some (row .adp))) =
  some true
#guard (triggers.filter (·.isNarrow)).map (·.text) = ["for"]

/-! ## The triggers of two lexicons -/

-- A later lexicon replaces the trigger of a kind with the same forms, and adds its other
-- triggers after those of the earlier lexicon.
#guard (({ classes := [], triggers } : Lexicon).merge
    { classes := []
      triggers := [{ kind := .conn, forms := ["if"], types := [.condition, .alternative] },
                   { kind := .ref, forms := ["if"] }] }).triggers.map
    (fun trigger => (trigger.kind.name, trigger.text, trigger.types.length)) =
  [("CONN", "only if", 1), ("CONN", "for", 2), ("REF", "it", 0), ("ATTR", "on * 's account", 0),
   ("CONN", "if", 2), ("REF", "if", 0)]

/-! ## The kernel evaluates the match -/

example : (triggerAt triggers .conn
    [{ index := 0, token := 0, chars := "Only".toList, start := 0, stop := 4 },
     { index := 1, token := 1, chars := "if".toList, start := 5, stop := 7 }]).map (·.forms) =
    some ["only", "if"] := by
  decide +kernel

end BarocoTest.Lexicon.Trigger
