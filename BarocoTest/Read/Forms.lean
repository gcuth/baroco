import Baroco.Read.Stored

/-!
# Tests for `Baroco.Read.Forms`, and for the forms of a stored reading
-/

namespace BarocoTest.Read.Forms

open Baroco
open Baroco.Source
open Baroco.Read

/-- A predicate of a signature. -/
def pred (name : String) (arity : Nat := 1) : Logic.Pred := { name, arity, say := name }

/-- The form of a proposition with a text and a lexical map. -/
def formOf (prop text : String) (lex : List LexEntry := []) : PropForm :=
  { prop, text := some text, lex }

/-- An entry of a lexical map with words in the first paragraph. -/
def entry (sym : String) (start stop : Nat) (para : Nat := 1) : LexEntry :=
  { sym, place := some ⟨⟨para⟩, ⟨start, stop⟩⟩ }

/-! ## Liberties -/

-- Each liberty with no note has a name of its own, and the name gives the liberty.
#guard Liberty.plain.length = 14 && (Liberty.plain.map (·.name)).eraseDups.length = 14
#guard Liberty.plain.all fun found => Liberty.parse found.name == some found
#guard Liberty.tenseDropped.name = "tense-dropped"
#guard Liberty.definiteAsUniqueExistential.name = "definite-as-unique-existential"
-- The liberty with a note has the name `other`, and this name gives no liberty with no note.
#guard (Liberty.other "a note").name = "other" && (Liberty.parse "other").isNone
#guard (Liberty.parse "tense").isNone

/-! ## The layer -/

/-- A layer with two symbols and two forms. -/
def stored : Forms :=
  { sig := { preds := [pred "Causes" 2, pred "Event"], consts := [⟨"socrates", "Socrates"⟩] }
    props := [formOf "P1" "all e. Event(e)", formOf "P2" "Event(socrates)"] }

#guard ({} : Forms).isEmpty && !stored.isEmpty
#guard !({ sig := { consts := [⟨"a", "A"⟩] } } : Forms).isEmpty
#guard (stored.of? "P2").map (·.text) = some (some "Event(socrates)") && (stored.of? "P9").isNone
-- The texts of a form: its own text, and then the texts of its alternatives.
#guard ({ formOf "P1" "a" with alts := [{ text := "b", status := .live }] } : PropForm).texts =
  ["a", "b"]
#guard ({ prop := "P1", text := none, reason := "an attitude" } : PropForm).texts = []
-- A symbol of a call takes the place of the stored symbol with its name, and a form of a
-- call takes the place of the stored form of its proposition. The symbols and the forms are
-- in the order of their names.
#guard (stored.merged { sig := { preds := [pred "Before" 2, pred "Event" 3] }
                        props := [formOf "P1" "ex e. Event(e)", formOf "C1" "Event(socrates)"] }) =
  { sig := { preds := [pred "Before" 2, pred "Causes" 2, pred "Event" 3]
             consts := [⟨"socrates", "Socrates"⟩] }
    props := [formOf "C1" "Event(socrates)", formOf "P1" "ex e. Event(e)",
              formOf "P2" "Event(socrates)"] }
#guard stored.merged {} = stored && ({} : Forms).merged stored = stored
-- A stored form goes if its proposition is removed. A form of the call stays.
#guard (stored.merged {} ["P1", "u1"]).props.map (·.prop) = ["P2"]
#guard (stored.merged { props := [formOf "P1" "true"] } ["P1"]).props.map (·.text) =
  [some "true", some "Event(socrates)"]

/-! ## The forms of a stored reading -/

/-- A unit that the author asserts, with the propositions that it expresses. -/
def unit (id : String) (start stop : Nat) (props : List String) (para : Nat := 1)
    (ctx : Ctx := .root) : TextUnit :=
  { id, place := ⟨⟨para⟩, ⟨start, stop⟩⟩, force := .assert, holder := .author, ctx, props }

/-- A reading of two paragraphs. The unit of the second paragraph is in the context of the
supposition of the first paragraph. Each proposition has a form, and each form has an entry
of its lexical map in the unit that expresses its proposition. The last form has an
implicit symbol only. -/
def reading : Reading :=
  { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text, .words] }
    units := [{ unit "u1" 0 5 ["P1"] with force := .suppose }, unit "u2" 5 9 ["P2"],
              unit "u3" 0 6 ["P3"] 2 (.within "u1")]
    forms :=
      { sig := { preds := [pred "Event"] }
        props := [formOf "P1" "all e. Event(e)" [entry "Event" 1 2],
                  formOf "P2" "ex e. Event(e)" [entry "Event" 6 7],
                  formOf "P3" "all e. Event(e)" [entry "Event" 2 3 2],
                  formOf "P4" "true" [{ sym := "Event", place := none }]] } }

/-- The ids of the propositions whose forms stay without some paragraphs. -/
def kept (stale : List Nat) (from? : Reading := reading) : List String :=
  ((from?.without (stale.map (⟨·⟩))).forms.props.map (·.prop))

-- A reading names the paragraphs of the words of its lexical maps.
#guard reading.namedParas = [⟨1⟩, ⟨2⟩]
#guard ({ reading with units := [] } : Reading).namedParas = [⟨1⟩, ⟨2⟩]
-- With no stale paragraph, each form stays, and the signature stays in each case.
#guard kept [] = ["P1", "P2", "P3", "P4"]
#guard (reading.without [⟨1⟩, ⟨2⟩]).forms.sig = reading.forms.sig
-- A form goes if a word of its lexical map is in a stale paragraph. A form with implicit
-- symbols only stays.
#guard kept [2] = ["P1", "P2", "P4"]
-- A form goes too if its words were in a unit that expresses its proposition and no such
-- unit stays: the unit of the second paragraph goes with the supposition of the first one.
#guard kept [1] = ["P4"]
-- Words that are in no unit of the proposition do not go with a unit: the form has a fault
-- of its own, which a check of the forms finds.
#guard kept [] { reading with units := [unit "u9" 0 9 ["P9"]] } = ["P1", "P2", "P3", "P4"]

end BarocoTest.Read.Forms
