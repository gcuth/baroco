import Baroco.Cert.Gen

/-!
# Tests for the literals of a certificate file

A test of the MCP server runs Lean on a whole file
(`mcp/tests/test_acceptance_certificate.py`). These tests look at the text of
single literals.
-/

namespace BarocoTest.Cert.Gen

open Baroco
open Baroco.Cert
open Baroco.Source

/-- The source of the tests: one paragraph with two sentences. -/
def source : List Char := "It works. So it \"is\" good.".toList

/-- A reading of the source with one unit. `id` is the id of the unit. -/
def reading (id : String) : Read.Reading :=
  { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text] }
    units := [{ id, place := ⟨⟨1⟩, ⟨0, 2⟩⟩, force := .assert, holder := .author, ctx := .root }] }

/-- The subject of the tests: the source with its layout, a lexicon with one trigger and no
annotation. -/
def subject : Subject :=
  { source
    parts := layout source
    lexicon := { classes := [("hedge", [.form "perhaps"])]
                 triggers := [{ kind := .conn, forms := ["so"] }] }
    annotations := []
    reading := reading "u1" }

/-- The text of the literal with the name `name`. -/
def textOf (name : String) (subject : Subject := subject) : Option String :=
  ((literals subject).find? (·.name == name)).map (·.text)

-- The literals are in a fixed order, and the reading is the last one.
#guard (literals subject).map (·.name) ==
  ["source", "parts", "words", "lexicon", "annotations", "parses", "obligations", "reading"]

-- A literal is a documentation comment and a definition with its type.
#guard textOf "source" { subject with source := "A b.".toList } == some
  "/-- The characters of the source. -/\ndef source : List Char :=\n  ['A', ' ', 'b', '.']\n"

-- The value of a literal is on one line, for a long value too.
#guard (literals subject).all fun literal => (literal.text.splitOn "\n").length == 4
#guard (textOf "obligations").any (300 < ·.length)

-- A text of the source is in the file as character literals: a quotation mark of the source
-- does not end a string of the file.
#guard (textOf "source").any (·.contains "'\\\"'")
#guard (textOf "words").any fun text => (text.splitOn "form := \"\\\"\",").length == 3

-- A text of a client is a string literal: the end of a comment in it is no Lean text.
#guard (textOf "reading" { subject with reading := reading "-/ \"x" }).any fun text =>
  (text.splitOn "id := \"-/ \\\"x\"").length == 2

-- The obligations of the document are a literal: each sentence raises one, and the
-- connective raises one.
#guard (Oblig.asked subject.doc).obligations.length == 3
#guard (textOf "obligations").any fun text => (text.splitOn "Baroco.Oblig.Kind.conn").length == 2

-- The file starts with the import of the library, and has each literal in its namespace.
#guard (file subject).startsWith "import Baroco\n"
#guard (file subject).endsWith "\nend Certificate\n"
#guard (literals subject).all fun literal =>
  ((file subject).splitOn s!"\ndef {literal.name} : ").length == 2

-- An annotation that is no correct annotation of the words of its block has no typed rows.
#guard (parsesOf subject.blocks [(⟨1⟩, "p1", [])]).isEmpty
#guard (parsesOf subject.blocks [(⟨9⟩, "p1", [])]).isEmpty

end BarocoTest.Cert.Gen
