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
    units := [{ id, place := ⟨⟨1⟩, ⟨0, 2⟩⟩, force := .assert, holder := .author
                ctx := .root }] }

/-- The subject of the tests: the source with its layout, a lexicon with one trigger and no
annotation. -/
def subject : Subject :=
  { source
    parts := layout source
    lexicon := { classes := [("hedge", [.form "perhaps"])]
                 triggers := [{ kind := .conn, forms := ["so"] }] }
    documents := ["base", "local"]
    settings := []
    annotations := []
    reading := reading "u1" }

/-- The text of the literal with the name `name`. -/
def textOf (name : String) (subject : Subject := subject) : Option String :=
  ((literals subject).find? (·.name == name)).map (·.text)

-- The literals are in a fixed order, and the reading is the last one.
#guard (literals subject).map (·.name) ==
  ["source", "parts", "lexicon", "settings", "annotations", "parses", "paras", "obligations",
   "reading"]

-- A literal is a documentation comment and a definition with its type.
#guard textOf "source" { subject with source := "A b.".toList } == some
  "/-- The characters of the source. -/\ndef source : List Char :=\n  ['A', ' ', 'b', '.']\n"

-- The value of a literal is on one line, for a long value too.
#guard (literals subject).all fun literal => (literal.text.splitOn "\n").length == 4
#guard (textOf "obligations").any (300 < ·.length)

-- A text of the source is in the file as character literals: a quotation mark of the source
-- does not end a string of the file.
#guard (textOf "source").any (·.contains "'\\\"'")
#guard (textOf "paras").any fun text => (text.splitOn "chars := ['\\\"'],").length == 3

-- A text of a client is a string literal: the end of a comment in it is no Lean text.
#guard (textOf "reading" { subject with reading := reading "-/ \"x" }).any fun text =>
  (text.splitOn "id := \"-/ \\\"x\"").length == 2

-- The obligations of the document are a literal: each sentence raises one, the connective
-- raises one, and the quotation raises one.
#guard (Oblig.asked subject.doc).obligations.length == 4
#guard (textOf "obligations").any fun text => (text.splitOn "Baroco.Oblig.Kind.conn").length == 2

-- The file starts with the import of the library, and has each literal in its namespace.
#guard (file subject).startsWith "import Baroco\nimport Baroco.Logic.Tactic\n\n"
#guard (file subject).endsWith "\nend Certificate\n"
#guard (literals subject).all fun literal =>
  ((file subject).splitOn s!"\ndef {literal.name} : ").length == 2

-- The `#guard` lines follow the literals: one for each literal that restates a file. The
-- file of the words of each block and each document of the lexicon are in a list.
#guard guards subject ==
  ["#guard Baroco.Cert.isSource (include_str \"../source.md\") source",
   "#guard Baroco.Cert.areBlocks (include_str \"../blocks.json\") source parts",
   "#guard Baroco.Cert.areWords [include_str \"../p01.words.json\"] parts",
   "#guard Baroco.Cert.isLexicon [include_str \"lexicon/base.json\", " ++
     "include_str \"lexicon/local.json\"] lexicon",
   "#guard Baroco.Cert.areSettings [include_str \"lexicon/base.json\", " ++
     "include_str \"lexicon/local.json\"] settings",
   "#guard Baroco.Cert.areAnnotations [] annotations",
   "#guard Baroco.Cert.isReading (include_str \"../readings/b1/reading.json\") parts reading"]
#guard (guards subject).all fun line => ((file subject).splitOn s!"\n{line}\n").length == 2

-- The path of an annotation has the reader and the paragraph.
#guard (guards { subject with annotations := [(⟨2⟩, "s1", [])] }).contains
  "#guard Baroco.Cert.areAnnotations [include_str \"../syntax/s1/p02.conllu\"] annotations"

-- An annotation that is no correct annotation of the words of its block has no typed rows:
-- the annotations have typed rows only if each one is correct.
#guard typed subject.blocks [] == some []
#guard typed subject.blocks [(⟨1⟩, "p1", [])] == none
#guard typed subject.blocks [(⟨9⟩, "p1", [])] == none

/-- The theorem with the name `name`. -/
def theoremOf (name : String) (subject : Subject := subject) : Option Theorem :=
  (theorems subject).find? (·.name == name)

-- The theorems are in a fixed order, after the definition of the document.
#guard (theorems subject).map (·.name) ==
  ["cover_ok", "syntax_wf", "doc_is", "obligations_are", "reading_wf", "reading_scope",
   "open_obligations", "style_idle", "audit_clarity", "style_tropes", "style_format",
   "style_estimative", "style_scholarly", "labels", "labels_questions"]
#guard (definitions ++ provedText subject :: (theorems subject).map (·.text)).all fun text =>
  ((file subject).splitOn s!"\n{text}").length == 2
#guard ((file subject).splitOn
  "\ndef doc : Baroco.Doc :=\n  { paras := paras, lexicon := lexicon }\n").length == 2

-- The paragraphs of the document are a literal, and one theorem says that they are those of
-- the blocks: the kernel cuts the text into words one time.
#guard (theoremOf "doc_is").map (·.statement) ==
  some "Baroco.Doc.of (Baroco.Source.textBlocks parts) lexicon parses = doc"
#guard (theoremOf "doc_is").map (·.states) ==
  some "The document has 1 block of text with 6 words."
#guard ((file subject).splitOn "\ndef styled : Baroco.Doc :=\n").length == 2

-- A theorem is a documentation comment, a statement and the proof by the kernel.
#guard (theoremOf "cover_ok").map (·.text) == some (
  "/-- The blocks fit the source: each byte of the source is in one block or is whitespace, " ++
  "and each token and each word of a block is the text at its bytes. -/\n" ++
  "theorem cover_ok :\n    Baroco.Source.Cover.check source parts = [] :=\n" ++
  "  by decide +kernel\n")

-- The statement has the exact result of the check: the reading reads the paragraph, and it
-- leaves open the sentence that has no unit, the connective and the quotation.
#guard (theoremOf "reading_scope").map (·.statement) == some (
  "Baroco.Oblig.readParas (Baroco.Source.textBlocks parts) reading = [{ number := 1 }]")
#guard (theoremOf "reading_scope").map (·.states) == some "The reading reads 1 paragraph: p01."
#guard (theoremOf "open_obligations").map (·.statement) == some (
  "Baroco.Oblig.openIds reading obligations.obligations = " ++
  "[\"O:p01:UNIT:3\", \"O:p01:CONN:3\", \"O:p01:QUOTE:6\"]")
#guard (theoremOf "open_obligations").map (·.states) ==
  some "The reading leaves 3 obligations open: O:p01:UNIT:3, O:p01:CONN:3, O:p01:QUOTE:6."
#guard (theoremOf "obligations_are").map (·.states) == some "The document raises 4 obligations."
#guard (theoremOf "syntax_wf").map (·.states) ==
  some "No paragraph has a syntax annotation in force."

-- A reading with no unit and no answer reads no paragraph, and leaves nothing open.
#guard (theoremOf "reading_scope" { subject with reading := { (reading "u1") with units := [] } }
  ).map (·.states) == some "The reading reads no paragraph."
#guard (theoremOf "open_obligations"
  { subject with reading := { (reading "u1") with units := [] } }).map (·.states) ==
  some "The reading leaves no obligation open."

-- The theorem of a pack states the rules that fail, for the document as the reader of the
-- reading reads it. The source is one short paragraph: one rule of the pack `tropes` has a
-- finding, and a setting of the owner can turn the rule off.
#guard (theoremOf "style_tropes").map (·.statement) == some (
  "Baroco.Style.failing settings styled [reading] \"tropes\" = [\"STY-P01\"]")
#guard (theoremOf "style_tropes").map (·.states) ==
  some "1 rule of the pack tropes has a finding: STY-P01."
#guard (theoremOf "style_tropes"
  { subject with settings := [("STY-P01", { off := some true })] }).map (·.states) ==
  some "No rule of the pack tropes has a finding."
#guard (theoremOf "style_format").map (·.statement) == some (
  "Baroco.Style.failing settings styled [reading] \"format\" = []")

-- A setting of the owner is in the literal `settings`, and the rule that it turns off is
-- idle.
#guard (textOf "settings" { subject with settings := [("STY-P01", { off := some true })] }).any
  fun text => (text.splitOn "(\"STY-P01\", { severity := none, budget := none, off := some true })"
    ).length == 2
#guard (theoremOf "style_idle"
  { subject with settings := [("STY-P01", { off := some true })] }).any fun item =>
    (item.statement.splitOn "\"STY-P01\"").length == 2 &&
    (item.states.splitOn " style rules do not run: ").length == 2

-- With no syntax annotation, the audit does not certify the pack `clarity`: the file has no
-- theorem for the pack, and the theorem of the audit says why.
#guard (theoremOf "style_clarity").isNone
#guard (theoremOf "audit_clarity").map (·.statement) == some (
  "Baroco.Style.clarityAudit styled = " ++
  "{ verbs := [], nouns := [], bare := [{ number := 1 }], parsed := false }")
#guard (theoremOf "audit_clarity").map (·.states) == some (
  "The audit does not certify the pack clarity, so the file has no theorem style_clarity: " ++
  "no paragraph has a syntax annotation in force.")

-- A reading with no map has no step: the theorems of the labels say so, and the definition
-- `proved` has no verdict.
#guard (theoremOf "labels").map (·.statement) ==
  some "Baroco.Arg.ArgMap.labels reading.map proved.verdicts = []"
#guard (theoremOf "labels").map (·.states) == some "The map has no step."
#guard ((file subject).splitOn ("\ndef proved : Baroco.State.Proved :=\n  " ++
  "{ verdicts := { valid := [], invalid := [] }, clash := none }\n")).length == 2

/-- A profile with the name `name` that accepts the ground `defined`. -/
def profile (name : String) : State.Profile := { name, grounds := ["defined"] }

/-- The subject with two profiles. The name of the second one has a hyphen. -/
def profiled : Subject := { subject with profiles := [profile "sceptic", profile "my-reader"] }

-- A profile is a literal after the reading, with its tie to its file, and it has a theorem
-- with the findings of tier T3 for its reader. A name with a hyphen is in quotation marks.
#guard ((literals profiled).map (·.name)).drop 9 == ["profile_sceptic", "profile_my-reader"]
#guard (textOf "profile_my-reader" profiled).any fun text =>
  (text.splitOn "\ndef «profile_my-reader» : Baroco.State.Profile :=\n").length == 2
#guard (guards profiled).drop 7 ==
  ["#guard Baroco.Cert.isProfile (include_str \"profiles/sceptic.json\") profile_sceptic",
   "#guard Baroco.Cert.isProfile (include_str \"profiles/my-reader.json\") «profile_my-reader»"]
#guard ((theorems profiled).map (·.name)).drop 15 == ["trace_sceptic", "trace_my-reader"]
-- The reading leaves an obligation of its paragraph open, so the tier does not read the
-- paragraph: the list of the findings is empty.
#guard (theoremOf "trace_my-reader" profiled).map (·.statement) == some
  "Baroco.State.findings doc obligations «profile_my-reader» reading proved = []"
#guard (theoremOf "trace_my-reader" profiled).map (·.states) ==
  some "For the profile my-reader, the checks of the coherence of the text have no finding."

-- The file ends with a line for the axioms of each theorem, in the order of the theorems.
#guard axiomLines subject == (theorems subject).map fun item => s!"#print axioms {item.name}"
#guard (axiomLines profiled).getLast? == some "#print axioms «trace_my-reader»"
#guard (file subject).endsWith "\n#print axioms labels_questions\n\nend Certificate\n"

-- A documentation comment of a theorem is a fixed text: it has no data of the subject.
#guard (theorems subject).map (·.says) ==
  (theorems { subject with reading := reading "x9", source := [] }).map (·.says)

end BarocoTest.Cert.Gen
