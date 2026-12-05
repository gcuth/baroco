import Baroco.Cert.Tie

/-!
# Tests for the ties of a certificate file to the workspace

Each test of a `#guard` line is true for the text of the file of a literal,
and false for another text, and for a text that the parser does not accept.
`mcp/tests/test_acceptance_certificate.py` runs the lines in Lean on the
files of a workspace.
-/

namespace BarocoTest.Cert.Tie

open Baroco
open Baroco.Cert
open Baroco.Source
open Baroco.Wire

/-- The source of the tests: two paragraphs. -/
def source : List Char := "It works.\n\nSo it is good.\n".toList

/-- The blocks of the source. -/
def parts : List Part := layout source

/-- The text of the record of the blocks. -/
def blocksText : String := (encodeBlocks source parts (lastId parts)).compress

/-- The text of the record of the words of each block. -/
def wordsTexts : List String := (textBlocks parts).map fun block => (encodeWords block).compress

-- The source file is the characters of the literal.
#guard isSource "It works.\n\nSo it is good.\n" source
#guard !isSource "It works.\n\nSo it is good." source

-- The record of the blocks gives the blocks of the literal, for this source.
#guard areBlocks blocksText source parts
#guard !areBlocks blocksText source (parts.take 1)
#guard !areBlocks "{}" source parts
#guard !areBlocks "no JSON" source parts

-- The records of the words are those of the blocks, in their order, and the literal has the
-- words of each block.
#guard areWords wordsTexts parts (wordsOf (textBlocks parts))
#guard !areWords wordsTexts.reverse parts (wordsOf (textBlocks parts))
#guard !areWords (wordsTexts.take 1) parts (wordsOf (textBlocks parts))
#guard !areWords wordsTexts parts ((wordsOf (textBlocks parts)).take 1)
#guard !areWords ["{}", "{}"] parts (wordsOf (textBlocks parts))

/-- A document of a lexicon with the class `name`, which has one word. -/
def document (name : String) : String :=
  "{\"schema\": \"baroco/0.1\", \"cls\": {\"" ++ name ++ "\": [\"perhaps\"]}}"

/-- The lexicon with the classes `names`, each with the same word. -/
def lexicon (names : List String) : Lexicon :=
  mergedLexicon (names.map fun name => { classes := [(name, [.form "perhaps"])] })

-- The documents of the lexicon merge in their order to the literal.
#guard isLexicon [document "hedge", document "boost"] (lexicon ["hedge", "boost"])
#guard !isLexicon [document "hedge"] (lexicon ["hedge", "boost"])
#guard !isLexicon [document "hedge", "{}"] (lexicon ["hedge"])
#guard isLexicon [] Lexicon.empty

/-- A document of a lexicon with a setting of the owner that turns the rule `rule` off. -/
def ruled (rule : String) : String :=
  "{\"schema\": \"baroco/0.1\", \"cls\": {}, \"rules\": {\"" ++ rule ++ "\": {\"off\": true}}}"

-- The settings of the documents merge in their order to the literal. A document with no
-- setting adds none, and a setting for a rule that the executable does not have is no
-- setting.
#guard areSettings [ruled "STY-P01", document "hedge"] [("STY-P01", { off := some true })]
#guard areSettings [document "hedge"] []
#guard !areSettings [ruled "STY-P01"] []
#guard !areSettings [ruled "STY-X99"] [("STY-X99", { off := some true })]
#guard !areSettings ["no JSON"] []

/-- The document of a profile with the name `name`. -/
def profileText (name : String) : String :=
  "{\"schema\": \"baroco/0.1\", \"name\": \"" ++ name ++ "\", \"background\": [\"proof\"], " ++
  "\"accepts\": [\"defined\"]}"

-- The document of a profile gives the literal.
#guard isProfile (profileText "sceptic")
  { name := "sceptic", background := ["proof"], grounds := ["defined"] }
#guard !isProfile (profileText "sceptic")
  { name := "sceptic", background := [], grounds := ["defined"] }
#guard !isProfile (profileText "layperson")
  { name := "sceptic", background := ["proof"], grounds := ["defined"] }
#guard !isProfile "{}" { name := "sceptic", grounds := [] }

/-- The CoNLL-U text of an annotation of the first paragraph. -/
def conllu : String :=
  "1\tIt\tit\tPRON\t_\t_\t2\tnsubj\t_\t_\n" ++
  "2\tworks\twork\tVERB\t_\t_\t0\troot\t_\t_\n" ++
  "3\t.\t.\tPUNCT\t_\t_\t2\tpunct\t_\t_\n"

/-- The sentences of the annotation. -/
def sentences : List Syntax.RawSentence := (readConllu conllu).toOption.getD []

-- The text of an annotation gives the sentences of the literal.
#guard sentences.length == 1
#guard areAnnotations [conllu] [(⟨1⟩, "s1", sentences)]
#guard !areAnnotations [conllu] [(⟨1⟩, "s1", [])]
#guard !areAnnotations [] [(⟨1⟩, "s1", sentences)]
#guard !areAnnotations ["1\tIt\n"] [(⟨1⟩, "s1", sentences)]
#guard areAnnotations [] []

/-- A reading with a unit in each paragraph. -/
def reading : Read.Reading :=
  { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text] }
    units := [{ id := "u1", place := ⟨⟨1⟩, ⟨0, 3⟩⟩, force := .assert, holder := .author,
                ctx := .root },
              { id := "u2", place := ⟨⟨2⟩, ⟨0, 5⟩⟩, force := .assert, holder := .author,
                ctx := .root }] }

/-- The text of the record of the reading, with the stamps of the blocks `blocks`. -/
def stored (blocks : List Part) : String :=
  (storedJson (Read.stamp (stampOf (textBlocks blocks)) reading)).compress

-- The record of a reading gives the literal: the current part of the reading.
#guard isReading (stored parts) parts reading
#guard !isReading (stored parts) parts { reading with units := reading.units.take 1 }
#guard !isReading "{}" parts reading

-- A paragraph with another text is stale: the literal is the reading without its items.
#guard isReading (stored parts) (layout "It works.\n\nSo it is bad.\n".toList)
  { reading with units := reading.units.take 1 }

end BarocoTest.Cert.Tie
