import Baroco.Style.Pack

/-!
# Tests for the syntax annotation in force in a document (`Baroco.Style.Rule`)
-/

namespace BarocoTest.Style.Parse

open Baroco
open Baroco.Source
open Baroco.Style
open Baroco.Syntax

/-- The lexicon of the tests. -/
def lexicon : Lexicon := { classes := [("stock", ["robust"]), ("do", ["does"])] }

/-- A parse of a block by the reader `reader`: the words of the block in sentences with the
numbers of words `lengths`. The rows have no tree. -/
def parse (reader : String) (block : Block) (lengths : List Nat) : Parse :=
  let sentenceOf (word : Nat) : Nat :=
    ((lengths.zipIdx.foldl (fun (found, start) (count, sentence) =>
      (if start ≤ word && word < start + count then some sentence else found, start + count))
      (none, 0)).1).getD 0
  { reader
    rows := block.words.map fun word =>
      { word := word.index, sentence := sentenceOf word.index, form := word.form,
        lemma := word.form, upos := .x, features := [], head := none, relation := .root } }

/-- The text of the tests: a paragraph of three sentences, and a paragraph of one. -/
def text : String :=
  "It follows. So what? We ask this because the long answer needs more than eight words.\n\n" ++
  "The robust result does the work of a longer argument in this second paragraph here."

/-- The blocks of the text. -/
def blocks : List Block := segment text.toList

/-- The document of the text, where the reader `s1` gave the first paragraph as sentences
with the numbers of words `lengths`. With no lengths, the document has no parse. -/
def doc (lengths : List Nat := []) : Doc :=
  Doc.of blocks lexicon <|
    if lengths.isEmpty then []
    else (blocks.take 1).map fun block => (block.id, parse "s1" block lengths)

/-- The sentences of each paragraph of a document. -/
def sentences (document : Doc) : List (List (Nat × Nat)) :=
  document.paras.map fun para => para.sentences.map fun span => (span.start, span.stop)

/-! ## The sentences of a paragraph -/

-- With no parse, the sentences are the provisional sentences.
#guard sentences (doc) = [[(0, 3), (3, 6), (6, 19)], [(0, 16)]]
-- With a parse, the sentences are the sentences of the annotation.
#guard sentences (doc [19]) = [[(0, 19)], [(0, 16)]]
#guard sentences (doc [6, 13]) = [[(0, 6), (6, 19)], [(0, 16)]]

/-! ## The readers of a document -/

#guard (doc).readers = [] && (doc [19]).readers = ["s1"]
#guard (doc [19]).paras.map (fun para => (doc [19]).readerOf para.block.id) = [some "s1", none]

/-- The document where two readers gave a paragraph each. -/
def two : Doc :=
  Doc.of blocks lexicon ((blocks.zip ["s2", "parser"]).map fun (block, reader) =>
    (block.id, parse reader block [block.words.length]))

-- The readers are in the order of their names.
#guard two.readers = ["parser", "s2"]

/-! ## A rule that reads the sentences -/

/-- The first word and the word after the last word of each hit of a rule. -/
def hits (rule : Rule) (document : Doc) : List (Nat × Nat) :=
  (rule.hits document).map fun hit => (hit.span.start, hit.span.stop)

-- The provisional sentences give two short sentences. A parse can join them: a sentence of
-- four words is short, and a sentence of 17 words is not.
#guard hits Pack.styP01 (doc) = [(0, 3), (3, 6)]
#guard hits Pack.styP01 (doc [6, 13]) = [(0, 6)]
#guard hits Pack.styP01 (doc [19]) = []
#guard hits Pack.styP01 (doc [3, 16]) = [(0, 3)]

/-! ## The readers of a finding -/

/-- The check, the paragraph and the readers of each finding of some rules. -/
def resting (rules : List Rule) (document : Doc) : List (String × Option String × List String) :=
  (findings rules document).map fun finding =>
    (finding.check, finding.place.map (·.para.toString), finding.readers)

-- A finding of a rule that reads the sentences names the reader of the annotation in force.
#guard resting [{ Pack.styP01 with budget := none }] (doc [3, 16]) =
  [("STY-P01", some "p01", ["s1"])]
-- With no parse, a finding names no reader.
#guard resting [{ Pack.styP01 with budget := none }] (doc) =
  [("STY-P01", some "p01", []), ("STY-P01", some "p01", [])]
-- A rule that does not read the syntax layer names no reader: a lexical rule, and a rule
-- whose refinement by the layer is not in this build.
#guard resting [Pack.styW02, Pack.styW04] two =
  [("STY-W02", some "p02", []), ("STY-W04", some "p02", [])]
#guard Pack.styW04.refines = [.syntax] && Pack.styW04.built = [] && !Pack.styW04.readsSyntax
#guard Pack.styP01.built = [.syntax] && Pack.styP01.readsSyntax
#guard Pack.styE03.readsSyntax && Pack.styQ03.readsSyntax && !Pack.styW02.readsSyntax

/-- A rule for the tests that reads the syntax layer: it gives a hit at the first word of
each paragraph, and a finding about the document as a whole. -/
def probe : Rule :=
  { id := "STY-X01", title := "Probe", needs := [.words, .syntax], severity := .warn, repairs := []
    detect := fun document => document.paras.map fun para =>
      { para := para.block.id, span := ⟨0, 1⟩, why := "first word" }
    detectWhole := fun _ => ["whole"] }

-- A finding in a paragraph names the reader of that paragraph, or no reader. A finding about
-- the document as a whole names each reader with an annotation in force.
#guard resting [probe] (doc [19]) =
  [("STY-X01", some "p01", ["s1"]), ("STY-X01", some "p02", []), ("STY-X01", none, ["s1"])]
#guard resting [probe] two =
  [("STY-X01", some "p01", ["s2"]), ("STY-X01", some "p02", ["parser"]),
   ("STY-X01", none, ["parser", "s2"])]

/-! ## The kernel evaluates a document with a parse -/

example : ((Doc.of (segment "A b. C d.".toList) { classes := [] }
    ((segment "A b. C d.".toList).map fun block =>
      (block.id, parse "s1" block [6]))).paras.map fun para => para.sentences) = [[⟨0, 6⟩]] := by
  decide +kernel

end BarocoTest.Style.Parse
