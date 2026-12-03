import Baroco.Doc

/-!
# Tests for `Baroco.Doc`
-/

namespace BarocoTest.Doc

open Baroco
open Baroco.Source
open Baroco.Syntax

/-- The blocks of the tests: a paragraph of two sentences, a block quotation, and a
paragraph with quoted words. -/
def blocks : List Block :=
  segment "It follows. So what?\n\n> A quoted line.\n\nHe said \"go now\" here.".toList

/-- The rows of the first paragraph as one sentence. The verb is the root, the word `So` has
a live alternative, and the word `what` has a remote one. -/
def rows : List Row :=
  [("It", Upos.pron, some 1, Relation.nsubj, []), ("follows", .verb, none, .root, []),
   (".", .punct, some 1, .punct, []),
   ("So", .adv, some 4, .advmod, [{ head := some 1, relation := .advmod, live := true }]),
   ("what", .pron, some 1, .parataxis, [{ head := some 3, relation := .dep, live := false }]),
   ("?", .punct, some 1, .punct, [])].zipIdx.map fun ((form, upos, head, relation, alts), word) =>
    { word, sentence := 0, form, lemma := form, upos, features := [], head, relation, alts }

/-- The document with no parse. -/
def plain : Doc := Doc.of blocks { classes := [] }

/-- The document where the reader `s1` gave the first paragraph. -/
def parsed : Doc := Doc.of blocks { classes := [] } [(⟨1⟩, { reader := "s1", rows })]

/-- The sentences of each paragraph of a document. -/
def sentences (doc : Doc) : List (List (Nat × Nat)) :=
  doc.paras.map fun para => para.sentences.map fun span => (span.start, span.stop)

/-! ## Paragraphs and sentences -/

-- Without a parse, a paragraph has its provisional sentences. With a parse, it has the
-- sentences of the annotation.
#guard sentences plain = [[(0, 3), (3, 6)], [(0, 4)], [(0, 8)]]
#guard sentences parsed = [[(0, 6)], [(0, 4)], [(0, 8)]]
-- The document without its annotations has the provisional sentences again.
#guard sentences parsed.plain = sentences plain && parsed.plain.readers = []
#guard parsed.blocks.map (·.id.toString) = ["p01", "p02", "p03"]

-- The sentences of a paragraph with their words: the number of words has no punctuation
-- mark, and a sentence can end in a question mark or in another end mark.
#guard (plain.paras.head?.map fun para => para.sentenceWords.map fun sentence =>
    (sentence.length, sentence.isQuestion, sentence.hasEnd)) =
  some [(2, false, true), (2, true, true)]
#guard ((Doc.of (segment "A title".toList) { classes := [] }).paras.flatMap fun para =>
    para.sentenceWords.map (·.hasEnd)) = [false]

/-! ## The parse of a paragraph -/

#guard parsed.readers = ["s1"] && plain.readers = []
#guard [1, 2, 3].map (fun number => parsed.readerOf ⟨number⟩) = [some "s1", none, none]
#guard ((parsed.parseOf ⟨1⟩).map (·.rows.length), (parsed.parseOf ⟨2⟩).map (·.rows.length)) =
  (some 6, none)
-- The row of a word of a paragraph with a parse.
#guard (parsed.paras.head?.bind fun para => (para.rowOf 1).map (·.form)) = some "follows"
#guard (plain.paras.head?.bind fun para => (para.rowOf 1).map (·.form)) = none

-- A live alternative gives one more analysis of the paragraph: the rows with the alternative
-- in the place of the head and the relation of its word. A remote alternative gives none.
#guard ((parsed.parseOf ⟨1⟩).map fun parse => parse.alternatives.map fun (word, changed) =>
    (word.form, changed.map (·.head))) =
  some [("So", [some 1, none, some 1, some 1, some 1, some 1])]

/-! ## Counts -/

-- A punctuation mark is no word. The counts of a parse read the paragraphs with a parse.
#guard (plain.wordCount, parsed.wordCount, plain.parsedWordCount, parsed.parsedWordCount) =
  (12, 12, 0, 4)
-- The pronoun `what` has no copula, so it is no head of a clause.
#guard (plain.clauseCount, parsed.clauseCount) = (0, 1)

/-! ## Quoted words and waivers -/

-- The text of some words of a paragraph is the text that the block gives for them. An empty
-- span and a span that is not inside the paragraph have no text.
#guard plain.paras.map (·.quote ⟨0, 2⟩) = ["It follows", "A quoted", "He said"]
#guard plain.paras.map (·.quote ⟨3, 5⟩) = ["So what", "", "go now"]
#guard plain.paras.all fun para =>
  [(0, 1), (1, 4), (2, 2), (3, 2), (4, 9)].all fun (start, stop) =>
    para.quote ⟨start, stop⟩ = ((para.block.quote ⟨start, stop⟩).map String.ofList).getD ""
#guard plain.paras.all fun para =>
  para.block.quoteIn para.block.words ⟨0, 3⟩ = para.block.quote ⟨0, 3⟩

-- Each word of a block quotation is quoted, and so are the words between two quotation
-- marks.
#guard plain.paras.map (·.quoted) = [[], [⟨0, 4⟩], [⟨3, 5⟩]]
#guard plain.isQuoted ⟨3⟩ ⟨3, 5⟩ && plain.isQuoted ⟨3⟩ ⟨4, 5⟩ && plain.isQuoted ⟨2⟩ ⟨1, 3⟩
#guard !plain.isQuoted ⟨3⟩ ⟨2, 5⟩ && !plain.isQuoted ⟨1⟩ ⟨0, 1⟩ && !plain.isQuoted ⟨9⟩ ⟨0, 1⟩
-- The source can waive a rule for a block.
#guard (plain.waiving [("STY-W02", ⟨2⟩)]).waives "STY-W02" ⟨2⟩
#guard !(plain.waiving [("STY-W02", ⟨2⟩)]).waives "STY-W02" ⟨1⟩ && !plain.waives "STY-W02" ⟨2⟩

/-! ## The kernel evaluates the view -/

example : (sentences (Doc.of (segment "It follows. So what?".toList) { classes := [] }),
    parsed.clauseCount) = ([[(0, 3), (3, 6)]], 1) := by
  decide +kernel

end BarocoTest.Doc
