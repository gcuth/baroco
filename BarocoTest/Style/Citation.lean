import Baroco.Style.Pack

/-!
# Tests for `Baroco.Citation`, and for the rule `STY-Q03` of `Baroco.Style.Citation`
-/

namespace BarocoTest.Style.Citation

open Baroco
open Baroco.Source
open Baroco.Style

/-- The document of a text. -/
def doc (text : String) : Doc := Doc.of (segment text.toList) { classes := [] }

/-- The citations of the first block of a text: the first key, and the answers to "is it in
brackets?" and "has it a locator?". -/
def cites (text : String) : List (String × Bool × Bool) :=
  (((segment text.toList).head?.map citations).getD []).map fun cite =>
    (cite.key, cite.bracketed, cite.located)

/-! ## The locator of a citation -/

#guard cites "As [@smith2020, p. 12] says." = [("smith2020", true, true)]
#guard cites "As [@smith2020, 12-14] says." = [("smith2020", true, true)]
-- The digits of a key are no locator.
#guard cites "As [@smith2020] says." = [("smith2020", true, false)]
#guard cites "As [@smith2020, in the preface] says." = [("smith2020", true, false)]
-- A section sign or a paragraph sign is a locator.
#guard cites "[@a, §four]" = [("a", true, true)] && cites "[@a, ¶ two]" = [("a", true, true)]
-- A citation of some items: a locator of one item is a locator of the citation.
#guard cites "[@a1; @b2, ch. 3]" = [("a1", true, true)] && cites "[see @a1; @b2]" = [("a1", true, false)]
#guard cites "[see chapter 3 of @a1]" = [("a1", true, true)]
-- A key with no brackets has its locator in brackets after it.
#guard cites "As @smith2020 says." = [("smith2020", false, false)]
#guard cites "As @smith2020 [p. 12] says." = [("smith2020", false, true)]
#guard cites "As @smith2020 [in the preface] says." = [("smith2020", false, false)]
#guard cites "As @smith2020 says [on p. 12]." = [("smith2020", false, false)]
#guard cites "See @smith2020." = [("smith2020", false, false)]
#guard cites "No citation here." = [] && cites "A [link](u) and `@code`." = []
#guard cites "[@a] and @b [p. 2]." = [("a", true, false), ("b", false, true)]

/-! ## STY-Q03: a citation for a direct quotation with no page or section -/

/-- The hits of the rule in a text: the paragraph and the span. -/
def hits (text : String) : List (String × Nat × Nat) :=
  (Pack.styQ03.hits (doc text)).map fun hit => (hit.para.toString, hit.span.start, hit.span.stop)

#guard hits "Smith says \"the result is robust\" [@smith2020]." = [("p01", 3, 7)]
#guard hits "@smith2020 says \"the result is robust\"." = [("p01", 2, 6)]
#guard (Pack.styQ03.hits (doc "Smith says \"the result is robust\" [@smith2020].")).map (·.why) =
  ["the citation @smith2020 has no page or section"]
-- With a locator, the citation is complete.
#guard hits "Smith says \"the result is robust\" [@smith2020, p. 12]." = []
#guard hits "@smith2020 [p. 4] says \"the result is robust\"." = []
-- Two citations in the sentence: one locator is enough.
#guard hits "Smith says \"the result is robust\" [@a] [@b, p. 2]." = []
-- A citation with no quotation in its sentence, and a quotation with no citation.
#guard hits "The result is robust [@smith2020]." = []
#guard hits "Smith says \"the result is robust\"." = []
-- A citation of another sentence is not for the quotation.
#guard hits "The view is old [@jones2021]. He said \"it is robust\" there." = []
-- Between two sentences, a citation in brackets is of the sentence before it, and a key with
-- no brackets is of the sentence after it.
#guard hits "He said \"it is robust.\" [@smith2020] Then he left." = [("p01", 3, 7)]
#guard hits "He said \"it is robust.\" @jones2021 has another view." = []
#guard hits "It is old. @smith2020 says \"it is robust\" there." = [("p01", 6, 9)]
-- A block quotation: the sentence with the citation is the hit.
#guard hits "> The result is robust. It is good. [@smith2020]" = [("p01", 5, 9)]
#guard hits "> The result is robust. [@smith2020, p. 3]" = []
-- The quotation of each sentence with such a citation is a hit.
#guard hits "He says \"a b\" [@x]. She says \"c d\" [@y].\n\nThey say \"e f\" [@z]." =
  [("p01", 3, 5), ("p01", 10, 12), ("p02", 3, 5)]

/-! ## The rule -/

#guard (Pack.styQ03.needs, Pack.styQ03.refines, Pack.styQ03.severity) =
  ([.markdown], [.syntax], .warn)
-- The hit is quoted words, so the rule reads quotations.
#guard Pack.styQ03.inQuotations && !Pack.styQ03.off
#guard Pack.scholarly.rules.map (·.id) = ["STY-Q01", "STY-Q02", "STY-Q03"]
#guard (Pack.styQ03.findings (doc "He says \"a b\" [@x].")).map (·.message) =
  ["Quotation with no locator (the citation @x has no page or section)."]

/-! ## The kernel evaluates the rule -/

example : (Pack.styQ03.hits (doc "He says \"a b\" [@x].")).map (·.span) = [⟨3, 5⟩] := by
  decide +kernel

/-! ## STY-Q02: a quotation that is not in its source -/

/-- The text of a source of the tests. -/
def smithText : String :=
  "We ran the test two times.\n\nThe result is robust, and the method is new. It is \"safe\"."

/-- The document of a text with the registered text of the source `smith2020`. -/
def sourced (text : String) : Doc :=
  { doc text with sources := [SourceText.of "smith2020" smithText.toList] }

/-- The numbers of the words of a text with a letter or a digit. -/
def codes (text : String) : List Nat :=
  ((doc text).paras.flatMap (·.words)).filter (·.isLexical) |>.map (·.code)

/-- The hits of the rule in a view: the paragraph, the span and the reason. -/
def misses (view : Doc) : List (String × Nat × Nat × String) :=
  (Pack.styQ02.hits view).map fun hit =>
    (hit.para.toString, hit.span.start, hit.span.stop, hit.why)

-- A registered source text is the words of the text with a letter or a digit, of each of
-- its paragraphs, as the numbers of their keys.
#guard (SourceText.of "smith2020" smithText.toList).words = codes smithText
#guard (SourceText.of "a1" "The Result: robust!".toList).words = codes "the result robust"

-- The runs of a quotation: an ellipsis ends a run, words in square brackets are in no run,
-- and a punctuation mark is in no run.
#guard quotedRuns ((doc "the result, it is robust").paras.flatMap (·.words)) =
  [codes "the result it is robust"]
#guard quotedRuns ((doc "the result ... is robust… and new").paras.flatMap (·.words)) =
  [codes "the result", codes "is robust", codes "and new"]
#guard quotedRuns ((doc "the [first] result [...] is [sic] robust").paras.flatMap (·.words)) =
  [codes "the", codes "result", codes "is", codes "robust"]
#guard quotedRuns ((doc "... [sic] .").paras.flatMap (·.words)) = []

-- The runs are in a text if each of them is in it, in their order.
#guard hasRuns [[1, 2], [4]] [0, 1, 2, 3, 4] && hasRuns [] [1] && hasRuns [[1]] [1]
#guard !hasRuns [[2, 1]] [0, 1, 2] && !hasRuns [[4], [1, 2]] [0, 1, 2, 3, 4]
#guard !hasRuns [[1, 2], [2, 3]] [1, 2, 3] && !hasRuns [[1]] []
#guard afterRun [1, 2] [0, 1, 2, 3] = some [3] && afterRun [] [] = some [] &&
  afterRun [1] [] = none

-- Quoted words that are in the text of the cited source are no hit. The case of a letter
-- and the punctuation make no difference.
#guard misses (sourced "Smith says \"the result is robust\" [@smith2020].") = []
#guard misses (sourced "Smith says \"The result is robust and the method is new\" [@smith2020].") = []
-- Quoted words that are not in the text are a hit at the quoted words.
#guard misses (sourced "Smith says \"the result is not robust\" [@smith2020].") =
  [("p01", 3, 8, "the words are not in the registered text of the source @smith2020")]
-- An ellipsis leaves words out, and square brackets add words: the other words are in the
-- text, in their order.
#guard misses (sourced "Smith says \"the result ... is new\" [@smith2020].") = []
#guard misses (sourced "Smith says \"the [first] result is robust\" [@smith2020].") = []
#guard (misses (sourced "Smith says \"the method ... the result\" [@smith2020].")).length = 1
-- The words of a quotation can go from one paragraph of the source to the next.
#guard misses (sourced "Smith says \"two times the result\" [@smith2020].") = []
-- A quotation with no citation in its sentences, and a citation of a source with no
-- registered text, are not read.
#guard misses (sourced "Smith says \"the result is weak\".") = []
#guard misses (sourced "Smith says \"the result is weak\" [@jones2021].") = []
#guard misses (sourced "It is old [@smith2020]. Smith says \"the result is weak\".") = []
-- A quotation with a cited source that has no registered text is not read: the words can
-- be the words of that source.
#guard misses (sourced "They say \"the result is weak\" [@jones2021] [@smith2020].") = []
-- Of two cited sources with a registered text, one that has the words is sufficient.
#guard misses { sourced "They say \"the result is robust\" [@jones2021; @smith2020] [@smith2020]."
    with sources := [SourceText.of "jones2021" "No word of it.".toList,
                     SourceText.of "smith2020" smithText.toList] } = []
-- Each citation of a block quotation is for it.
#guard misses (sourced "> The result is robust, and the method is new. It is safe. [@smith2020]") =
  []
#guard misses (sourced "> The result is robust. The method is old. [@smith2020]") =
  [("p01", 0, 10, "the words are not in the registered text of the source @smith2020")]
-- A document with no registered source text does not have the layer of the rule.
#guard Style.present (doc "One.") [] = [.words, .markdown] &&
  Style.present (sourced "One.") [] = [.words, .markdown, .sources]
#guard (Style.missingLayer (doc "One.") [] Pack.styQ02) = some .sources &&
  (Style.missingLayer (sourced "One.") [] Pack.styQ02) = none
#guard (Pack.styQ02.needs, Pack.styQ02.refines, Pack.styQ02.severity, Pack.styQ02.inQuotations) =
  ([.markdown, .sources], [.syntax], .ban, true)

end BarocoTest.Style.Citation
