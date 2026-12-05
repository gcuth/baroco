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
#guard Pack.scholarly.rules.map (·.id) = ["STY-Q01", "STY-Q03"]
#guard (Pack.styQ03.findings (doc "He says \"a b\" [@x].")).map (·.message) =
  ["Quotation with no locator (the citation @x has no page or section)."]

/-! ## The kernel evaluates the rule -/

example : (Pack.styQ03.hits (doc "He says \"a b\" [@x].")).map (·.span) = [⟨3, 5⟩] := by
  decide +kernel

end BarocoTest.Style.Citation
