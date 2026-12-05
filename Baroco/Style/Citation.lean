import Baroco.Citation
import Baroco.Style.Rule

/-!
# Quotations and the locators of their citations

A citation for a direct quotation must have a locator: a page, a chapter or a
section, as in `[@smith2020, p. 12]` (`Baroco.Citation`).
-/

namespace Baroco.Style

open Baroco.Source

/-- The words that two spans share, if they share a word. -/
private def overlap (first second : Span) : Option Span :=
  let start := max first.start second.start
  let stop := min first.stop second.stop
  if start < stop then some ⟨start, stop⟩ else none

/--
The hits of the quotations whose citation has no locator.

A citation is for a quotation when the two are in one sentence. A sentence
with quoted words and with a citation is a hit if no citation of the sentence
has a locator. The hit is the quoted words of the sentence: those of its first
quotation.
-/
def unlocated (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    let placed := (citations para.block).filterMap fun cite =>
      (sentenceOf para cite).map fun index => (index, cite)
    para.sentences.zipIdx.filterMap fun (sentence, index) =>
      let here := (placed.filter (·.1 == index)).map (·.2)
      match here, para.quoted.filterMap (overlap sentence) with
      | first :: _, span :: _ =>
        if here.any (·.located) then none
        else some { para := para.block.id, span
                    why := s!"the citation @{first.key} has no page or section" }
      | _, _ => none

end Baroco.Style
