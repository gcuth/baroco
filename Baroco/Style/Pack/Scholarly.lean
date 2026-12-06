import Baroco.Style.Citation
import Baroco.Style.Reading

/-!
# Scholarly pack

Rules about quotations and their sources.
-/

namespace Baroco.Style.Pack

/-- `STY-Q01`: a quotation with no source. The rule needs a reading: a reader's answer to a
`QUOTE` obligation names the source of the quoted words, or says that the text names none.
Its hit is on quoted words, so it reads quotations. -/
def styQ01 : Rule :=
  { id := "STY-Q01"
    title := "Quotation with no source"
    needs := [.markdown, .reading]
    severity := .ban
    repairs := ["Name the source of the quoted words, with a citation."]
    inQuotations := true
    detect := sourcelessQuotations }

/-- `STY-Q02`: a quotation that is not in its source. The rule needs registered source texts:
it compares the quoted words with the text of every source that the citations of the
quotation name, provided all of them have a registered text. It reads sentences, so the
syntax layer refines it. Its hit is on quoted words, so it reads quotations. -/
def styQ02 : Rule :=
  onSentences
    { id := "STY-Q02"
      title := "Quotation not found in its source"
      needs := [.markdown, .sources]
      severity := .ban
      repairs := ["Quote the words of the source exactly. Mark words that you leave out " ++
                  "with an ellipsis, and words that you add with square brackets."]
      inQuotations := true
      detect := misquoted }

/-- `STY-Q03`: a citation for a direct quotation with neither a page nor a section. The rule
reads sentences, so the syntax layer refines it. Its hit is on quoted words, so it reads
quotations. -/
def styQ03 : Rule :=
  onSentences
    { id := "STY-Q03"
      title := "Quotation with no locator"
      needs := [.markdown]
      severity := .warn
      repairs := ["Give the page or the section of the quoted words, as in [@key, p. 12]."]
      inQuotations := true
      detect := unlocated }

/-- The pack `scholarly`. -/
def scholarly : Pack := { name := "scholarly", rules := [styQ01, styQ02, styQ03] }

end Baroco.Style.Pack
