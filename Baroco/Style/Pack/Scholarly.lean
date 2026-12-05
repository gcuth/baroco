import Baroco.Style.Citation
import Baroco.Style.Reading

/-!
# The pack `scholarly`

The rules of the pack `scholarly` of the specification, appendix A, that need
no source text.
-/

namespace Baroco.Style.Pack

/-- `STY-Q01`: a quotation with no source. The rule needs a reading: the answer of a reader
to an obligation of the kind `QUOTE` names the source of the quoted words, or it says that
the text names no source. Its hit is quoted words, so it reads quotations. -/
def styQ01 : Rule :=
  { id := "STY-Q01"
    title := "Quotation with no source"
    needs := [.markdown, .reading]
    severity := .ban
    repairs := ["Name the source of the quoted words, with a citation."]
    inQuotations := true
    detect := sourcelessQuotations }

/-- `STY-Q03`: a citation for a direct quotation with no page and no section. The rule reads
the sentences, so the syntax layer refines it. Its hit is quoted words, so it reads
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
def scholarly : Pack := { name := "scholarly", rules := [styQ01, styQ03] }

end Baroco.Style.Pack
