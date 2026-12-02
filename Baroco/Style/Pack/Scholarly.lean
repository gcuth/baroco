import Baroco.Style.Citation

/-!
# The pack `scholarly`

The rules of the pack `scholarly` of the specification, appendix A, that need
no reading and no source text.
-/

namespace Baroco.Style.Pack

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
def scholarly : Pack := { name := "scholarly", rules := [styQ03] }

end Baroco.Style.Pack
