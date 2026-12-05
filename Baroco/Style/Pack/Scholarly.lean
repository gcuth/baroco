import Baroco.Style.Citation
import Baroco.Style.Reading

/-!
# The pack `scholarly`

The rules of the pack `scholarly` of the specification, appendix A.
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

/-- `STY-Q02`: a quotation that is not in its source. The rule needs the registered text of
a source: it compares the quoted words with the text of each source that a citation of the
quotation names, if each of these sources has a registered text. It reads the sentences, so the syntax layer refines it. Its hit is quoted
words, so it reads quotations. -/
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
def scholarly : Pack := { name := "scholarly", rules := [styQ01, styQ02, styQ03] }

end Baroco.Style.Pack
