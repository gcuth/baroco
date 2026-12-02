import Baroco.Style.Lexical

/-!
# The pack `format`

The rules of the pack `format` of the specification, appendix A. They are
about the characters and the layout of the document, so they also read the
inside of a quotation.
-/

namespace Baroco.Style.Pack

/-- `STY-F01`: em dashes, more than 2 in a document. The rule reads quotations. -/
def styF01 : Rule :=
  { id := "STY-F01"
    title := "Em dashes"
    needs := [.words]
    severity := .ban
    repairs := ["Use a comma, a colon or two sentences."]
    budget := some (.count 2)
    inQuotations := true
    detect := lexical "em-dash" }

/-- `STY-F03`: decorative characters, such as arrows, curly quotation marks and bullets. -/
def styF03 : Rule :=
  { id := "STY-F03"
    title := "Decorative character"
    needs := [.words]
    severity := .ban
    repairs := ["Use a plain character: a straight quotation mark, or a word for an arrow."]
    inQuotations := true
    detect := characters "decor" }

/-- The pack `format`. -/
def format : Pack := { name := "format", rules := [styF01, styF03] }

end Baroco.Style.Pack
