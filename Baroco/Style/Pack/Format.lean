import Baroco.Style.Lexical
import Baroco.Style.Markup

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

/-- `STY-F02`: a list item that starts with strong emphasis. -/
def styF02 : Rule :=
  { id := "STY-F02"
    title := "Bold opening of a list item"
    needs := [.markdown]
    severity := .ban
    repairs := ["Remove the strong emphasis, and write the item as a sentence."]
    inQuotations := true
    detect := emphasisAtStart fun kind strong =>
      if kind == .item && strong then some "strong emphasis at the start of a list item"
      else none }

/-- `STY-F03`: decorative characters, such as arrows, curly quotation marks and bullets. -/
def styF03 : Rule :=
  { id := "STY-F03"
    title := "Decorative character"
    needs := [.words]
    severity := .ban
    repairs := ["Use a plain character: a straight quotation mark, or a word for an arrow."]
    inQuotations := true
    detect := characters "decor" }

/-- `STY-F04`: a paragraph that starts with emphasis or with strong emphasis. Such words
are a heading in the form of a paragraph. -/
def styF04 : Rule :=
  { id := "STY-F04"
    title := "Emphasis as structure"
    needs := [.markdown]
    severity := .ban
    repairs := ["Remove the emphasis at the start of the paragraph."]
    inQuotations := true
    detect := emphasisAtStart fun kind strong =>
      if kind == .para then
        some s!"{if strong then "strong emphasis" else "emphasis"} at the start of a paragraph"
      else none }

/-- `STY-F05`: a heading. The rule is off by default: a setting of the owner turns it on,
for a text that must have no heading. -/
def styF05 : Rule :=
  { id := "STY-F05"
    title := "Heading"
    needs := [.markdown]
    severity := .warn
    repairs := ["Remove the heading, and let the first sentence of the part state its subject."]
    inQuotations := true
    off := true
    detect := headings }

/-- The pack `format`. -/
def format : Pack :=
  { name := "format", rules := [styF01, styF02, styF03, styF04, styF05] }

end Baroco.Style.Pack
