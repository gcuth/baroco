import Baroco.Style.Lexical

/-!
# The pack `format`

The rules of the pack `format` of the specification, appendix A.
-/

namespace Baroco.Style.Pack

/-- `STY-F01`: em dashes, more than 2 in a document. -/
def styF01 : Rule :=
  { id := "STY-F01"
    title := "Em dashes"
    needs := [.words]
    severity := .ban
    repairs := ["Use a comma, a colon or two sentences."]
    budget := some (.count 2)
    detect := lexical "em-dash" }

/-- The rules of the pack `format`. -/
def format : List Rule := [styF01]

end Baroco.Style.Pack
