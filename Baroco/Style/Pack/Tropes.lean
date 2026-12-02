import Baroco.Style.Lexical

/-!
# The pack `tropes`

The rules of the pack `tropes` of the specification, appendix A.
-/

namespace Baroco.Style.Pack

/-- `STY-W02`: stock vocabulary. -/
def styW02 : Rule :=
  { id := "STY-W02"
    title := "Stock vocabulary"
    needs := [.words]
    severity := .ban
    repairs := ["Use a plain word, or remove the word."]
    detect := lexical "stock" }

/-- The rules of the pack `tropes`. -/
def tropes : List Rule := [styW02]

end Baroco.Style.Pack
