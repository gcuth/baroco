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

/-- `STY-W08`: intensifiers, more than 1 for each 200 words. -/
def styW08 : Rule :=
  { id := "STY-W08"
    title := "Intensifiers"
    needs := [.words]
    severity := .warn
    repairs := ["Remove the intensifier, or state the degree with a fact."]
    budget := some (.rate 1 200)
    detect := lexical "intensifier" }

/-- The rules of the pack `tropes`. -/
def tropes : List Rule := [styW02, styW08]

end Baroco.Style.Pack
