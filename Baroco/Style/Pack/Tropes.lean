import Baroco.Style.Lexical

/-!
# The pack `tropes`

The rules of the pack `tropes` of the specification, appendix A.
-/

namespace Baroco.Style.Pack

/-- A rule that bans what a detector finds. -/
private def banned (id title repair : String) (detect : Doc → List Hit) : Rule :=
  { id, title, detect
    needs := [.words]
    severity := .ban
    repairs := [repair] }

/-- `STY-W01`: emphasis adverbs. -/
def styW01 : Rule :=
  banned "STY-W01" "Emphasis adverb" "Remove the adverb, or state what the emphasis stands for."
    (lexical "emphasis-adverb")

/-- `STY-W02`: stock vocabulary. -/
def styW02 : Rule :=
  banned "STY-W02" "Stock vocabulary" "Use a plain word, or remove the word." (lexical "stock")

/-- `STY-W03`: grand nouns. A word that the lexicon registers as `technical` is exempt. -/
def styW03 : Rule :=
  banned "STY-W03" "Grand noun"
    "Name the thing itself. If the word is a term of the field, register it as technical."
    (lexicalNonTechnical "grand-noun")

/-- `STY-W05`: force words. A word that the lexicon registers as `technical` is exempt. -/
def styW05 : Rule :=
  banned "STY-W05" "Force word"
    ("Say what one claim does to the other. If the word is a term of the field, register it " ++
     "as technical.")
    (lexicalNonTechnical "force-word")

/-- `STY-W07`: sincerity markers. -/
def styW07 : Rule :=
  banned "STY-W07" "Sincerity marker" "Remove the marker." (lexical "sincerity")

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
def tropes : List Rule := [styW01, styW02, styW03, styW05, styW07, styW08]

end Baroco.Style.Pack
