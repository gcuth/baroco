import Baroco.Style.Lexical
import Baroco.Style.Pattern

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

/-- `STY-W04`: "doing work". On words, the rule finds a form of `do`, at most three words
and `work`. A syntax annotation limits it to a subject that is not a person. -/
def styW04 : Rule :=
  { banned "STY-W04" "Doing work" "Say what the thing does." doingWork with refines := [.syntax] }

/-- `STY-W05`: force words. A word that the lexicon registers as `technical` is exempt. -/
def styW05 : Rule :=
  banned "STY-W05" "Force word"
    ("Say what one claim does to the other. If the word is a term of the field, register it " ++
     "as technical.")
    (lexicalNonTechnical "force-word")

/-- `STY-W06`: copula substitutes. On words, the rule finds the members of the class
`copula-substitute`, such as `serves as`. A syntax annotation adds `mark` and `represent`
with a predicate noun phrase. -/
def styW06 : Rule :=
  { banned "STY-W06" "Copula substitute" "Use a form of \"be\"." (lexical "copula-substitute")
    with refines := [.syntax] }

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

/-- A rule that gives a warning for what a detector finds. -/
private def warned (id title repair : String) (detect : Doc → List Hit) : Rule :=
  { banned id title repair detect with severity := .warn }

/-- `STY-S06`: filler transitions. -/
def styS06 : Rule :=
  banned "STY-S06" "Filler transition" "Start with the claim itself." (lexical "throat")

/-- `STY-T01`: false suspense. -/
def styT01 : Rule :=
  banned "STY-T01" "False suspense" "State the point." (lexical "suspense")

/-- `STY-T02`: classroom frame. -/
def styT02 : Rule :=
  banned "STY-T02" "Classroom frame" "Start the analysis; do not announce it." (lexical "classroom")

/-- `STY-T03`: analogy frame. -/
def styT03 : Rule :=
  warned "STY-T03" "Analogy frame" "State the claim; add the analogy only if it gives new information."
    (lexical "analogy")

/-- `STY-T04`: invitation to imagine. -/
def styT04 : Rule :=
  banned "STY-T04" "Invitation to imagine" "State the case as a supposition." (lexical "imagine")

/-- `STY-T05`: asserted obviousness. On words, each member of the class `obvious` gives a
warning. A reading makes the hit a ban when nobody holds the claim. -/
def styT05 : Rule :=
  { warned "STY-T05" "Asserted obviousness" "Remove the word, or give the reason."
      (lexical "obvious") with refines := [.reading] }

/-- `STY-T06`: inflated stakes. On words, the rule finds a word of the class `significance`
directly before a word of the class `vague`, and a word of the class `scope` directly before
a word of the class `trend`. A syntax annotation finds the modifier of the noun. -/
def styT06 : Rule :=
  { banned "STY-T06" "Inflated stakes" "State the fact that makes the thing important."
      (adjacent [("significance", "vague"), ("scope", "trend")]) with refines := [.syntax] }

/-- `STY-T09`: hype and filler. -/
def styT09 : Rule :=
  banned "STY-T09" "Hype or filler" "Remove the words, or give the fact that they stand for."
    fun doc => lexical "hype" doc ++ lexical "filler" doc

/-- `STY-T10`: staged candour. -/
def styT10 : Rule :=
  warned "STY-T10" "Staged candour" "Remove the frame and state the point." (lexical "candour")

/-- `STY-C01`: announced conclusion. -/
def styC01 : Rule :=
  banned "STY-C01" "Announced conclusion" "State the conclusion; do not announce it."
    (lexical "conclusion")

/-- The rules of the pack `tropes`, in the order of the specification, appendix A. -/
def tropes : List Rule :=
  [styW01, styW02, styW03, styW04, styW05, styW06, styW07, styW08, styS06, styT01, styT02,
   styT03, styT04, styT05, styT06, styT09, styT10, styC01]

end Baroco.Style.Pack
