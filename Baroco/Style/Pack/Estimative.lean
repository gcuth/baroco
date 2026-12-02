import Baroco.Style.Estimative

/-!
# The pack `estimative`

The rules of the pack `estimative` of the specification, appendix A. Each rule
gives a warning.
-/

namespace Baroco.Style.Pack

/-- A rule of the pack: a warning for what a detector finds on the words. -/
private def estimate (id title repair : String) (detect : Doc → List Hit) : Rule :=
  { id, title, detect
    needs := [.words]
    severity := .warn
    repairs := [repair] }

/-- `STY-E01`: vague likelihood words. On words, each member of the class `likelihood-vague`
is a hit. A reading limits the rule to an asserted unit. -/
def styE01 : Rule :=
  { estimate "STY-E01" "Vague likelihood word" "Use a term of the estimative scale."
      (lexical "likelihood-vague") with refines := [.reading] }

/-- `STY-E02`: terms of both columns of the estimative scale in one document. -/
def styE02 : Rule :=
  estimate "STY-E02" "Mixed scale terms" "Use the terms of one column of the scale." mixedScale

/-- `STY-E03`: a term of the scale and a level of confidence in one sentence. The rule reads
the sentences, so the syntax layer refines it. -/
def styE03 : Rule :=
  { estimate "STY-E03" "Likelihood and confidence together"
      "Give the likelihood and the confidence in two sentences." withConfidence
    with refines := [.syntax] }

/-- `STY-E04`: certainty words. On words, each member of the class `certainty` outside a
term of the scale is a hit. A reading limits the rule to an asserted unit. -/
def styE04 : Rule :=
  { estimate "STY-E04" "Certainty word" "Give the grounds, or use a term of the estimative scale."
      certaintyWords with refines := [.reading] }

/-- The rules of the pack `estimative`, in the order of the specification, appendix A. -/
def estimative : List Rule := [styE01, styE02, styE03, styE04]

end Baroco.Style.Pack
