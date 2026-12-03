import Baroco.Style.Estimative
import Baroco.Style.Units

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

/-- A rule of the pack about what the author asserts: a reading refines it, and this build
reads the reading. For a reader, a hit stays only in a unit that the author asserts. -/
private def ofAuthor (id title repair : String) (detect : Doc → List Hit) : Rule :=
  { estimate id title repair (asserted detect) with refines := [.reading], built := [.reading] }

/-- `STY-E01`: vague likelihood words. On words, each member of the class `likelihood-vague`
is a hit. A reading limits the rule to an asserted unit. -/
def styE01 : Rule :=
  ofAuthor "STY-E01" "Vague likelihood word" "Use a term of the estimative scale."
    (lexical "likelihood-vague")

/-- `STY-E02`: terms of both columns of the estimative scale in one document. -/
def styE02 : Rule :=
  estimate "STY-E02" "Mixed scale terms" "Use the terms of one column of the scale." mixedScale

/-- `STY-E03`: a term of the scale and a level of confidence in one sentence. The rule reads
the sentences, so the syntax layer refines it. -/
def styE03 : Rule :=
  onSentences <| estimate "STY-E03" "Likelihood and confidence together"
    "Give the likelihood and the confidence in two sentences." withConfidence

/-- `STY-E04`: certainty words. On words, each member of the class `certainty` outside a
term of the scale is a hit. A reading limits the rule to an asserted unit. -/
def styE04 : Rule :=
  ofAuthor "STY-E04" "Certainty word" "Give the grounds, or use a term of the estimative scale."
    certaintyWords

/-- The pack `estimative`. -/
def estimative : Pack := { name := "estimative", rules := [styE01, styE02, styE03, styE04] }

end Baroco.Style.Pack
