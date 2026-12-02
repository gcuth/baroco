import Baroco.Style.Pack

/-!
# Tests for the detectors of estimative language

Each detector has three cases or more where it gives a hit and three cases or
more where it does not.
-/

namespace BarocoTest.Style.Estimative

open Baroco
open Baroco.Source
open Baroco.Style

/-- The lexicon of the tests: some terms of the two columns of the estimative scale, levels
of confidence, and words of certainty. -/
def lexicon : Lexicon :=
  { classes := [
      ("estimative-first", [.form "likely", .phrase ["very", "likely"], .form "unlikely",
                            .phrase ["almost", "certain"]]),
      ("estimative-second", [.form "probable", .phrase ["highly", "probable"], .form "remote",
                             .phrase ["nearly", "certain"]]),
      ("confidence", [.phrase ["high", "confidence"], .phrase ["low", "confidence"]]),
      ("certainty", ["certain", "definitely"]),
      ("likelihood-vague", ["may", "might"])] }

/-- The document of a text, with the lexicon of the tests. -/
def doc (text : String) : Doc := Doc.of (segment text.toList) lexicon

/-- The hits of a detector in a text: the paragraph, the first word and the word after the
last. -/
def spans (detect : Doc → List Hit) (text : String) : List (String × Nat × Nat) :=
  (detect (doc text)).map fun hit => (hit.para.toString, hit.span.start, hit.span.stop)

/-! ## The terms of the scale -/

-- A term inside a longer term is not a term of its own.
#guard spans scaleTerms "Rain is very likely, and snow is highly probable or likely." =
  [("p01", 2, 4), ("p01", 11, 12), ("p01", 8, 10)]
#guard (scaleTerms (doc "It is almost certain and nearly certain.")).map (·.why) =
  ["class estimative-first", "class estimative-second"]

/-! ## STY-E02: terms of both columns of the scale in one document -/

-- Hits: the terms of the column that is not the column of the first term of the document.
#guard spans mixedScale "Rain is likely. Snow is probable." = [("p01", 6, 7)]
#guard spans mixedScale "Snow is probable in the north.\n\nRain is very likely, and hail is unlikely." =
  [("p02", 2, 4), ("p02", 8, 9)]
#guard spans mixedScale "A delay is remote, a strike is almost certain, and rain is probable." =
  [("p01", 8, 10)]
#guard (mixedScale (doc "Rain is likely. Snow is probable.")).map (·.why) =
  ["class estimative-second in a document that starts with class estimative-first"]

-- No hit: the terms of one column; no term.
#guard spans mixedScale "Rain is likely, and snow is very likely. Hail is unlikely." = []
#guard spans mixedScale "Rain is probable.\n\nSnow is highly probable, and hail is remote." = []
#guard spans mixedScale "It rained all day." = []
#guard spans mixedScale "" = []

/-! ## STY-E03: a term of the scale and a level of confidence in one sentence -/

-- Hits: the words from the first of the two to the last.
#guard spans withConfidence "We judge with high confidence that rain is likely." = [("p01", 3, 9)]
#guard spans withConfidence "Rain is probable, and we have low confidence in the data." =
  [("p01", 2, 9)]
#guard spans withConfidence "It is so. Rain is very likely, with high confidence, or unlikely." =
  [("p01", 6, 15)]
#guard (withConfidence (doc "Rain is likely, with low confidence.")).map (·.why) =
  ["a term of the estimative scale and a level of confidence in one sentence"]

-- No hit: the two are in two sentences or in two paragraphs; one of them is absent.
#guard spans withConfidence "Rain is likely. We have low confidence in the data." = []
#guard spans withConfidence "Rain is likely.\n\nWe have low confidence in the data." = []
#guard spans withConfidence "We have high confidence in the data." = []
#guard spans withConfidence "Rain is likely tomorrow." = []

/-! ## STY-E04: a word of certainty that is not a part of a term of the scale -/

-- Hits.
#guard spans certaintyWords "It is certain that the plan fails." = [("p01", 2, 3)]
#guard spans certaintyWords "This is DEFINITELY wrong." = [("p01", 2, 3)]
#guard spans certaintyWords "It is almost certain. It is certain." = [("p01", 7, 8)]

-- No hit: the word is a part of a term of the scale; other words.
#guard spans certaintyWords "It is almost certain that the plan fails." = []
#guard spans certaintyWords "It is nearly certain." = []
#guard spans certaintyWords "A certainty is rare, and the plan is likely to fail." = []

/-! ## The rules -/

#guard Pack.estimative.rules.map (fun rule => (rule.id, rule.severity, rule.needs, rule.refines)) =
  [("STY-E01", .warn, [.words], [.reading]), ("STY-E02", .warn, [.words], []),
   ("STY-E03", .warn, [.words], [.syntax]), ("STY-E04", .warn, [.words], [.reading])]
#guard ((Pack.styE01.detect (doc "It may rain, and it might snow in May.")).map fun hit =>
    hit.span.start) = [1, 6, 9]

/-! ## The kernel evaluates the detectors -/

/-- A short text with a hit of each detector. -/
def sample : Doc :=
  Doc.of (segment "It is likely with low confidence. It is certain and probable.".toList)
    { classes := [("estimative-first", ["likely"]), ("estimative-second", ["probable"]),
                  ("confidence", [.phrase ["low", "confidence"]]), ("certainty", ["certain"])] }

example : (mixedScale sample).map (·.span) = [⟨11, 12⟩] := by decide +kernel
example : (withConfidence sample).map (·.span) = [⟨2, 6⟩] := by decide +kernel
example : (certaintyWords sample).map (·.span) = [⟨9, 10⟩] := by decide +kernel

end BarocoTest.Style.Estimative
