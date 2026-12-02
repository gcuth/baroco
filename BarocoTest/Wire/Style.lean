import Baroco.Wire.Style

/-!
# Tests for `Baroco.Wire.Style` and for the summary of findings
-/

namespace BarocoTest.Wire.Style

open Lean (Json)
open Baroco
open Baroco.Source
open Baroco.Report
open Baroco.Style
open Baroco.Wire

/-- A document where each word `x` is in the class `stock`. -/
def doc (text : String) : Doc :=
  Doc.of (segment text.toList) { classes := [("stock", ["x"])] }

/-- A rule that needs a syntax annotation, which this build does not have. -/
def needsSyntax : Rule :=
  { id := "STY-S10", title := "Agentless passives", needs := [.words, .syntax], severity := .warn,
    repairs := [], detect := fun _ => [] }

/-- The rules of the tests: one that runs and one that does not. -/
def rules : List Rule := [Pack.styW02, needsSyntax]

/-- A text with `count` words `x`. -/
def xs (count : Nat) : String := " ".intercalate (List.replicate count "x")

/-! ## Rules that run and rules that do not run -/

#guard missingLayer Pack.styW02 = none
#guard missingLayer needsSyntax = some .syntax
#guard (runnable rules).map (·.id) = ["STY-W02"]

#guard (ruleJson Pack.styW02).compress =
  "{\"id\":\"STY-W02\",\"severity\":\"ban\",\"status\":\"run\",\"title\":\"Stock vocabulary\"}"
#guard (ruleJson needsSyntax).compress =
  "{\"id\":\"STY-S10\",\"needs\":\"syntax\",\"severity\":\"warn\",\"status\":\"not-run\"," ++
  "\"title\":\"Agentless passives\"}"

/-! ## The lines of text -/

#guard styleLines rules (doc "a x b") Log.empty =
  ["Style: 1 finding from 1 rule.",
   "F-0001 STY-W02 error p01 [1, 2): Stock vocabulary: \"x\" (class stock).",
   "STY-S10 did not run: it needs the layer syntax."]
#guard styleLines [Pack.styW02] (doc "a b") Log.empty = ["Style: 0 findings from 1 rule."]

/-- The log after a first run on the text `a x b x`, where the first finding was waived. -/
def waived : Log :=
  let entries := styleEntries rules (doc "a x b x") Log.empty
  { findings := entries.map fun entry => (entry.id, entry.finding.key)
    dispositions := [{ finding := 1, status := .waived, blame := .text, reason := "r" }] }

-- A finding of the log keeps its id and shows its status; the summary counts the open ones.
#guard styleLines [Pack.styW02] (doc "a x b x") waived =
  ["Style: 2 findings from 1 rule; 1 open.",
   "F-0001 STY-W02 error p01 [1, 2): Stock vocabulary: \"x\" (class stock). [waived]",
   "F-0002 STY-W02 error p01 [3, 4): Stock vocabulary: \"x\" (class stock)."]
-- Only a new finding goes to the log.
#guard (styleEntries [Pack.styW02] (doc "a x b x x") waived).map (fun entry =>
    (entry.id, entry.isNew)) = [(1, false), (2, false), (3, true)]

-- The count of the lexicon entries with a part of speech.
#guard inactiveLines { classes := [] } = []
#guard inactiveLines { classes := [("stock", [.tagged "leverage" "VERB"])] } =
  ["1 lexicon entry with a part of speech did not apply: it needs the layer syntax."]
#guard (styleLines [Pack.styW02]
    (Doc.of (segment "a b".toList)
      { classes := [("stock", [.tagged "leverage" "VERB", .tagged "harness" "VERB"])] })
    Log.empty).getLast? =
  some "2 lexicon entries with a part of speech did not apply: they need the layer syntax."

-- A finding with no place has no place in its line.
#guard findingLine { finding := { check := "SRC-NFC", severity := .note, place := none,
                                  message := "Text." },
                     id := 7, status := .open, blame := .open, isNew := true } =
  "F-0007 SRC-NFC note: Text."

/-! ## At most 30 findings in a response -/

/-- The number in the field `findings_total` and the length of the field `findings`. -/
def counts (text : String) : Option Nat × Option Nat :=
  let fields := Json.mkObj (styleFields rules (doc text) Log.empty)
  ((fields.getObjValAs? Nat "findings_total").toOption,
   (fields.getObjVal? "findings" >>= (·.getArr?)).toOption.map (·.size))

#guard counts (xs 3) = (some 3, some 3)
#guard counts (xs 30) = (some 30, some 30)
#guard counts (xs 31) = (some 31, some 30)
#guard counts (xs 75) = (some 75, some 30)

#guard (styleLines rules (doc (xs 30)) Log.empty).length = 32
#guard (styleLines rules (doc (xs 31)) Log.empty).getLast? = some "STY-S10 did not run: it needs the layer syntax."
#guard (findingsLines (styleEntries [Pack.styW02] (doc (xs 31)) Log.empty)).getLast? =
  some "... and 1 more finding. Call report for all findings."
#guard (findingsLines (styleEntries [Pack.styW02] (doc (xs 75)) Log.empty)).getLast? =
  some "... and 45 more findings. Call report for all findings."
#guard (findingsLines (styleEntries [Pack.styW02] (doc (xs 75)) Log.empty)).length = 31

end BarocoTest.Wire.Style
