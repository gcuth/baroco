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

/-- A rule that needs a syntax annotation, which this build does not have. -/
def needsSyntax : Rule :=
  { id := "STY-S10", title := "Agentless passives", needs := [.words, .syntax], severity := .warn,
    repairs := [], detect := fun _ => [] }

/-- A rule that runs on words, and that a syntax annotation and a reading refine. -/
def refined : Rule :=
  { Pack.styW02 with id := "STY-W04", title := "Doing work", refines := [.syntax, .reading] }

/-- The rules of the tests: one that runs and one that does not. -/
def rules : List Rule := [Pack.styW02, needsSyntax]

/-- A style check of a text where each word `x` is in the class `stock`. -/
def run (text : String) (log : Log := Log.empty) (settings : Settings := [])
    (rules : List Rule := rules) : StyleRun :=
  { rules, settings, log
    doc := Doc.of (segment text.toList) { classes := [("stock", ["x"])] } }

/-- A text with `count` words `x`. -/
def xs (count : Nat) : String := " ".intercalate (List.replicate count "x")

/-! ## Rules that run and rules that do not run -/

#guard missingLayer Pack.styW02 = none
#guard missingLayer needsSyntax = some .syntax
#guard (run "a").ran.map (·.id) = ["STY-W02"]

#guard ((run "a").ruleJson Pack.styW02).compress =
  "{\"id\":\"STY-W02\",\"severity\":\"ban\",\"status\":\"run\",\"title\":\"Stock vocabulary\"}"
#guard ((run "a").ruleJson needsSyntax).compress =
  "{\"id\":\"STY-S10\",\"needs\":\"syntax\",\"severity\":\"warn\",\"status\":\"not-run\"," ++
  "\"title\":\"Agentless passives\"}"
-- A rule that ran names the layers that refine it and that are absent.
#guard ((run "a").ruleJson refined).compress =
  "{\"id\":\"STY-W04\",\"severity\":\"ban\",\"status\":\"run\",\"title\":\"Doing work\"," ++
  "\"without\":[\"syntax\",\"reading\"]}"
#guard (run "a").stateOf Pack.styW02 = .ran [] && (run "a").stateOf needsSyntax = .notRun .syntax
#guard (run "a").stateOf refined = .ran [.syntax, .reading]
#guard (run "a" (settings := [("STY-W04", { off := some true })])).stateOf refined = .off
-- A rule with a budget shows its budget.
#guard ((run "a").ruleJson Pack.styW08).compress =
  "{\"budget\":{\"limit\":1,\"per\":200},\"id\":\"STY-W08\",\"severity\":\"warn\"," ++
  "\"status\":\"run\",\"title\":\"Intensifiers\"}"

/-! ## Settings of the owner -/

/-- Settings that make stock vocabulary a note and turn the second rule off. -/
def settings : Settings :=
  [("STY-W02", { severity := some .note, budget := some (.count 1) }),
   ("STY-S10", { off := some true })]

#guard ((run "a" (settings := settings)).ruleJson Pack.styW02).compress =
  "{\"budget\":{\"limit\":1},\"id\":\"STY-W02\",\"severity\":\"note\",\"status\":\"run\"," ++
  "\"title\":\"Stock vocabulary\"}"
#guard ((run "a" (settings := settings)).ruleJson needsSyntax).compress =
  "{\"id\":\"STY-S10\",\"severity\":\"warn\",\"status\":\"off\",\"title\":\"Agentless passives\"}"
-- The setting changes the findings: one hit is in the budget, and the other is a note.
#guard (run "x a x" (settings := settings)).lines =
  ["Style: 1 finding from 1 rule.",
   "F-0001 STY-W02 note p01 [2, 3) \"x\": Stock vocabulary (class stock). " ++
   "This is hit 2 of 2; the budget is 1 for each document.",
   "Off: STY-S10."]
-- A rule that is off gives no finding.
#guard (run "x" (settings := [("STY-W02", { off := some true })])).lines =
  ["Style: 0 findings from 0 rules.", "Off: STY-W02.",
   "Not run, because the layer syntax is absent: STY-S10."]
-- One line names the rules of each state, in the order of the rules.
#guard (run "a" (settings := [("STY-W08", { off := some true }), ("STY-W02", { off := some true })])
    (rules := [Pack.styW02, needsSyntax, refined, Pack.styW08, { needsSyntax with id := "STY-S11" },
               { refined with id := "STY-T05", refines := [.reading] }])).lines =
  ["Style: 0 findings from 2 rules.",
   "Off: STY-W02, STY-W08.",
   "Not run, because the layer syntax is absent: STY-S10, STY-S11.",
   "Run without the layer syntax: STY-W04.",
   "Run without the layer reading: STY-W04, STY-T05."]

/-! ## The lines of text -/

#guard (run "a x b").lines =
  ["Style: 1 finding from 1 rule.",
   "F-0001 STY-W02 error p01 [1, 2) \"x\": Stock vocabulary (class stock).",
   "Not run, because the layer syntax is absent: STY-S10."]
#guard (run "a b" (rules := [Pack.styW02])).lines = ["Style: 0 findings from 1 rule."]

/-- The log after a first run on the text `a x b x`, where the first finding was waived. -/
def waived : Log :=
  { findings := (run "a x b x").entries.map fun entry => (entry.id, entry.finding.key)
    dispositions := [{ finding := 1, status := .waived, blame := .text, reason := "r" }] }

-- A finding of the log keeps its id and shows its status; the summary counts the open ones.
#guard (run "a x b x" waived (rules := [Pack.styW02])).lines =
  ["Style: 2 findings from 1 rule; 1 open.",
   "F-0001 STY-W02 error p01 [1, 2) \"x\": Stock vocabulary (class stock). [waived]",
   "F-0002 STY-W02 error p01 [3, 4) \"x\": Stock vocabulary (class stock)."]
-- Only a new finding goes to the log.
#guard (run "a x b x x" waived).entries.map (fun entry => (entry.id, entry.isNew)) =
  [(1, false), (2, false), (3, true)]

-- The count of the lexicon entries with a part of speech.
#guard inactiveLines { classes := [] } = []
#guard inactiveLines { classes := [("stock", [.tagged "leverage" "VERB"])] } =
  ["1 lexicon entry with a part of speech did not apply: it needs the layer syntax."]
#guard ({ rules := [Pack.styW02], settings := [], log := Log.empty,
          doc := Doc.of (segment "a b".toList)
            { classes := [("stock", [.tagged "leverage" "VERB", .tagged "harness" "VERB"])] }
        } : StyleRun).lines.getLast? =
  some "2 lexicon entries with a part of speech did not apply: they need the layer syntax."

-- A finding with no place has no place in its line.
#guard findingLine [] { finding := { check := "SRC-NFC", severity := .note, place := none,
                                     message := "Text." },
                        id := 7, status := .open, blame := .open, isNew := true } =
  "F-0007 SRC-NFC note: Text."

/-- A finding about the first `count` words of a paragraph of 14 words, as a line of text. -/
def lineOf (count : Nat) : String :=
  findingLine (segment "a b c d e f g h i j k l m n".toList)
    { finding := { check := "STY-S04", severity := .error, place := some ⟨⟨1⟩, ⟨0, count⟩⟩,
                   message := "Text." },
      id := 1, status := .fixed, blame := .text, isNew := false }

-- The line quotes the words of the finding, and a long quote in its short form.
#guard lineOf 2 = "F-0001 STY-S04 error p01 [0, 2) \"a b\": Text. [fixed]"
#guard lineOf 14 = "F-0001 STY-S04 error p01 [0, 14) \"a b c d e f ... l m n\": Text. [fixed]"
-- A place with no words has no quote.
#guard lineOf 20 = "F-0001 STY-S04 error p01 [0, 20): Text. [fixed]"

/-! ## A finding about the document as a whole -/

/-- A rule that gives one finding about each document. -/
def whole : Rule :=
  { id := "STY-C07", title := "Flat rhythm", needs := [.words], severity := .note, repairs := []
    detect := fun _ => [], detectWhole := fun _ => ["a reason"] }

-- The line of the finding has no place and no quote, and it is after the findings in words.
#guard (run "a x" (rules := [whole, Pack.styW02])).lines =
  ["Style: 2 findings from 2 rules.",
   "F-0001 STY-W02 error p01 [1, 2) \"x\": Stock vocabulary (class stock).",
   "F-0002 STY-C07 note: Flat rhythm (a reason)."]

/-! ## At most 30 findings in a response -/

/-- The number in the field `findings_total` and the length of the field `findings`. -/
def counts (text : String) : Option Nat × Option Nat :=
  let fields := Json.mkObj (run text).fields
  ((fields.getObjValAs? Nat "findings_total").toOption,
   (fields.getObjVal? "findings" >>= (·.getArr?)).toOption.map (·.size))

#guard counts (xs 3) = (some 3, some 3)
#guard counts (xs 30) = (some 30, some 30)
#guard counts (xs 31) = (some 31, some 30)
#guard counts (xs 75) = (some 75, some 30)

#guard (run (xs 30)).lines.length = 32
#guard (run (xs 31)).lines.getLast? =
  some "Not run, because the layer syntax is absent: STY-S10."
#guard (findingsLines (run (xs 31)).doc.blocks (run (xs 31)).entries).getLast? =
  some "... and 1 more finding. Call report for all findings."
#guard (findingsLines (run (xs 75)).doc.blocks (run (xs 75)).entries).getLast? =
  some "... and 45 more findings. Call report for all findings."
#guard (findingsLines (run (xs 75)).doc.blocks (run (xs 75)).entries).length = 31

end BarocoTest.Wire.Style
