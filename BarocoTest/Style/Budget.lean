import Baroco.Style.Pack

/-!
# Tests for budgets and for the settings of rules
-/

namespace BarocoTest.Style.Budget

open Baroco
open Baroco.Source
open Baroco.Report
open Baroco.Style

/-- A lexicon where `very` and `really` are intensifiers and `x` is stock vocabulary. -/
def lexicon : Lexicon :=
  { classes := [("intensifier", ["very", "really"]), ("stock", ["x"]), ("em-dash", ["—", "---"])] }

/-- The document of a text. -/
def doc (text : String) : Doc := Doc.of (segment text.toList) lexicon

/-- A text of `count` plain words. -/
def filler (count : Nat) : String := " ".intercalate (List.replicate count "word")

/-! ## The number of hits that a budget permits -/

-- The two numbers are the words and the clauses of the text.
#guard (Budget.count 2).allowed 0 0 = 2 && (Budget.count 2).allowed 5000 100 = 2
-- A rate permits `limit × words / per` hits, rounded up. It does not count the clauses.
#guard (Budget.rate 1 200).allowed 0 9 = 0
#guard (Budget.rate 1 200).allowed 1 9 = 1
#guard (Budget.rate 1 200).allowed 200 9 = 1
#guard (Budget.rate 1 200).allowed 201 9 = 2
#guard (Budget.rate 2 100).allowed 250 9 = 5
#guard (Budget.rate 2 100).allowed 251 9 = 6
#guard (Budget.rate 1 0).allowed 100 9 = 0
-- A share permits `limit × clauses / per` hits, rounded up. It does not count the words.
#guard (Budget.share 1 10).allowed 5000 0 = 0 && (Budget.share 1 10).allowed 0 1 = 1
#guard (Budget.share 1 10).allowed 0 10 = 1 && (Budget.share 1 10).allowed 0 11 = 2
#guard (Budget.share 2 10).allowed 0 25 = 5 && (Budget.share 2 10).allowed 0 26 = 6
#guard (Budget.share 1 0).allowed 0 100 = 0

#guard (Budget.count 2).describe = "2 for each document"
#guard (Budget.rate 1 200).describe = "1 for each 200 words"
#guard (Budget.share 1 10).describe = "1 for each 10 clauses"

/-! ## A rule with a budget gives findings only for the hits over the budget -/

/-- A rule on the class `intensifier` with the budget `budget`. -/
def intensifiers (budget : Option Budget) : Rule :=
  { id := "STY-W08", title := "Intensifiers", needs := [.words], severity := .warn,
    repairs := ["Remove the intensifier."], budget, detect := lexical "intensifier" }

/-- The first words of the findings of a rule in a text. -/
def starts (rule : Rule) (text : String) : List Nat :=
  (findings [rule] (doc text)).filterMap fun finding => finding.place.map (·.span.start)

-- With no budget, each hit is a finding.
#guard starts (intensifiers none) "It is very good and really new." = [2, 5]
-- With a budget of 1 for the document, the second hit is over the budget.
#guard starts (intensifiers (some (.count 1))) "It is very good and really new." = [5]
#guard starts (intensifiers (some (.count 2))) "It is very good and really new." = []
#guard starts (intensifiers (some (.count 0))) "It is very good and really new." = [2, 5]
-- A rate: 7 words permit one hit for each started 200 words.
#guard starts (intensifiers (some (.rate 1 200))) "It is very good and really new." = [5]
#guard starts (intensifiers (some (.rate 1 200))) ("Very " ++ filler 200 ++ " really.") = []
#guard starts (intensifiers (some (.rate 1 200))) ("Very " ++ filler 197 ++ " really.") = [198]
-- The hits of a document count together, across its paragraphs.
#guard (findings [intensifiers (some (.count 1))] (doc "Very good.\n\nReally new.")).map
    (fun finding => finding.place.map (·.para.toString)) = [some "p02"]

-- The message says which hit this is, and the evidence names the budget.
#guard (findings [intensifiers (some (.count 1))] (doc "Very, very, really.")).map (·.message) =
  ["Intensifiers (class intensifier). This is hit 2 of 3; the budget is 1 for each document.",
   "Intensifiers (class intensifier). This is hit 3 of 3; the budget is 1 for each document."]
#guard (findings [intensifiers (some (.count 1))] (doc "Very, very.")).map (·.evidence) =
  [[("rule", .text "Intensifiers"), ("why", .text "class intensifier"),
    ("budget", .text "1 for each document")]]

/-! ## A waiver of the source takes the hits of a block out -/

/-- The document of a text, where the source waives the rule `STY-W08` for the block with
the number `para`. -/
def waived (text : String) (para : Nat) : Doc := (doc text).waiving [("STY-W08", ⟨para⟩)]

-- The rule leaves out its hits in the block. The other blocks keep their hits.
#guard ((intensifiers none).hits (waived "Very good.\n\nReally new." 1)).map (·.para.toString) =
  ["p02"]
#guard ((intensifiers none).hits (waived "Very good.\n\nReally new." 2)).map (·.para.toString) =
  ["p01"]
-- `found` keeps the hits that a waiver leaves out.
#guard ((intensifiers none).found (waived "Very good.\n\nReally new." 1)).length = 2
-- A waiver for another rule, or for a block that the document does not have, changes nothing.
#guard ((intensifiers none).hits ((doc "Very good.").waiving [("STY-W02", ⟨1⟩)])).length = 1
#guard ((intensifiers none).hits (waived "Very good." 2)).length = 1
#guard (waived "Very good.\n\nReally new." 2).waives "STY-W08" ⟨2⟩
#guard !(waived "Very good.\n\nReally new." 2).waives "STY-W08" ⟨1⟩
#guard !(waived "Very good.\n\nReally new." 2).waives "STY-W02" ⟨2⟩
-- A hit in such a block does not count for the budget. Without the waiver, the hit of the
-- first block uses the budget, and the two hits of the second block are findings.
#guard (findings [intensifiers (some (.count 1))]
    (doc "Very good.\n\nReally new and very old.")).length = 2
#guard (findings [intensifiers (some (.count 1))]
    (waived "Very good.\n\nReally new and very old." 1)).map (·.message) =
  ["Intensifiers (class intensifier). This is hit 2 of 2; the budget is 1 for each document."]

/-! ## Settings: the owner changes the severity or the budget of a rule, or turns it off -/

/-- The rules of the tests. -/
def rules : List Rule := [Pack.styW02, intensifiers (some (.rate 1 200))]

/-- Settings that change each of the two rules. -/
def settings : Settings :=
  [("STY-W02", { severity := some .note }),
   ("STY-W08", { budget := some (.count 0), off := some false })]

#guard ((configure rules settings).map fun rule => (rule.id, rule.severity, rule.budget)) =
  [("STY-W02", .note, none), ("STY-W08", .warn, some (.count 0))]
#guard ((configure rules [("STY-W08", { off := some true })]).map (·.id)) = ["STY-W02"]
#guard ((configure rules []).map (·.id)) = ["STY-W02", "STY-W08"]
#guard isOff [("STY-W08", { off := some true })] (intensifiers none)
#guard !isOff settings (intensifiers none) && !isOff [] Pack.styW02

/-- A rule that is off when the owner gives no setting for it. -/
def offByDefault : Rule := { Pack.styW02 with off := true }

-- Such a rule is off with no setting, and with a setting that does not say `off`. The
-- setting `off: false` turns it on.
#guard isOff [] offByDefault && isOff [("STY-W02", { severity := some .note })] offByDefault
#guard !isOff [("STY-W02", { off := some false })] offByDefault
#guard (configure [offByDefault] []).isEmpty
#guard ((configure [offByDefault] [("STY-W02", { off := some false, severity := some .note })]).map
    fun rule => (rule.id, rule.severity)) = [("STY-W02", .note)]
-- One rule of the catalogue is off by default.
#guard (Style.rules.filter (·.off)).map (·.id) = ["STY-F05"]

-- A later setting for a rule replaces the fields that it gives and keeps the others.
#guard mergeSettings [("STY-W08", { severity := some .note, budget := some (.count 3) })]
    [("STY-W08", { budget := some (.count 0) }), ("STY-W02", { off := some true })] =
  [("STY-W08", { severity := some .note, budget := some (.count 0) }),
   ("STY-W02", { off := some true })]

/-! ## The rules of this task -/

#guard starts Pack.styW08 "It is very good and really new." = [5]
#guard (Pack.styW08.severity, Pack.styW08.budget) = (.warn, some (.rate 1 200))
#guard starts Pack.styF01 "One — two — three — four --- five." = [5, 7]
#guard starts Pack.styF01 "One — two — three." = []
#guard (Pack.styF01.severity, Pack.styF01.budget) = (.ban, some (.count 2))
#guard (Style.rules.map (·.id)) =
  ["STY-W01", "STY-W02", "STY-W03", "STY-W04", "STY-W05", "STY-W06", "STY-W07", "STY-W08",
   "STY-W09", "STY-S01", "STY-S02", "STY-S03", "STY-S04", "STY-S05", "STY-S06", "STY-S07",
   "STY-S08", "STY-S09", "STY-P01", "STY-P02", "STY-P03", "STY-T01", "STY-T02", "STY-T03",
   "STY-T04", "STY-T05", "STY-T06", "STY-T07", "STY-T08", "STY-T09", "STY-T10", "STY-C01",
   "STY-C02", "STY-C03", "STY-C04", "STY-C05", "STY-C06", "STY-C07", "STY-S10", "STY-S11",
   "STY-S12", "STY-S13", "STY-S14", "STY-S15", "STY-S16", "STY-S17", "STY-S18", "STY-P04",
   "STY-P05", "STY-P06", "STY-F01", "STY-F02", "STY-F03", "STY-F04", "STY-F05", "STY-E01",
   "STY-E02", "STY-E03", "STY-E04", "STY-Q01", "STY-Q02",
   "STY-Q03"]
-- No two rules have one id.
#guard (Style.rules.map (·.id)).eraseDups.length = Style.rules.length

/-! ## The packs -/

#guard Style.packs.map (·.name) = ["tropes", "clarity", "format", "estimative", "scholarly"]
#guard Style.packs.map (·.rules.length) = [38, 12, 5, 4, 3]
#guard Style.rules.map (·.id) = (Style.packs.flatMap (·.rules)).map (·.id)
-- A rule is in the pack of its letter: the rules of the pack `format` are the rules `STY-F`.
#guard Pack.format.rules.all (·.id.startsWith "STY-F")
#guard Pack.estimative.rules.all (·.id.startsWith "STY-E")

/-! ## A hit with a severity of its own -/

/-- A rule that warns for each `x`, and that bans the first `x` of a text. The budget
permits `limit` hits. -/
def twoReactions (limit : Nat) : Rule :=
  { id := "STY-P01", title := "Two reactions", needs := [.words], severity := .warn,
    repairs := [], budget := some (.count limit)
    detect := fun doc => (lexical "stock" doc).zipIdx.map fun (hit, index) =>
      if index == 0 then { hit with severity := some .ban } else hit }

/-- The severity, the first word and the message of each finding of a rule in a text. -/
def reactions (rule : Rule) (text : String) : List (Report.Severity × Nat × String) :=
  (rule.findings (doc text)).map fun finding =>
    (finding.severity, (finding.place.map (·.span.start)).getD 0, finding.message)

-- The hit with a severity of its own is a finding with that severity. The budget does not
-- count it: the other three hits are the hits 1 to 3.
#guard reactions (twoReactions 1) "x x x x" =
  [(.error, 0, "Two reactions (class stock)."),
   (.warn, 2, "Two reactions (class stock). This is hit 2 of 3; the budget is 1 for each document."),
   (.warn, 3, "Two reactions (class stock). This is hit 3 of 3; the budget is 1 for each document.")]
#guard (reactions (twoReactions 3) "x x x x").map (·.1) = [.error]
-- Its finding has no budget in its evidence.
#guard ((twoReactions 1).findings (doc "x x")).map (·.evidence.length) = [2]
#guard ((twoReactions 0).findings (doc "x x")).map (·.evidence.length) = [2, 3]

/-- The rule `twoReactions` after the settings `setting`. -/
def configured (setting : Setting) : Rule :=
  ((configure [twoReactions 1] [("STY-P01", setting)]).head?).getD (twoReactions 1)

-- A severity of the owner is the severity of each finding of the rule. The budget still
-- does not count the hit that had a severity of its own.
#guard (reactions (configured { severity := some .note }) "x x x x").map (fun (severity, start, _) =>
    (severity, start)) = [(.note, 0), (.note, 2), (.note, 3)]
-- With no severity of the owner, each hit keeps its reaction.
#guard (reactions (configured { budget := some (.count 2) }) "x x x x").map (fun (severity, start, _) =>
    (severity, start)) = [(.error, 0), (.warn, 3)]

/-! ## The kernel evaluates a rule with a budget -/

example : (findings [intensifiers (some (.count 1))]
    (Doc.of (segment "very very".toList) { classes := [("intensifier", ["very"])] })).length = 1 := by
  decide +kernel

end BarocoTest.Style.Budget
