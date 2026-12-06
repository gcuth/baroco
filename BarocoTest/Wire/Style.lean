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

/-- A rule that needs a syntax annotation. -/
def needsSyntax : Rule :=
  { id := "STY-S10", title := "Agentless passives", needs := [.words, .syntax], severity := .warn,
    repairs := [], detect := fun _ => [] }

/-- A rule that runs on words, and that a syntax annotation and a reading refine. -/
def refined : Rule :=
  { Pack.styW02 with id := "STY-W04", title := "Doing work", refines := [.syntax, .reading] }

/-- The rules of the tests: one that runs and one that does not. -/
def rules : List Rule := [Pack.styW02, needsSyntax]

/-- A style check of a text where each word `x` is in the class `stock`. The rules are the
rules of one pack with the name `test`. -/
def run (text : String) (log : Log := Log.empty) (settings : Settings := [])
    (rules : List Rule := rules) : StyleRun :=
  { packs := [{ name := "test", rules }], settings, log
    doc := Doc.of (segment text.toList) { classes := [("stock", ["x"])] } }

/-- A text with `count` words `x`. -/
def xs (count : Nat) : String := " ".intercalate (List.replicate count "x")

/-! ## Rules that run and rules that do not run -/

#guard (run "a").missingLayer Pack.styW02 = none
#guard (run "a").missingLayer needsSyntax = some .syntax
-- The Markdown structure is a layer of each document.
#guard (run "a").missingLayer Pack.styF02 = none && (run "a").present = [.words, .markdown]
#guard (run "a").ran.map (·.id) = ["STY-W02"]

#guard ((run "a").ruleJson "test" Pack.styW02).compress =
  "{\"id\":\"STY-W02\",\"pack\":\"test\",\"severity\":\"ban\",\"status\":\"run\"," ++
  "\"title\":\"Stock vocabulary\"}"
#guard ((run "a").ruleJson "test" needsSyntax).compress =
  "{\"id\":\"STY-S10\",\"needs\":\"syntax\",\"pack\":\"test\",\"severity\":\"warn\"," ++
  "\"status\":\"not-run\",\"title\":\"Agentless passives\"}"
-- A rule that ran names the layers that refine it and that are absent.
#guard ((run "a").ruleJson "test" refined).compress =
  "{\"id\":\"STY-W04\",\"pack\":\"test\",\"severity\":\"ban\",\"status\":\"run\"," ++
  "\"title\":\"Doing work\",\"without\":[\"syntax\",\"reading\"]}"
#guard (run "a").stateOf Pack.styW02 = .ran [] && (run "a").stateOf needsSyntax = .notRun .syntax
#guard (run "a").stateOf refined = .ran [.syntax, .reading]
#guard (run "a" (settings := [("STY-W04", { off := some true })])).stateOf refined = .off
-- A rule that is off by default is off with no setting, and a setting turns it on.
#guard (run "x" (rules := [{ Pack.styW02 with off := true }])).lines =
  ["Style: 0 findings from 0 rules.", "Off: STY-W02."]
#guard (run "x" (settings := [("STY-W02", { off := some false })])
    (rules := [{ Pack.styW02 with off := true }])).lines =
  ["Style: 1 finding from 1 rule.",
   "F-0001 STY-W02 error p01 [0, 1) \"x\": Stock vocabulary (class stock)."]
-- A rule with a budget shows its budget.
#guard ((run "a").ruleJson "test" Pack.styW08).compress =
  "{\"budget\":{\"limit\":1,\"per\":200},\"id\":\"STY-W08\",\"pack\":\"test\"," ++
  "\"severity\":\"warn\",\"status\":\"run\",\"title\":\"Intensifiers\"}"

/-! ## Settings of the owner -/

/-- Settings that make stock vocabulary a note and turn the second rule off. -/
def settings : Settings :=
  [("STY-W02", { severity := some .note, budget := some (.count 1) }),
   ("STY-S10", { off := some true })]

#guard ((run "a" (settings := settings)).ruleJson "test" Pack.styW02).compress =
  "{\"budget\":{\"limit\":1},\"id\":\"STY-W02\",\"pack\":\"test\",\"severity\":\"note\"," ++
  "\"status\":\"run\",\"title\":\"Stock vocabulary\"}"
#guard ((run "a" (settings := settings)).ruleJson "test" needsSyntax).compress =
  "{\"id\":\"STY-S10\",\"pack\":\"test\",\"severity\":\"warn\",\"status\":\"off\"," ++
  "\"title\":\"Agentless passives\"}"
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

/-! ## The syntax layer -/

/-- A current annotation of a block by the reader `reader`: the words of the block in one
sentence, with no tree, and with one note of the validation at the first word. -/
def current (reader : String) (block : Block) : Current :=
  { reader, block, sentences := []
    rows := block.words.map fun word =>
      { word := word.index, sentence := 0, form := word.form, lemma := word.form, upos := .x,
        features := [], head := none, relation := .root }
    remarks := [{ check := "SYN-LONG", severity := .note, message := "Long.", readers := [reader]
                  place := some ⟨block.id, ⟨0, 1⟩⟩ }] }

/-- The rules of the tests of the syntax layer: a lexical rule, a rule that reads the
sentences, a rule that needs the layer, and a rule that the layer refines but that does not
read it. The last two rules give no hit. -/
def layered : List Rule :=
  [Pack.styW02, Pack.styS04, needsSyntax, { refined with detect := fun _ => [] }]

/-- A style check of a text of two paragraphs, `An ox. An ox. An ox.` and `Be so.`, where
each of the readers `readers` gave an annotation of the paragraphs with their numbers. The
layer is in the order of the names of the readers. -/
def annotated (readers : List (String × List Nat))
    (lexicon : Lexicon := { classes := [("stock", ["ox"])] }) : StyleRun :=
  let blocks := segment "An ox. An ox. An ox.\n\nBe so.".toList
  let layer := (readers.mergeSort fun first second => first.1 ≤ second.1).flatMap
    fun (reader, paras) =>
      (blocks.filter fun block => paras.contains block.id.number).map (current reader)
  { packs := [{ name := "test", rules := layered }], settings := [], log := Log.empty, layer
    doc := Doc.of blocks lexicon (parsesOf layer) }

/-- The check, the paragraph and the readers of each current finding of a style check. -/
def found (checked : StyleRun) : List (String × Option String × List String) :=
  checked.entries.map fun entry =>
    (entry.finding.check, entry.finding.place.map (·.para.toString), entry.finding.readers)

-- With no annotation, the rule that needs the layer does not run, and the provisional
-- sentences give three sentences with the same first two words.
#guard (annotated []).present = [.words, .markdown] && (annotated []).gaps.length = 2
#guard (annotated []).stateOf needsSyntax = .notRun .syntax
#guard (annotated []).stateOf Pack.styS04 = .ran [.syntax]
#guard ((found (annotated [])).map (·.1)) = ["STY-S04", "STY-W02", "STY-W02", "STY-W02"]
#guard (annotated []).inForce = []

-- With an annotation of each paragraph, the layer is present for each rule that reads it.
-- The annotation gives the first paragraph as one sentence, so the rule of the sentences has
-- no hit. The note of each annotation is a current finding.
#guard (annotated [("s1", [1, 2])]).present = [.words, .syntax, .markdown]
#guard (annotated [("s1", [1, 2])]).gaps = []
#guard (annotated [("s1", [1, 2])]).stateOf needsSyntax = .ran []
#guard (annotated [("s1", [1, 2])]).stateOf Pack.styS04 = .ran []
#guard (annotated [("s1", [1, 2])]).stateOf refined = .ran [.syntax, .reading]
#guard found (annotated [("s1", [1, 2])]) =
  [("SYN-LONG", some "p01", ["s1"]), ("STY-W02", some "p01", []), ("STY-W02", some "p01", []),
   ("STY-W02", some "p01", []), ("SYN-LONG", some "p02", ["s1"])]
#guard (annotated [("s1", [1, 2])]).inForce.map (fun (para, reader) => (para.toString, reader)) =
  [("p01", "s1"), ("p02", "s1")]

-- With an annotation of one paragraph of two, a rule that reads the layer ran without it for
-- the other paragraph.
#guard (annotated [("s1", [2])]).gaps.map (·.toString) = ["p01"]
#guard (annotated [("s1", [2])]).stateOf needsSyntax = .ran [.syntax]
#guard (annotated [("s1", [2])]).stateOf Pack.styS04 = .ran [.syntax]
#guard (found (annotated [("s1", [2])])).filter (·.1 == "STY-S04") = [("STY-S04", some "p01", [])]

-- The annotation in force for a paragraph is that of the first reader in the order of the
-- names. The notes of each current annotation are findings.
#guard (annotated [("s1", [1, 2]), ("parser", [2])]).inForce.map
    (fun (para, reader) => (para.toString, reader)) = [("p01", "s1"), ("p02", "parser")]
#guard (found (annotated [("parser", [2]), ("s1", [1, 2])])).filter (·.1 == "SYN-LONG") =
  [("SYN-LONG", some "p01", ["s1"]), ("SYN-LONG", some "p02", ["parser"]),
   ("SYN-LONG", some "p02", ["s1"])]

-- The lines of text count the findings of the annotations, name the annotations in force,
-- and say which rules ran without the layer and for which paragraphs.
#guard (annotated [("s1", [1, 2])]).lines =
  ["Syntax: 2 findings.",
   "Style: 3 findings from 4 rules.",
   "F-0001 SYN-LONG note p01 [0, 1) \"An\": Long. Readers: s1.",
   "F-0002 STY-W02 error p01 [1, 2) \"ox\": Stock vocabulary (class stock).",
   "F-0003 STY-W02 error p01 [4, 5) \"ox\": Stock vocabulary (class stock).",
   "F-0004 STY-W02 error p01 [7, 8) \"ox\": Stock vocabulary (class stock).",
   "F-0005 SYN-LONG note p02 [0, 1) \"Be\": Long. Readers: s1.",
   "Syntax in force: s1 for p01, p02.",
   "Run without the layer syntax: STY-W04.",
   "Run without the layer reading: STY-W04."]
#guard ((annotated [("s1", [2]), ("parser", [2])]).lines.filter fun line =>
    line.startsWith "Syntax" || line.startsWith "Run without the layer syntax") =
  ["Syntax: 2 findings.",
   "Syntax in force: parser for p02.",
   "Run without the layer syntax: STY-W04.",
   "Run without the layer syntax for p01: STY-S04, STY-S10."]
#guard ((annotated []).lines.filter fun line =>
    line.startsWith "Syntax" || line.startsWith "Run without the layer syntax") =
  ["Run without the layer syntax: STY-S04, STY-W04."]

/-! ## The layer of the readings -/

/-- The reading of a reader who takes the question at the start of each of the paragraphs
`paras` as rhetorical. -/
def reading (id : String) (paras : List Nat) : Read.Reading :=
  { reader := { id, role := .blind, independence := .fresh, saw := [.text, .words] }
    answers := paras.map fun para => (⟨⟨para⟩, .quest, 0⟩, .given (.rhetorical "u1")) }

/-- The rules of the tests of the layer of the readings: a rule that reads a reading, and a
rule that a reading refines but that does not read it. The second rule gives no hit. -/
def readRules : List Rule :=
  [Pack.styS03, { refined with refines := [.reading], detect := fun _ => [] }]

/-- A style check of a text of two paragraphs, each a long question, in a version with some
well-formed readings. -/
def readBy (readings : List Read.Reading) : StyleRun :=
  { packs := [{ name := "test", rules := readRules }], settings := [], log := Log.empty, readings
    doc := Doc.of (segment ("Who could doubt this one claim of the long text?\n\n" ++
      "Who would say no to it?").toList) { classes := [] } }

-- With no reading, the layer is absent, and each rule that a reading refines ran without it.
#guard (readBy []).present = [.words, .markdown]
#guard (readBy []).unread.map (·.toString) = ["p01", "p02"] && (readBy []).unreadLines = []
#guard (readBy []).stateOf Pack.styS03 = .ran [.syntax, .reading]
#guard found (readBy []) = []
#guard (readBy []).lines =
  ["Style: 0 findings from 2 rules.",
   "Run without the layer syntax: STY-S03.",
   "Run without the layer reading: STY-S03, STY-W04."]

-- With a reading of each paragraph, the layer is present for the rule that reads it. The
-- finding of a question that the reader takes as rhetorical names the reader.
#guard (readBy [reading "b1" [1, 2]]).present = [.words, .reading, .markdown]
#guard (readBy [reading "b1" [1, 2]]).unread = []
#guard (readBy [reading "b1" [1, 2]]).gapsOf .reading = [] &&
  (readBy [reading "b1" [1, 2]]).gapsOf .words = [] &&
  (readBy [reading "b1" [1, 2]]).gapsOf .syntax = (readBy []).gaps
#guard (readBy [reading "b1" [1, 2]]).stateOf Pack.styS03 = .ran [.syntax]
#guard (readBy [reading "b1" [1, 2]]).stateOf (readRules.getD 1 refined) = .ran [.reading]
#guard found (readBy [reading "b1" [1, 2]]) =
  [("STY-S03", some "p01", ["b1"]), ("STY-S03", some "p02", ["b1"])]
#guard (readBy [reading "b1" [1, 2]]).lines =
  ["Style: 2 findings from 2 rules.",
   "F-0001 STY-S03 error p01 [0, 11) \"Who could doubt this one claim of the long text?\": " ++
   "Question answered at once (a rhetorical question). Readers: b1.",
   "F-0002 STY-S03 error p02 [0, 7) \"Who would say no to it?\": " ++
   "Question answered at once (a rhetorical question). Readers: b1.",
   "Run without the layer syntax: STY-S03.",
   "Run without the layer reading: STY-W04."]
#guard ((readBy [reading "b1" [1, 2]]).ruleJson "test" Pack.styS03).compress =
  "{\"id\":\"STY-S03\",\"pack\":\"test\",\"severity\":\"ban\",\"status\":\"run\"," ++
  "\"title\":\"Question answered at once\",\"without\":[\"syntax\"]}"

-- A paragraph with a word that no reading reads is a gap of the layer: a rule that reads the
-- layer ran without it for this paragraph, and the lines of text name the paragraph.
#guard (readBy [reading "b1" [2]]).unread.map (·.toString) = ["p01"]
#guard (readBy [reading "b1" [2]]).stateOf Pack.styS03 = .ran [.syntax, .reading]
#guard (readBy [reading "b1" [2]]).unreadLines = ["No well-formed reading reads p01."]
#guard ((readBy [reading "b1" [2]]).lines.filter (·.startsWith "Run without the layer reading")) =
  ["Run without the layer reading: STY-W04.",
   "Run without the layer reading for p01: STY-S03."]
-- A paragraph is no gap if one reading reads it.
#guard (readBy [reading "b1" [1], reading "b2" [2]]).unread = []
#guard (readBy [reading "b1" [1], reading "b2" [2]]).stateOf Pack.styS03 = .ran [.syntax]
#guard found (readBy [reading "b1" [1], reading "b2" [1, 2]]) =
  [("STY-S03", some "p01", ["b1"]), ("STY-S03", some "p01", ["b2"]),
   ("STY-S03", some "p02", ["b2"])]
-- Two fresh readers give the same finding: the record of each finding has the flag.
#guard ((readBy [reading "b1" [1], reading "b2" [1, 2]]).entries.map (·.finding.flags)) =
  [["corroborated"], ["corroborated"], []]
-- The lines of the two findings at the same words are different lines: each names its
-- reader.
#guard ((readBy [reading "b1" [1], reading "b2" [1, 2]]).lines.filter (·.startsWith "F-")).map
    (fun line => (line.splitOn "Question answered at once (a rhetorical question).").getLast?) =
  [some " Readers: b1. Flags: corroborated.", some " Readers: b2. Flags: corroborated.",
   some " Readers: b2."]

/-- A lexicon with one member that has a part of speech. -/
def withTag : Lexicon := { classes := [("stock", [.tagged "leverage" "VERB"])] }

-- A member with a part of speech does not apply in a paragraph with no annotation in force.
#guard (annotated [] withTag).inactiveEntries = 1
#guard (annotated [] withTag).inactiveLines =
  ["1 lexicon entry with a part of speech did not apply: it needs the layer syntax."]
#guard (annotated [("s1", [2])] withTag).inactiveEntries = 1
#guard (annotated [("s1", [2])] withTag).inactiveLines =
  ["1 lexicon entry with a part of speech did not apply in p01: it needs the layer syntax."]
#guard (annotated [("s1", [1, 2])] withTag).inactiveEntries = 0
#guard (annotated [("s1", [1, 2])] withTag).inactiveLines = []
#guard ((Json.mkObj (annotated [("s1", [1, 2])] withTag).fields).getObjVal?
    "inactive_entries").toOption.map (·.compress) = some "0"

-- The lines of a report about the annotations in force and about the paragraphs with none.
#guard (annotated []).inForceLines = [] && (annotated [("s1", [1, 2])]).gapLines = []
#guard (annotated [("s1", [1, 2])]).inForceLines = ["Syntax in force: s1 for p01, p02."]
#guard (annotated [("s1", [2])]).inForceLines ++ (annotated [("s1", [2])]).gapLines =
  ["Syntax in force: s1 for p02.", "No syntax annotation is in force for p01."]
#guard byReader [(⟨1⟩, "s2"), (⟨2⟩, "s1"), (⟨3⟩, "s2")] = "s1 for p02; s2 for p01, p03"

-- The fields of a response name the annotation in force for each paragraph.
#guard ((Json.mkObj (annotated [("s1", [1]), ("parser", [2])]).fields).getObjVal? "in_force").toOption.map
    (·.compress) =
  some "[{\"para\":\"p01\",\"reader\":\"s1\"},{\"para\":\"p02\",\"reader\":\"parser\"}]"
#guard ((Json.mkObj (annotated []).fields).getObjVal? "in_force").toOption.map (·.compress) =
  some "[]"

/-! ## The lines of text -/

#guard (run "a x b").lines =
  ["Style: 1 finding from 1 rule.",
   "F-0001 STY-W02 error p01 [1, 2) \"x\": Stock vocabulary (class stock).",
   "Not run, because the layer syntax is absent: STY-S10."]
#guard (run "a b" (rules := [Pack.styW02])).lines = ["Style: 0 findings from 1 rule."]

/-- The log after a first run on the text `a x b x`, where the first finding was waived. -/
def waived : Log :=
  { findings := (run "a x b x").entries.map fun entry =>
      (entry.id, entry.finding.key (run "a x b x").doc.blocks)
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
#guard (run "a").inactiveLines = [] && (run "a").inactiveEntries = 0
#guard ({ packs := [{ name := "test", rules := [Pack.styW02] }], settings := [], log := Log.empty,
          doc := Doc.of (segment "a b".toList)
            { classes := [("stock", [.tagged "leverage" "VERB", .tagged "harness" "VERB"])] }
        } : StyleRun).lines.getLast? =
  some "2 lexicon entries with a part of speech did not apply: they need the layer syntax."

-- A finding with no place has no place in its line.
#guard findingLine [] { finding := { check := "SRC-NFC", severity := .note, place := none,
                                     message := "Text." },
                        id := 7, status := .open, blame := .open, isNew := true } =
  "F-0007 SRC-NFC note: Text."

/-- A finding of the log that rests on the layers of the readers `readers`, with the flags
`flags` and the status `status`, as a line of text. -/
def lineBy (readers flags : List String) (status : Status := .open) : String :=
  findingLine [] { finding := { check := "STY-S03", severity := .error, place := none,
                                message := "Text.", readers, flags },
                   id := 2, status, blame := .open, isNew := false }

-- The line of a finding names the readers on whose layers the finding rests, and its flags,
-- so that each verdict names its reading. The status is last.
#guard lineBy ["b1"] [] = "F-0002 STY-S03 error: Text. Readers: b1."
#guard lineBy ["b1", "s1"] ["corroborated"] =
  "F-0002 STY-S03 error: Text. Readers: b1, s1. Flags: corroborated."
#guard lineBy [] ["analysis-dependent", "not-independent"] .waived =
  "F-0002 STY-S03 error: Text. Flags: analysis-dependent, not-independent. [waived]"
#guard lineBy [] [] = "F-0002 STY-S03 error: Text."
-- The text of a finding with no id does not name them: a subcommand that rejects the layer
-- of a reader gives the errors of this one layer.
#guard findingText [] { check := "READ-WF-ID", severity := .error, place := none,
                        message := "Text.", readers := ["b1"] } = "READ-WF-ID error: Text."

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

/-! ## One computation of the current findings -/

-- A subcommand computes the current findings one time. The text and the fields of its
-- response for these findings are the text and the fields of the style check.
#guard (fun (check : StyleRun) =>
    let found := check.current
    (check.response found).1 == check.lines &&
    (Json.mkObj (check.response found).2).compress == (Json.mkObj check.fields).compress &&
    (check.entriesOf found).map (·.id) == check.entries.map (·.id) &&
    found.length == 2) (run "a x" (rules := [whole, Pack.styW02]))

/-! ## Packs -/

/-- A style check of the text `a x` with the packs `packs`. -/
def chosen (packs : List Pack) : StyleRun :=
  { packs, settings := [], log := Log.empty
    doc := Doc.of (segment "a x".toList) { classes := [("stock", ["x"])] } }

/-- A pack with stock vocabulary and a pack with the rule that needs syntax. -/
def two : List Pack :=
  [{ name := "one", rules := [Pack.styW02] }, { name := "two", rules := [needsSyntax] }]

#guard (chosen two).rules.map (·.id) = ["STY-W02", "STY-S10"]
-- The response names the packs, and each rule has the name of its pack.
#guard ((Json.mkObj (chosen two).fields).getObjVal? "packs").toOption.map (·.compress) =
  some "[\"one\",\"two\"]"
#guard ((Json.mkObj (chosen two).fields).getObjVal? "rules" >>= (·.getArr?)).toOption.map
    (·.toList.map fun rule => (rule.getObjValAs? String "pack").toOption) =
  some [some "one", some "two"]
#guard (chosen two).lines =
  ["Style: 1 finding from 1 rule.",
   "F-0001 STY-W02 error p01 [1, 2) \"x\": Stock vocabulary (class stock).",
   "Not run, because the layer syntax is absent: STY-S10."]
-- With no pack, no rule runs.
#guard (chosen []).lines = ["Style: 0 findings from 0 rules."]

deriving instance DecidableEq for Except

/-- The packs that a request with the fields `fields` names, or the message of its rejection. -/
def packsOf (fields : String) : Except String (List String) :=
  let decoded : Decoded (List Pack) := do
    (← (Cursor.top ((Json.parse ("{" ++ fields ++ "}")).toOption.getD .null)).object ["packs"]).packs
  (decoded.map fun packs => packs.map (·.name)).mapError (·.message)

/-- The names of the packs, for the text of a rejection. -/
def packNames : String :=
  "\"tropes\", \"clarity\", \"format\", \"estimative\" or \"scholarly\""

-- A request with no field `packs` names each pack.
#guard packsOf "" = .ok ["tropes", "clarity", "format", "estimative", "scholarly"]
#guard packsOf "\"packs\": null" = packsOf ""
-- The packs are in the order of the catalogue, not in the order of the request.
#guard packsOf "\"packs\": [\"format\", \"tropes\"]" = .ok ["tropes", "format"]
#guard packsOf "\"packs\": [\"scholarly\"]" = .ok ["scholarly"]
#guard packsOf "\"packs\": [\"style\"]" = .error ("The field \"packs[0]\" must be " ++ packNames ++ ".")
#guard packsOf "\"packs\": [\"format\", \"tropes\", \"format\"]" =
  .error "The field \"packs[2]\" repeats the pack \"format\"."
#guard packsOf "\"packs\": []" = .error "The field \"packs\" must name one pack at least."
#guard packsOf "\"packs\": \"format\"" = .error "The field \"packs\" must be a list."
#guard packsOf "\"packs\": [7]" = .error "The field \"packs[0]\" must be a string."

/-! ## Registered source texts -/

/-- The source texts that a request with the fields `fields` holds: the key and the number
of words of each one. Or the message of its rejection. -/
def sourcesOf (fields : String) : Except String (List (String × Nat)) :=
  let decoded : Decoded (List SourceText) := do
    (← (Cursor.top ((Json.parse ("{" ++ fields ++ "}")).toOption.getD .null)).object
      ["sources"]).sources
  (decoded.map fun texts => texts.map fun text => (text.key, text.words.length)).mapError
    (·.message)

-- A request with no field `sources` has no source text.
#guard sourcesOf "" = .ok [] && sourcesOf "\"sources\": null" = .ok [] &&
  sourcesOf "\"sources\": {}" = .ok []
-- The field has the text of each source by its citation key, and the texts are in the
-- order of the keys. A text is cut into words: a punctuation mark is no word of it.
#guard sourcesOf "\"sources\": {\"smith2020\": \"It is robust.\", \"lee:2019.a\": \"\"}" =
  .ok [("lee:2019.a", 0), ("smith2020", 3)]
-- A key is a citation key, and a text is a string.
#guard sourcesOf "\"sources\": {\"Smith (2020)\": \"It is robust.\"}" =
  .error ("The field \"sources\" has the key \"Smith (2020)\". A key is the citation key of " ++
          "a source, such as \"smith2020\".")
#guard sourcesOf "\"sources\": {\"smith2020\": 7}" =
  .error "The field \"sources.smith2020\" must be a string."
#guard sourcesOf "\"sources\": [\"It is robust.\"]" =
  .error "The field \"sources\" must be an object: for the citation key of a source, its text."
-- A rule that needs the layer of the source texts does not run without one, and the lines
-- of a result say so.
#guard ((chosen [Pack.scholarly]).stateOf Pack.styQ02) = .notRun .sources
#guard (chosen [Pack.scholarly]).lines.contains
  "Not run, because the layer sources is absent: STY-Q02."
#guard ({ chosen [Pack.scholarly] with
    doc := { (chosen [Pack.scholarly]).doc with
             sources := [SourceText.of "smith2020" "It is robust.".toList] } }.stateOf
  Pack.styQ02) = .ran [.syntax]

/-! ## Findings about the source -/

/-- A style check of the text `a x` with a finding about the document and two findings about
the source. -/
def withSource : StyleRun :=
  { run "a x" (rules := [whole, Pack.styW02]) with
    source := sourceFindings "---\n\n| a |".toList (layout "---\n\n| a |".toList) }

-- The findings in words are first, then the findings about the source, then the findings of
-- the rules about the document. The first lines count the two kinds of findings.
#guard withSource.entries.map (fun entry => (entry.id, entry.finding.check)) =
  [(1, "STY-W02"), (2, "SRC-UNSUPPORTED"), (3, "SRC-UNSUPPORTED"), (4, "STY-C07")]
#guard withSource.lines.take 2 = ["Source: 2 findings.", "Style: 2 findings from 2 rules."]
#guard withSource.lines[3]? = some ("F-0002 SRC-UNSUPPORTED warn: The source has a thematic " ++
  "break or a setext heading at the bytes 0 to 3: \"---\". The checks do not read it.")
-- With no finding about the source, there is no line for the source.
#guard (run "a x" (rules := [Pack.styW02])).lines.head? = some "Style: 1 finding from 1 rule."

/-! ## Waivers in the source -/

/-- A style check of three paragraphs with one word `x` each. The source waives the rule
`STY-W02` for the second paragraph and for the third paragraph, and a rule that is not in the
pack for the first paragraph. -/
def waivedRun : StyleRun :=
  (run "a x\n\nb x\n\nc x" (rules := [Pack.styW02, needsSyntax])).waiving
    [{ rule := "STY-W02", reason := "a reason", target := ⟨2⟩ },
     { rule := "STY-F01", reason := "another pack", target := ⟨1⟩ },
     { rule := "STY-S10", reason := "the rule does not run", target := ⟨1⟩ },
     { rule := "STY-W02", reason := "one more", target := ⟨3⟩ },
     { rule := "STY-W02", reason := "a second comment", target := ⟨2⟩ }]

-- The rule leaves out its hits in the blocks of the waivers: they are no findings.
#guard waivedRun.entries.map (fun entry => (entry.id, entry.finding.place.map (·.para.toString))) =
  [(1, some "p01")]
-- The text names each rule of the packs that the source waives, with its blocks.
#guard waivedRun.lines =
  ["Style: 1 finding from 1 rule.",
   "F-0001 STY-W02 error p01 [1, 2) \"x\": Stock vocabulary (class stock).",
   "Not run, because the layer syntax is absent: STY-S10.",
   "Waived in the source: STY-W02 in p02, STY-W02 in p03, STY-S10 in p01."]
#guard waivedRun.waivedFor "STY-W02" = [⟨2⟩, ⟨3⟩] && waivedRun.waivedFor "STY-W08" = []
-- A rule names the blocks for which the source waives it.
#guard (waivedRun.ruleJson "test" Pack.styW02).compress =
  "{\"id\":\"STY-W02\",\"pack\":\"test\",\"severity\":\"ban\",\"status\":\"run\"," ++
  "\"title\":\"Stock vocabulary\",\"waived\":[\"p02\",\"p03\"]}"
#guard (waivedRun.ruleJson "test" needsSyntax).compress =
  "{\"id\":\"STY-S10\",\"needs\":\"syntax\",\"pack\":\"test\",\"severity\":\"warn\"," ++
  "\"status\":\"not-run\",\"title\":\"Agentless passives\",\"waived\":[\"p01\"]}"
-- With no waiver, there is no line.
#guard (run "a x").waiverLines = []

/-! ## The findings of some paragraphs -/

/-- A style check of three paragraphs with one, no and two words `x`, and a finding about
the document. The response lists the findings of the paragraphs `only`. -/
def partly (only : Option (List ParaId)) : StyleRun :=
  { run "a x\n\nb\n\nx x" (rules := [whole, Pack.styW02]) with only }

/-- The ids of the findings in the field `name` of the fields of a response. -/
def idsIn (run : StyleRun) (name : String) : List String :=
  (((Json.mkObj run.fields).getObjVal? name >>= (·.getArr?)).toOption.getD #[]).toList.filterMap
    fun finding => (finding.getObjValAs? String "id").toOption

-- With no choice, the response lists each finding.
#guard idsIn (partly none) "findings" = ["F-0001", "F-0002", "F-0003", "F-0004"]
-- With a choice, the response lists the findings in these paragraphs, and not the finding
-- about the document. The log still gets each new finding.
#guard idsIn (partly (some [⟨3⟩])) "findings" = ["F-0002", "F-0003"]
#guard idsIn (partly (some [⟨3⟩])) "append" = ["F-0001", "F-0002", "F-0003", "F-0004"]
#guard ((Json.mkObj (partly (some [⟨3⟩])).fields).getObjValAs? Nat "findings_total").toOption = some 2
#guard (partly (some [⟨3⟩, ⟨1⟩])).lines =
  ["Style: 3 findings in p01, p03 from 2 rules.",
   "F-0001 STY-W02 error p01 [1, 2) \"x\": Stock vocabulary (class stock).",
   "F-0002 STY-W02 error p03 [0, 1) \"x\": Stock vocabulary (class stock).",
   "F-0003 STY-W02 error p03 [1, 2) \"x\": Stock vocabulary (class stock)."]
#guard (partly (some [⟨2⟩])).lines = ["Style: 0 findings in p02 from 2 rules."]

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
