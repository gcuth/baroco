import Baroco.Wire.Style

/-!
# Reports

A report gives every current finding of a version of a document, in text
order: for each paragraph its findings, then the findings about the document
as a whole. The closing sections say which checks ran and which did not, and
list the waivers, the lexicon overrides and the registers of the words, so
that a reader sees what the report does not cover.

The Markdown form is plain: no emphasis, one list item for each finding.
-/

namespace Baroco.Report

open Baroco.Source
open Baroco.Style
open Baroco.Wire

/-- The content of a report. -/
structure Content where
  /-- The handle of the version. -/
  doc : String
  /-- The version of the executable. -/
  version : String
  /-- The SHA-256 of the source. -/
  sha : String
  /-- The blocks of the version. -/
  blocks : List Block
  /-- Every current finding, in text order, with its id and its state. -/
  entries : List Entry
  /-- The lowest severity that the report shows. -/
  floor : Severity
  /-- The style check: the rules, the settings, the document and the findings log. -/
  run : StyleRun

namespace Content

/-- The findings that the report shows: those at the lowest severity or above. -/
def shown (report : Content) : List Entry :=
  report.entries.filter (·.finding.severity.rank ≥ report.floor.rank)

/-- The number of findings that the report does not show. -/
def hidden (report : Content) : Nat := report.entries.length - report.shown.length

/-- The shown findings of one paragraph. -/
def inPara (report : Content) (para : ParaId) : List Entry :=
  report.shown.filter (·.finding.place.any (·.para == para))

/-- The shown findings about the document as a whole. -/
def aboutDocument (report : Content) : List Entry :=
  report.shown.filter (·.finding.place.isNone)

/-- The number of shown findings with a severity. -/
def count (report : Content) (severity : Severity) : Nat :=
  (report.shown.filter (·.finding.severity == severity)).length

/-- The number of shown findings with no decision. -/
def stillOpen (report : Content) : Nat := (report.shown.filter (·.status == .open)).length

/-- The reason of the last decision about a finding. -/
def reasonOf (report : Content) (finding : Nat) : String :=
  ((report.run.log.dispositions.filter (·.finding == finding)).getLast?.map (·.reason)).getD ""

/-- The findings that are waived, each with the reason. Every waived finding is listed, also
one that the report does not show. -/
def waivers (report : Content) : List (Entry × String) :=
  (report.entries.filter (·.status == .waived)).map fun entry =>
    (entry, report.reasonOf entry.id)

/-- The waivers in the source, each with the number of hits that it leaves out. A waiver
for a rule that did not run leaves out no hit. -/
def sourceWaivers (report : Content) : List (SourceWaiver × Nat) :=
  let run := report.run
  let found := (run.ran.filter fun rule => run.waivers.any (·.rule == rule.id)).map fun rule =>
    (rule.id, (rule.found run.doc).map (·.para))
  run.waivers.map fun waiver =>
    (waiver, ((found.lookup waiver.rule).getD []).count waiver.target)

/-- The words of the document that have a register in the lexicon, in the order of their
first places: the key of the word, its register, and the reader who decided it if the
decision has the name of a reader. -/
def registers (report : Content) : List (String × Register × Option String) :=
  let lexicon := report.run.doc.lexicon
  let keys := (report.blocks.flatMap fun block => block.words.map (·.key)).eraseDups
  keys.filterMap fun key =>
    (lexicon.register.lookup key).map fun register => (key, register, lexicon.decided.lookup key)

/-- The number of words of the document. A punctuation mark is not a word here. -/
def words (report : Content) : Nat :=
  (report.blocks.map fun block => wordCount block.words).sum

end Content

/-- A number and a noun, such as `1 finding` or `3 findings`. -/
private def counted (count : Nat) (noun : String) : String :=
  s!"{count} {noun}{if count == 1 then "" else "s"}"

/-- The list item for a finding. -/
private def item (blocks : List Block) (entry : Entry) : String :=
  let finding := entry.finding
  let place := match finding.place with
    | some place =>
      s!", words [{place.span.start}, {place.span.stop})" ++
      ((quote blocks place).map fun text => s!" \"{text}\"").getD ""
    | none => ""
  let repairs := if finding.repairs.isEmpty then "" else
    s!" Repair: {" ".intercalate finding.repairs}"
  let decided := if entry.status == .open then "" else s!" Status: {entry.status}."
  s!"- {findingId entry.id} {finding.check} {finding.severity}{place}. " ++
  s!"{finding.message}{repairs}{decided}"

/-- The Markdown text of a report. -/
def renderMarkdown (report : Content) : String :=
  let paragraphs := report.blocks.flatMap fun block =>
    match report.inPara block.id with
    | [] => []
    | entries => [s!"## {block.id}", ""] ++ entries.map (item report.blocks) ++ [""]
  let document := match report.aboutDocument with
    | [] => ["No finding is about the document as a whole."]
    | entries => entries.map (item report.blocks)
  let checks := report.run.rules.map fun rule =>
    s!"- {rule.id} ({rule.title}): " ++ match report.run.stateOf rule with
      | .off => "off."
      | .notRun layer => s!"not run. It needs the layer {needsName layer}."
      | .ran [] => "run."
      | .ran without => s!"run without the {layersText without}."
  let byTool := report.waivers.map fun (entry, reason) => s!"- {findingId entry.id}: {reason}"
  let inSource := report.sourceWaivers.map fun (waiver, hits) =>
    s!"- {waiver.rule} in {waiver.target} (comment in the source, {hits} " ++
    s!"hit{if hits == 1 then "" else "s"} left out): {waiver.reason}"
  let waivers := if byTool.isEmpty && inSource.isEmpty then ["None."] else byTool ++ inSource
  let overrides := match report.run.doc.lexicon.drops with
    | [] => ["None."]
    | drops => drops.map fun (name, member) =>
        s!"- The class {name} does not have \"{member.text}\": a lexicon document drops it."
  let registers := match report.registers with
    | [] => ["None."]
    | decided => decided.map fun (word, register, reader) =>
        s!"- {word}: {register.toString}, " ++
        ((reader.map fun name => s!"decided by {name}").getD "in a lexicon file")
  let hidden := if report.hidden == 0 then [] else
    [s!"Not shown: {counted report.hidden "finding"} below the severity {report.floor}.", ""]
  "\n".intercalate <|
    [s!"# Report for {report.doc}",
     "",
     s!"baroco {report.version}. Source SHA-256 {report.sha}. " ++
     s!"{counted report.blocks.length "paragraph"}, {counted report.words "word"}.",
     "",
     s!"Findings: {report.shown.length} ({report.count .error} error, {report.count .warn} warn, " ++
     s!"{report.count .note} note). Open: {report.stillOpen}.",
     ""] ++ hidden ++ paragraphs ++
    ["## Document", ""] ++ document ++
    ["", "## Checks", ""] ++ checks ++
    (report.run.emptyPackLines ++ inactiveLines report.run.doc.lexicon).map ("- " ++ ·) ++
    ["- Tiers T1 to T5: not in this build.",
     "",
     "## Waivers",
     ""] ++ waivers ++
    ["", "## Lexicon overrides", ""] ++ overrides ++
    ["", "## Registers", ""] ++ registers ++ [""]

end Baroco.Report
