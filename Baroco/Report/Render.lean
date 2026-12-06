import Baroco.Counted
import Baroco.Lexicon.Audit
import Baroco.Read.Comparison
import Baroco.State.Check
import Baroco.Style.Audit
import Baroco.Validity.Text
import Baroco.Wire.Oblig
import Baroco.Wire.Style

/-!
# Reports

A report lists every current finding of a version of a document, in text
order: each paragraph's findings, then the findings about the document as a
whole. The closing sections exist so that a reader sees what the report does
not cover. They say which checks ran and which did not; name the syntax
annotations and their states; count the obligations and the places where a
narrow trigger raised none; give each reading's counts and each reader's
record; and list the waivers, the lexicon overrides, the registers of words
and the words that the lexicon audit asks about.

The findings of the readings (tier T2) are among the report's findings. A
reading reads the paragraphs where it has a unit or an answer, and its counts
cover only the obligations of those paragraphs.

A pack is certified for a document if its rules could flag every word they
ask about. The pack `clarity` is the one whose rules read classes that the
audit asks about. It is certified if every paragraph with a word has a syntax
annotation in force, and every verb and noun that the audit asks about has a
decision.

The Markdown form is plain: no emphasis, one list item per finding.
-/

namespace Baroco.Report

open Baroco.Source
open Baroco.Style
open Baroco.Wire

/-- Content of a report. -/
structure Content where
  /-- Handle of the version. -/
  doc : String
  /-- Version of the executable. -/
  version : String
  /-- SHA-256 of the source. -/
  sha : String
  /-- The blocks of the version. -/
  blocks : List Block
  /-- Every current finding, in text order, with its id and state. -/
  entries : List Entry
  /-- Lowest severity that the report shows. -/
  floor : Severity
  /-- The style check: the rules, the settings, the document and the findings log. -/
  run : StyleRun
  /-- Stored syntax annotations of the version: the reader's name, the paragraph, and whether
  the annotation is current, ordered by reader and then by paragraph. -/
  annotations : List (String × ParaId × Bool) := []
  /-- Obligations of the document. -/
  asked : Oblig.Asked := Oblig.asked run.doc
  /-- Readings of the version, ordered by reader name: the current part of every stored
  reading, and the paragraphs that are stale for it. -/
  readings : List (Read.Reading × List ParaId) := []
  /-- The version's intent sheet, if any: the current part of the stored sheet, and the
  paragraphs that are stale for it. -/
  sheet : Option (Read.Intent × List ParaId) := none
  /-- Comparisons of the version: the intent sheet with every reading, and every pair of
  readings. -/
  comparisons : List Read.Comparison := []
  /-- Tier T3: the name of the request's profile, and what the tier knows of every
  well-formed reading. A request with no profile has no tier T3 result. -/
  coherence : Option (String × List State.Coherence) := none
  /-- Tier T4: what the tier knows of every well-formed reading, with the proof-file runs that
  the request carries. -/
  validity : List Validity.Known := []

namespace Content

/-- Findings that the report shows: those at or above the lowest severity. -/
def shown (report : Content) : List Entry :=
  report.entries.filter (·.finding.severity.rank ≥ report.floor.rank)

/-- Number of findings that the report does not show. -/
def hidden (report : Content) : Nat := report.entries.length - report.shown.length

/-- Shown findings of one paragraph. -/
def inPara (report : Content) (para : ParaId) : List Entry :=
  report.shown.filter (·.finding.place.any (·.para == para))

/-- Shown findings about the document as a whole. -/
def aboutDocument (report : Content) : List Entry :=
  report.shown.filter (·.finding.place.isNone)

/-- Number of shown findings with a given severity. -/
def count (report : Content) (severity : Severity) : Nat :=
  (report.shown.filter (·.finding.severity == severity)).length

/-- Number of shown findings with no decision. -/
def stillOpen (report : Content) : Nat := (report.shown.filter (·.status == .open)).length

/-- Reason given in the last decision about a finding. -/
def reasonOf (report : Content) (finding : Nat) : String :=
  ((report.run.log.dispositions.filter (·.finding == finding)).getLast?.map (·.reason)).getD ""

/-- Waived findings, each with its reason. Every waived finding is listed, even one that the
report does not show. -/
def waivers (report : Content) : List (Entry × String) :=
  (report.entries.filter (·.status == .waived)).map fun entry =>
    (entry, report.reasonOf entry.id)

/-- Waivers in the source, each with the number of hits it drops. A waiver for a rule that
did not run drops no hits. The hits of a rule that a reading refines are those of the
document as each reader reads it, each counted once. -/
def sourceWaivers (report : Content) : List (SourceWaiver × Nat) :=
  let run := report.run
  let found := (run.ran.filter fun rule => run.waivers.any (·.rule == rule.id)).map fun rule =>
    (rule.id, (rule.foundWith run.doc run.readings).map (·.para))
  run.waivers.map fun waiver =>
    (waiver, ((found.lookup waiver.rule).getD []).count waiver.target)

/-- Words of the document that have a register in the lexicon, in order of first occurrence:
the word's key, its register, and the reader who decided it if the decision names one. -/
def registers (report : Content) : List (String × Register × Option String) :=
  let lexicon := report.run.doc.lexicon
  let keys := (report.blocks.flatMap fun block => block.words.map (·.key)).eraseDups
  keys.filterMap fun key =>
    (lexicon.register.lookup key).map fun register => (key, register, lexicon.decided.lookup key)

/-- Number of words in the document, not counting punctuation marks. -/
def words (report : Content) : Nat :=
  (report.blocks.map fun block => wordCount block.words).sum

/-- Stale annotations, each as a paragraph and a reader's name. No check reads a stale
annotation. -/
def stale (report : Content) : List (ParaId × String) :=
  report.annotations.filterMap fun (reader, para, isCurrent) =>
    if isCurrent then none else some (para, reader)

/-- Current annotations that are not in force, because another reader's annotation is in
force for the paragraph. Each is a paragraph and a reader's name. -/
def notInForce (report : Content) : List (ParaId × String) :=
  report.run.layer.filterMap fun current =>
    let pair := (current.block.id, current.reader)
    if report.run.inForce.contains pair then none else some pair

/-- Lines about the syntax layer: the annotations in force, current annotations not in force,
stale annotations, and paragraphs with a word but no annotation in force. -/
def syntaxLines (report : Content) : List String :=
  let stale := match report.stale with
    | [] => []
    | pairs =>
      [s!"Stale syntax annotations: {byReader pairs}. No check reads a stale annotation."]
  if report.run.inForce.isEmpty then "No syntax annotation is in force." :: stale
  else
    report.run.inForceLines ++
    (match report.notInForce with
     | [] => []
     | pairs => [s!"Current syntax annotations that are not in force: {byReader pairs}."]) ++
    stale ++ report.run.gapLines

/-- Obligations of the document, and the silent places of its narrow triggers. -/
def raised (report : Content) : Oblig.Raised := report.asked.raised

/-- Paragraphs that a reading reads, as text: `each paragraph` if it reads every paragraph
with a word, otherwise their ids in text order, or `no paragraph`. -/
def scopeText (report : Content) (reading : Read.Reading) : String :=
  let scope := reading.scope
  let read := (report.blocks.filter fun block => scope.contains block.id).map (·.id.toString)
  if read.isEmpty then "no paragraph"
  else if read.length == (report.blocks.filter (!·.words.isEmpty)).length then "each paragraph"
  else ", ".intercalate read

/-- A reading's counts for the obligations of the paragraphs it reads. -/
def tally (report : Content) (reading : Read.Reading) : List Oblig.Tally :=
  Oblig.tally (Oblig.inScope reading report.asked.obligations) reading

/-- Paragraphs that are stale for a reading, each with the reader's name. -/
def staleReadings (report : Content) : List (ParaId × String) :=
  report.readings.flatMap fun (reading, stale) => stale.map (·, reading.reader.id)

/-- Names of the readers with a syntax annotation but no reading, sorted. -/
def annotators (report : Content) : List String :=
  sortBy (· < ·) <|
    ((report.annotations.map (·.1)).eraseDups).filter fun name =>
      !report.readings.any (·.1.reader.id == name)

/-- Verbs of the document with no decision on the class `animate`. -/
def verbs (report : Content) : List Undecided := (Style.clarityAudit report.run.doc).verbs

/-- Nouns of the document that look like nominalisations, with no decision on the class
`nominal`. -/
def nouns (report : Content) : List Undecided := (Style.clarityAudit report.run.doc).nouns

/-- Reasons why the pack `clarity` is not certified for the document: an audit list is not
empty, or a paragraph with a word has no annotation in force. -/
def uncertified (report : Content) : List String :=
  (Style.clarityAudit report.run.doc).reasons

/-- Packs certified for the document. -/
def certified (report : Content) : List String :=
  if report.uncertified.isEmpty then [Style.auditedPack] else []

end Content

/-- A reading's counts as text: the obligations, the open ones by kind, and the reasons for no
answer with the number of obligations of their kind. -/
def tallyText (numbers : List Oblig.Tally) : String :=
  let total := (numbers.map (·.total)).sum
  let reasons := numbers.filter (·.na != 0)
  let rates := reasons.map fun item => s!"{item.kind.name} {item.na} of {item.total}"
  s!"Obligations: {total}; open: " ++
  s!"{withKinds (numbers.map fun item => (item.kind, item.unanswered))}; reasons for no " ++
  s!"answer: {(reasons.map (·.na)).sum}" ++
  (if reasons.isEmpty then "." else s!" ({", ".intercalate rates}).")

/-- Lines about tier T2: the readers of the readings, the paragraphs that are stale for a
reading, and the paragraphs that no well-formed reading reads. -/
private def readingLines (report : Content) : List String :=
  if report.readings.isEmpty then ["Tier T2: no reading."]
  else
    [s!"Tier T2: the readings of {", ".intercalate (report.readings.map (·.1.reader.id))}."] ++
    (match report.staleReadings with
     | [] => []
     | pairs =>
       [s!"Stale paragraphs of readings: {byReader pairs}. No check reads the items of a " ++
        "stale paragraph."]) ++
    report.run.unreadLines

/-- Lines about tier T3: the profile, the readers whose readings the tier reads, and the
paragraphs that an open obligation blocks. A request with no profile runs no tier T3 check. -/
private def coherenceLines (report : Content) : List String :=
  match report.coherence with
  | none => ["Tier T3: not run. The request has no profile."]
  | some (profile, []) => [s!"Tier T3: the profile {profile}; no well-formed reading."]
  | some (profile, known) =>
    [s!"Tier T3: the profile {profile}; the readings of " ++
       s!"{", ".intercalate (known.map (·.reader))}."] ++
    (if known.all (·.blocked.isEmpty) then [] else
      [s!"Paragraphs that tier T3 does not read: " ++
       s!"{State.blockedText (known.map fun one => (one.reader, one.blocked))}. An obligation " ++
       "with no answer blocks the tier for its paragraph."])

/-- Lines about tier T4: the readers of the readings with forms, what the tier knows of each
of them, the paragraphs that an open obligation blocks, and what to do if an answer awaits a
proof-file run. The tier runs no proof file for a report. -/
private def validityLines (report : Content) : List String :=
  match report.validity.filter (·.formal) with
  | [] => ["Tier T4: not run. No well-formed reading has forms."]
  | known =>
    [s!"Tier T4: the readings of {", ".intercalate (known.map (·.reader))}."] ++
    (known.map fun one =>
      s!"Tier T4, the reading of {one.reader}. {" ".intercalate one.lines}") ++
    (if known.all (·.blocked.isEmpty) then [] else
      [s!"Paragraphs that tier T4 does not read: " ++
       s!"{State.blockedText (known.map fun one => (one.reader, one.blocked))}. An obligation " ++
       "with no answer blocks the tier for its paragraph."]) ++
    (if known.all (·.awaited.isEmpty) then [] else
      ["Tier T4 waits for the run of a proof file. Call check with the tier T4 for the " ++
       "reader: the server then runs Lean."])

/-- Lines of the readers section: the record of every reader with a reading, and the name of
every reader with a syntax annotation but no reading. -/
private def readerLines (report : Content) : List String :=
  let records := report.readings.map fun (reading, _) =>
    let reader := reading.reader
    let saw := if reader.saw.isEmpty then "nothing" else ", ".intercalate (reader.saw.map (·.name))
    (reader.id, s!"- {reader.id}: role {reader.role.name}, independence " ++
      s!"{reader.independence.name}; saw {saw}.")
  let others := report.annotators.map fun name =>
    (name, s!"- {name}: syntax annotations; the reader has no record.")
  match sortBy (fun first second => first.1 < second.1) (records ++ others) with
  | [] => ["None."]
  | lines => lines.map (·.2)

/-- List item for a finding. A finding that rests on readers' layers names them, so that every
verdict names its reading; a finding with flags names them too. -/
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
  s!"{finding.message}{finding.provenance}{repairs}{decided}"

/-- Markdown text of a report. -/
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
  let lexicon := report.run.doc.lexicon
  let overrides :=
    match (lexicon.drops.map fun (name, member) =>
        s!"- The class {name} does not have \"{member.text}\": a lexicon document drops it.") ++
      lexicon.added.map fun (name, member, reader) =>
        s!"- The class {name} has \"{member.text}\": the reader {reader} added it." with
    | [] => ["None."]
    | lines => lines
  let named (words : List Undecided) : String := ", ".intercalate (words.map (·.word))
  let audit :=
    if report.run.inForce.isEmpty then
      ["- The audit of the verbs and of the nouns needs the layer syntax: no paragraph has an " ++
       "annotation in force."]
    else
      [if report.verbs.isEmpty then "- Each verb has a decision on the class animate."
       else s!"- Verbs with no decision on the class animate: {named report.verbs}.",
       if report.nouns.isEmpty then
         "- Each noun that looks like a nominalisation has a decision on the class nominal."
       else
         "- Nouns that look like nominalisations, with no decision on the class nominal: " ++
         s!"{named report.nouns}."]
  let certification := match report.uncertified with
    | [] =>
      "- The pack clarity is certified for this document: each paragraph has a syntax " ++
      "annotation in force, and the lists of the audit are empty."
    | reasons =>
      s!"- The pack clarity is not certified for this document: {", and ".intercalate reasons}."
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
    (report.run.inactiveLines ++ report.syntaxLines ++ readingLines report ++
      [Read.sheetLine report.sheet] ++ coherenceLines report ++
      validityLines report).map ("- " ++ ·) ++
    ["- Tier T5: not in a report. Call certify for a certificate.",
     "",
     "## Obligations",
     "",
     s!"- {obligationsLine report.raised.obligations}",
     s!"- {silentLine report.raised.silentCounts}"] ++
    (report.readings.map fun (reading, _) =>
      s!"- Reading of {reading.reader.id}: {report.scopeText reading}. " ++
      tallyText (report.tally reading)) ++
    ["", "## Readers", ""] ++ readerLines report ++
    ["", "## Comparisons", ""] ++
    (if report.comparisons.isEmpty then ["None."]
     else report.comparisons.map fun comparison =>
       s!"- Comparison of {comparison.sidesText}: " ++
       s!"{comparison.agreementText Read.itemKinds}.") ++
    ["", "## Waivers", ""] ++ waivers ++
    ["", "## Lexicon overrides", ""] ++ overrides ++
    ["", "## Registers", ""] ++ registers ++
    ["", "## Lexicon audit", ""] ++ audit ++ [certification, ""]

end Baroco.Report
