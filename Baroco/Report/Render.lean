import Baroco.Counted
import Baroco.Lexicon.Audit
import Baroco.Read.Comparison
import Baroco.State.Check
import Baroco.Validity.Text
import Baroco.Wire.Oblig
import Baroco.Wire.Style

/-!
# Reports

A report gives every current finding of a version of a document, in text
order: for each paragraph its findings, then the findings about the document
as a whole. The closing sections say which checks ran and which did not, name
the syntax annotations and their states, count the obligations and the places
where a narrow trigger raised none, give the numbers of each reading and the
record of each reader, and list the waivers, the lexicon overrides, the
registers of the words and the words that the lexicon audit asks about, so
that a reader sees what the report does not cover.

The findings of the readings (tier T2) are among the findings of the report.
A reading reads the paragraphs in which it has a unit or an answer, and its
numbers are those of the obligations of these paragraphs.

A pack is certified for a document if its rules could flag each word that
they ask about. In this build, the pack `clarity` is the pack whose rules
read classes that the audit asks about. It is certified if each paragraph
with a word has a syntax annotation in force, and each verb and each noun
that the audit asks about has a decision.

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
  /-- The stored syntax annotations of the version: the name of the reader, the paragraph, and
  the answer to "is the annotation current?", in the order of the readers and then of the
  paragraphs. -/
  annotations : List (String × ParaId × Bool) := []
  /-- The obligations of the document. -/
  asked : Oblig.Asked := Oblig.asked run.doc
  /-- The readings of the version, in the order of the names of their readers: the current
  part of each stored reading, and the paragraphs that are stale for it. -/
  readings : List (Read.Reading × List ParaId) := []
  /-- The intent sheet of the version, if it has one: the current part of the stored sheet,
  and the paragraphs that are stale for it. -/
  sheet : Option (Read.Intent × List ParaId) := none
  /-- The comparisons of the version: the intent sheet with each reading, and each two
  readings. -/
  comparisons : List Read.Comparison := []
  /-- Tier T3: the name of the profile of the request, and what the tier knows of each
  well-formed reading. A request with no profile has no result of the tier. -/
  coherence : Option (String × List State.Coherence) := none
  /-- Tier T4: what the tier knows of each well-formed reading, with the runs of proof files
  that the request has. -/
  validity : List Validity.Known := []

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
for a rule that did not run leaves out no hit. The hits of a rule that a reading refines are
those of the document as each reader reads it, each one time. -/
def sourceWaivers (report : Content) : List (SourceWaiver × Nat) :=
  let run := report.run
  let found := (run.ran.filter fun rule => run.waivers.any (·.rule == rule.id)).map fun rule =>
    (rule.id, (rule.foundWith run.doc run.readings).map (·.para))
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

/-- The stale annotations: each is a paragraph and the name of a reader. No check reads a
stale annotation. -/
def stale (report : Content) : List (ParaId × String) :=
  report.annotations.filterMap fun (reader, para, isCurrent) =>
    if isCurrent then none else some (para, reader)

/-- The current annotations that are not in force: another reader has the annotation in force
for the paragraph. Each is a paragraph and the name of a reader. -/
def notInForce (report : Content) : List (ParaId × String) :=
  report.run.layer.filterMap fun current =>
    let pair := (current.block.id, current.reader)
    if report.run.inForce.contains pair then none else some pair

/-- The lines about the syntax layer: the annotations in force, the current annotations
that are not in force, the stale annotations, and the paragraphs with a word that have no
annotation in force. -/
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

/-- The obligations of the document, and the silent places of its narrow triggers. -/
def raised (report : Content) : Oblig.Raised := report.asked.raised

/-- The paragraphs that a reading reads, as text: `each paragraph` if it reads each paragraph
with a word, the ids in text order, or `no paragraph`. -/
def scopeText (report : Content) (reading : Read.Reading) : String :=
  let scope := reading.scope
  let read := (report.blocks.filter fun block => scope.contains block.id).map (·.id.toString)
  if read.isEmpty then "no paragraph"
  else if read.length == (report.blocks.filter (!·.words.isEmpty)).length then "each paragraph"
  else ", ".intercalate read

/-- The numbers of a reading for the obligations of the paragraphs that it reads. -/
def tally (report : Content) (reading : Read.Reading) : List Oblig.Tally :=
  Oblig.tally (Oblig.inScope reading report.asked.obligations) reading

/-- The paragraphs that are stale for a reading, each with the name of the reader. -/
def staleReadings (report : Content) : List (ParaId × String) :=
  report.readings.flatMap fun (reading, stale) => stale.map (·, reading.reader.id)

/-- The names of the readers with a syntax annotation and no reading, in the order of the
names. -/
def annotators (report : Content) : List String :=
  sortBy (· < ·) <|
    ((report.annotations.map (·.1)).eraseDups).filter fun name =>
      !report.readings.any (·.1.reader.id == name)

/-- The rows of the annotation in force for a paragraph, if the paragraph has one. -/
private def rowsOf (report : Content) (para : ParaId) : Option (List Syntax.Row) :=
  (report.run.doc.paras.find? (·.block.id == para)).bind fun found => found.parse.map (·.rows)

/-- The verbs of the document with no decision on the class `animate`. -/
def verbs (report : Content) : List Undecided :=
  undecidedVerbs report.run.doc.lexicon report.blocks report.rowsOf

/-- The nouns of the document that look like nominalisations, with no decision on the class
`nominal`. -/
def nouns (report : Content) : List Undecided :=
  undecidedNouns report.run.doc.lexicon report.blocks report.rowsOf

/-- The reasons why the pack `clarity` is not certified for the document: a list of the audit
is not empty, or a paragraph with a word has no annotation in force. -/
def uncertified (report : Content) : List String :=
  let run := report.run
  let gaps := run.gaps.map (·.toString)
  (if report.verbs.isEmpty && report.nouns.isEmpty then []
   else ["the lists of the audit are not empty"]) ++
  (if run.inForce.isEmpty then ["no paragraph has a syntax annotation in force"]
   else if gaps.isEmpty then []
   else [s!"{", ".intercalate gaps} {if gaps.length == 1 then "has" else "have"} no syntax " ++
         "annotation in force"])

/-- The packs that are certified for the document. -/
def certified (report : Content) : List String :=
  if report.uncertified.isEmpty then ["clarity"] else []

end Content

/-- The numbers of a reading, as text: the obligations, those with no answer by kind, and the
reasons for no answer with the number of obligations of their kind. -/
def tallyText (numbers : List Oblig.Tally) : String :=
  let total := (numbers.map (·.total)).sum
  let reasons := numbers.filter (·.na != 0)
  let rates := reasons.map fun item => s!"{item.kind.name} {item.na} of {item.total}"
  s!"Obligations: {total}; open: " ++
  s!"{withKinds (numbers.map fun item => (item.kind, item.unanswered))}; reasons for no " ++
  s!"answer: {(reasons.map (·.na)).sum}" ++
  (if reasons.isEmpty then "." else s!" ({", ".intercalate rates}).")

/-- The lines about tier T2: the readers of the readings, the paragraphs that are stale for
a reading, and the paragraphs that no well-formed reading reads. -/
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

/-- The lines about tier T3: the profile and the readers of the readings that the tier
reads, and the paragraphs that an open obligation blocks. A request with no profile has no
check of the tier. -/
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

/-- The lines about tier T4: the readers of the readings with forms, what the tier knows of
each of these readings, the paragraphs that an open obligation blocks, and what to do if an
answer waits for the run of a proof file. The tier runs no proof file for a report. -/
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

/-- The lines of the section about the readers: the record of each reader with a reading,
and the name of each reader with a syntax annotation and no reading. -/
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

/-- The list item for a finding. A finding that rests on the layers of readers names them, so
that each verdict names its reading. A finding with flags names them too. -/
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
    ["- Tier T5: not in this build.",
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
