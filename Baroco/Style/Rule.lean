import Baroco.Oblig.Gen
import Baroco.Read.Flag
import Baroco.Report.Finding

/-!
# Style rules

A style rule is a total function from a document to hits, plus its configuration: an id, a
title, the layers it needs, a severity and repairs. A hit points at the words that break the
rule.

Rules do not read code or mathematics, which are opaque spans with no words. Unless a rule
says otherwise, it also skips the inside of quotations and block quotations. An author can
waive a rule for one block of the source; the rule then drops its hits in that block.

A rule runs only when every layer it needs is present. Other layers can refine its result,
and a report names the refining layers that were absent.

A rule reads a view of the document (`Baroco.Doc`). A paragraph can have a parse: the syntax
annotation in force for it. A finding rests on an annotation when the rule would not report
its hit for the document without annotations, and such a finding names the annotation's
reader.

A version can hold readings from several readers, and none of them is in force. A rule that
a reading refines therefore reads the document once for every well-formed reading
(`Rule.findingsWith`). A finding rests on a reading when the rule would not report it for the
document alone. Such a finding names the reader and carries the independence flag of that
reader (`Baroco.Read.Flag`).
-/

namespace Baroco.Style

open Baroco.Source
open Baroco.Report

/-- A layer that a rule can need. -/
inductive Needs where
  /-- Layer L1: words. -/
  | words
  /-- Layer L2: syntax. -/
  | syntax
  /-- Layers L3 to L5: a reading. -/
  | reading
  /-- The Markdown structure of layer L0. -/
  | markdown
  /-- Registered source texts: the texts of the sources the document cites. -/
  | sources
  deriving DecidableEq, Repr

/-- Every layer a rule can need, in layer order. -/
def Needs.all : List Needs := [.words, .syntax, .reading, .markdown, .sources]

/-- How a rule reacts to a hit. -/
inductive Severity where
  /-- The pattern is not permitted. A hit is an error. -/
  | ban
  /-- A hit probably needs a change. -/
  | warn
  /-- A hit is for information only. -/
  | note
  deriving DecidableEq, Repr

/-- The report severity of the finding for a hit. -/
def Severity.toReport : Severity → Report.Severity
  | .ban => .error
  | .warn => .warn
  | .note => .note

/-- A budget: how many hits a rule permits in a document. -/
inductive Budget where
  /-- At most `limit` hits in a document. -/
  | count (limit : Nat)
  /-- At most `limit` hits for each `per` words of the document. -/
  | rate (limit per : Nat)
  /-- At most `limit` hits for each `per` clauses, counted in the paragraphs that have a
  syntax annotation in force. -/
  | share (limit per : Nat)
  deriving DecidableEq, Repr

/--
Number of hits a budget permits in a document of `words` words and `clauses` clauses.

A rate permits `limit × words / per` hits, rounded up: `1 for each 200 words` permits 1 hit
in a text of 150 words and 2 hits in a text of 250 words. Apart from the rounding, a rule is
over its budget when `hits × per > limit × words`. A share works the same way with clauses in
place of words: `1 for each 10 clauses` permits 1 hit in a text of 10 clauses and 2 hits in a
text of 11 clauses.
-/
def Budget.allowed (budget : Budget) (words clauses : Nat) : Nat :=
  match budget with
  | .count limit => limit
  | .rate limit per => if per == 0 then 0 else (limit * words + per - 1) / per
  | .share limit per => if per == 0 then 0 else (limit * clauses + per - 1) / per

/-- Describes a budget in words, such as `2 for each document`. -/
def Budget.describe : Budget → String
  | .count limit => s!"{limit} for each document"
  | .rate limit per => s!"{limit} for each {per} words"
  | .share limit per => s!"{limit} for each {per} clauses"

/-- Flag for a finding whose hit depends on how a word is analysed: a live alternative for
the word removes the hit. -/
def analysisDependent : String := "analysis-dependent"

/-- One place where the words break a rule. -/
structure Hit where
  /-- The paragraph. -/
  para : ParaId
  /-- The words. -/
  span : Span
  /-- The class or pattern the words match. -/
  why : String
  /-- A severity that overrides the rule's own, for rules that treat one kind of hit
  differently. The rule's budget does not count such a hit. -/
  severity : Option Severity := none
  deriving DecidableEq, Repr

/-- Sorts hits into text order: by paragraph, then by first word, then by the end of the
span. Hits with the same span keep their relative order. -/
def inTextOrder (doc : Doc) (hits : List Hit) : List Hit :=
  doc.paras.flatMap fun para =>
    sortBy (·.span.isBefore ·.span) (hits.filter (·.para == para.block.id))

/-- A style rule. -/
structure Rule where
  /-- The id of the rule, such as `STY-W02`. -/
  id : String
  /-- Name of the rule, capitalised, such as `Stock vocabulary`. -/
  title : String
  /-- Layers the rule needs. If any of them is absent, the rule does not run. -/
  needs : List Needs
  /-- Layers that refine the rule: with one of them, the rule returns a narrower or more
  complete result. Without it, the rule still runs and the report says so. -/
  refines : List Needs := []
  /-- The refining layers that the rule actually reads. A layer in `refines` but not here
  does not change the result, so the rule always counts as having run without it. -/
  built : List Needs := []
  /-- The reaction to a hit. -/
  severity : Severity
  /-- Ways to repair a hit. -/
  repairs : List String
  /-- Budget of the rule. A rule with no budget permits no hits. -/
  budget : Option Budget := none
  /-- The hits of the rule in a document, in any order. -/
  detect : Doc → List Hit
  /-- Whether the rule reads inside quotations. A rule about the characters of the document
  does. Every other rule drops a hit whose words are all quoted, because they are not the
  author's words. -/
  inQuotations : Bool := false
  /-- Whether the rule is off by default. A setting can turn it on. -/
  off : Bool := false
  /-- Reasons for findings about the document as a whole, which have no place. A reason must
  stay the same when the text changes but the fault remains, so that the finding keeps its
  key. -/
  detectWhole : Doc → List String := fun _ => []

/-- Whether the rule reads a layer: it needs the layer, or lists it in `built`. -/
def Rule.reads (rule : Rule) (layer : Needs) : Bool :=
  rule.needs.contains layer || rule.built.contains layer

/-- Whether the rule reads the syntax layer, where a paragraph has an annotation in force. -/
def Rule.readsSyntax (rule : Rule) : Bool := rule.reads .syntax

/-- Whether the rule reads a reading, where the version has one. -/
def Rule.readsReading (rule : Rule) : Bool := rule.reads .reading

/-- The hits a rule finds in a document, in text order. Unless the rule reads quotations, it
drops hits whose words are all quoted. -/
def Rule.found (rule : Rule) (doc : Doc) : List Hit :=
  let found := rule.detect doc
  inTextOrder doc (if rule.inQuotations then found else found.filter fun hit => !doc.isQuoted hit.para hit.span)

/-- The hits of a rule in a document, in text order, without those in blocks where the source
waives the rule. A waived hit is not a finding and does not count against a budget. -/
def Rule.hits (rule : Rule) (doc : Doc) : List Hit :=
  (rule.found doc).filter fun hit => !doc.waives rule.id hit.para

/--
The hits of a rule that depend on the analysis, each paired with a word whose live
alternative removes the hit.

A paragraph with a syntax annotation in force has one alternative analysis for every live
alternative of each of its words (`Parse.alternatives`). A hit depends on the analysis if the
rule reports it for the paragraph alone but not for the paragraph alone under one of these
analyses. A hit that only an alternative produces does not count. A rule that does not read
the syntax layer has no such hits.
-/
def Rule.unstable (rule : Rule) (doc : Doc) : List (Hit × Syntax.Row) :=
  if !rule.readsSyntax then [] else
    doc.paras.flatMap fun para =>
      match para.parse with
      | none => []
      | some parse =>
        let alone (rows : List Syntax.Row) : List Hit :=
          rule.hits { doc with paras := [{ para with parse := some { parse with rows } }] }
        match parse.alternatives with
        | [] => []
        | alternatives =>
          let given := alone parse.rows
          alternatives.flatMap fun (word, rows) =>
            let other := alone rows
            (given.filter (!other.contains ·)).map (·, word)

/-- Marks a rule as reading sentences, so that the syntax layer refines it and the rule reads
that layer. Where a syntax annotation is in force, the sentences are those of the annotation;
elsewhere they are the provisional sentences. -/
def onSentences (rule : Rule) : Rule :=
  { rule with refines := .syntax :: rule.refines, built := .syntax :: rule.built }

/-- A pack: a named list of rules. A caller can choose which packs run. -/
structure Pack where
  /-- The name of the pack, such as `tropes`. -/
  name : String
  /-- The rules of the pack. Findings about the document as a whole follow this order. -/
  rules : List Rule

/--
Builds the finding for a hit.

The message names the rule and the class or pattern the words match. It does not quote the
words, because the place of the finding already locates them.

For a rule with a budget, `over` holds the number of the hit among the `total` hits that the
budget counts, and the budget itself. The message states these numbers, but the evidence
records only the budget, so the key of the finding does not change when another hit in the
document changes.

`reader` is the reader whose syntax annotation the hit rests on, if any. The finding names
that reader.

`alternatives` holds the forms of the words whose live alternative removes the hit
(`Rule.unstable`). If there is at least one, the finding gets the `analysis-dependent` flag
and the message names the words. Neither the flag nor the message is part of the key, so the
finding keeps its id.
-/
def Rule.finding (rule : Rule) (over : Option (Nat × Nat × Budget)) (hit : Hit)
    (reader : Option String := none) (alternatives : List String := []) : Finding :=
  let counted := match over with
    | some (number, total, budget) =>
      s!" This is hit {number} of {total}; the budget is {budget.describe}."
    | none => ""
  let dependent :=
    if alternatives.isEmpty then ""
    else
      " The hit is not there with the alternative analysis of " ++
      " or ".intercalate (alternatives.map fun form => s!"\"{form}\"") ++ "."
  { check := rule.id
    severity := (hit.severity.getD rule.severity).toReport
    place := some { para := hit.para, span := hit.span }
    message := s!"{rule.title} ({hit.why}).{counted}{dependent}"
    evidence := [("rule", .text rule.title), ("why", .text hit.why)] ++
      (over.map fun (_, _, budget) => ("budget", Datum.text budget.describe)).toList
    repairs := rule.repairs
    readers := reader.toList
    flags := if alternatives.isEmpty then [] else [analysisDependent] }

/-- Builds the findings for a run of hits under a budget that permits `allowed` of the `total`
hits it counts. `seen` is the number of counted hits before the run, and `found` builds the
finding for a hit, numbered if the budget counts it. -/
private def overBudget (budget : Budget) (allowed total : Nat)
    (found : Option (Nat × Nat × Budget) → Hit → Finding) : Nat → List Hit → List Finding
  | _, [] => []
  | seen, hit :: rest =>
    if hit.severity.isSome then
      found none hit :: overBudget budget allowed total found seen rest
    else
      let number := seen + 1
      (if number > allowed then [found (some (number, total, budget)) hit] else []) ++
        overBudget budget allowed total found number rest

/-- Builds a finding about the document as a whole, for the reason `why`. -/
def Rule.wholeFinding (rule : Rule) (why : String) : Finding :=
  { check := rule.id
    severity := rule.severity.toReport
    place := none
    message := s!"{rule.title} ({why})."
    evidence := [("rule", .text rule.title), ("why", .text why)]
    repairs := rule.repairs }

/--
The findings of one rule in a document: placed findings in text order, then findings about
the document as a whole.

A rule with a budget reports only the hits over it: the budget permits the first hits in the
text, and every later one is a finding. The budget counts only hits at the rule's own
severity; a hit with a severity of its own is always a finding. A rule that needs the syntax
layer reads only the paragraphs with an annotation in force, so a word-rate budget counts
only the words of those paragraphs.

A finding for a hit that depends on the analysis has the `analysis-dependent` flag
(`Rule.unstable`).

A finding rests on a syntax annotation if the rule does not report its hit for the document
without annotations (`Doc.plain`). Such a finding names the reader whose annotation is in
force for its paragraph. A finding about the document as a whole that the rule does not
report without annotations names every reader with an annotation in force. Every other
finding names no reader, so it stays the same finding before and after a reader adds an
annotation.
-/
def Rule.findings (rule : Rule) (doc : Doc) : List Finding :=
  let hits := rule.hits doc
  let plain := if doc.readers.isEmpty then none else some doc.plain
  let known := (plain.map rule.hits).getD []
  let readerOf (hit : Hit) : Option String :=
    if plain.isSome && !known.contains hit then doc.readerOf hit.para else none
  let unstable := rule.unstable doc
  let found (over : Option (Nat × Nat × Budget)) (hit : Hit) : Finding :=
    let words := ((unstable.filter (·.1 == hit)).map fun (_, word) =>
      (word.word, word.form)).eraseDups
    rule.finding over hit (readerOf hit) (words.map (·.2))
  let words := if rule.needs.contains .syntax then doc.parsedWordCount else doc.wordCount
  let inWords := match rule.budget with
    | none => hits.map (found none)
    | some budget =>
      overBudget budget (budget.allowed words doc.clauseCount)
        (hits.filter (·.severity.isNone)).length found 0 hits
  inWords ++ (rule.detectWhole doc).map fun why =>
    { rule.wholeFinding why with
      readers :=
        if plain.any fun bare => !(rule.detectWhole bare).contains why then doc.readers
        else [] }

/-- The hits a rule finds in a version. If the rule reads a reading and the version has at
least one, these are its hits in the document as each reader reads it, each listed once;
otherwise they are its hits in the document alone. Hits in blocks where the source waives the
rule are included. -/
def Rule.foundWith (rule : Rule) (doc : Doc) (readings : List Read.Reading) : List Hit :=
  if !rule.readsReading || readings.isEmpty then rule.found doc
  else (readings.flatMap fun reading => rule.found (doc.readBy reading)).eraseDups

/--
The findings of one rule in a version of a document. `readings` are the well-formed readings
of the version, ordered by reader name.

If the rule reads no reading, or the version has none, the result is the findings of the
document alone. Otherwise the rule reads the document as each reader reads it:

* A finding of the document alone is kept if the rule reports it for at least one reader.
  It names no reader of a reading, so it stays the same finding before and after a reader
  reads the text.
* A finding that the rule reports for a reader but not for the document alone rests on that
  reader's reading. It names that reader ahead of any readers it already names, and gets the
  independence flag of its readers (`Read.flagged`).

Two findings are the same if their keys are equal (`Finding.isSame`). The key includes the
evidence but not the severity, so a hit that a reading makes more serious needs a reason of
its own; it is then a different finding from the hit on the words alone.
-/
def Rule.findingsWith (rule : Rule) (doc : Doc) (readings : List Read.Reading) : List Finding :=
  if !rule.readsReading || readings.isEmpty then rule.findings doc else
    let alone := rule.findings doc
    let views := readings.map fun reading => (reading, rule.findings (doc.readBy reading))
    let kept := alone.filter fun finding => views.any (·.2.any finding.isSame)
    let read := views.flatMap fun (reading, found) =>
      (found.filter fun finding => !alone.any finding.isSame).map fun finding =>
        { finding with readers := (reading.reader.id :: finding.readers).eraseDups }
    kept ++ Read.flagged readings read

/-- Whether `first` comes before `second` within one paragraph: by the text order of their
spans, then by check id. -/
private def isBefore (first second : Finding) : Bool :=
  let span (finding : Finding) : Span := (finding.place.map (·.span)).getD ⟨0, 0⟩
  (span first).isBefore (span second) ||
  (span first == span second && first.check < second.check)

/-- The placed findings among `found`, in text order: by paragraph, then by first word, end of
span and check id. Findings with the same place and check keep their relative order. -/
def placedInOrder (doc : Doc) (found : List Finding) : List Finding :=
  doc.paras.flatMap fun para =>
    sortBy isBefore (found.filter fun finding => finding.place.any (·.para == para.block.id))

/-- The findings of several rules in a version (`Rule.findingsWith`): placed findings first,
in text order, then findings about the document as a whole, in rule order. When there are
readings, the rules read a view that holds the obligations of the document, so the
obligations are computed only once. -/
def findings (rules : List Rule) (doc : Doc) (readings : List Read.Reading := []) :
    List Finding :=
  let view := if readings.isEmpty then doc else Oblig.held doc
  let all := rules.flatMap (·.findingsWith view readings)
  placedInOrder doc all ++ all.filter (·.place.isNone)

/-- The owner's changes to one rule. A field left as `none` keeps the rule's own value. -/
structure Setting where
  /-- The reaction to a hit. -/
  severity : Option Severity := none
  /-- The budget. -/
  budget : Option Budget := none
  /-- `true` turns the rule off, and `false` turns it on. -/
  off : Option Bool := none
  deriving DecidableEq, Repr

/-- The owner's settings, keyed by rule id. -/
abbrev Settings := List (String × Setting)

/-- Merges two lists of settings. For a rule that both name, `later` overrides the fields it
sets and keeps the rest from `earlier`. -/
def mergeSettings (earlier later : Settings) : Settings :=
  let merged := earlier.map fun (id, setting) =>
    match later.lookup id with
    | some change =>
      (id, { severity := change.severity <|> setting.severity
             budget := change.budget <|> setting.budget
             off := change.off <|> setting.off : Setting })
    | none => (id, setting)
  merged ++ later.filter fun (id, _) => !earlier.any (·.1 == id)

/-- Whether the rule is off. The owner's setting decides; without one, the rule is off only
if it is off by default. -/
def isOff (settings : Settings) (rule : Rule) : Bool :=
  ((settings.lookup rule.id).bind (·.off)).getD rule.off

/-- The rule with every hit at severity `chosen`. A hit that had a severity of its own still
has one, so the budget still does not count it. -/
private def withSeverity (rule : Rule) (chosen : Severity) : Rule :=
  { rule with
    severity := chosen
    detect := fun doc => (rule.detect doc).map fun hit =>
      { hit with severity := hit.severity.map fun _ => chosen } }

/-- Applies the settings to the rules: drops the rules that are off, and gives the rest the
severity and budget of their setting. An owner's severity applies to every finding of the
rule. -/
def configure (rules : List Rule) (settings : Settings) : List Rule :=
  (rules.filter fun rule => !isOff settings rule).map fun rule =>
    match settings.lookup rule.id with
    | some setting =>
      let graded := (setting.severity.map (withSeverity rule)).getD rule
      { graded with budget := setting.budget <|> rule.budget }
    | none => rule

/-- The layers a version makes available to rules. `readings` are the well-formed readings of
the version. The words and the Markdown structure are always present, because the segmenter
reads the structure of every document. The syntax layer is present if any paragraph has an
annotation in force, the reading layer if the version has a well-formed reading, and the
source-text layer if the document has a registered source text. -/
def present (doc : Doc) (readings : List Read.Reading) : List Needs :=
  [.words] ++ (if doc.paras.all (·.parse.isNone) then [] else [.syntax]) ++
  (if readings.isEmpty then [] else [.reading]) ++ [.markdown] ++
  (if doc.sources.isEmpty then [] else [.sources])

/-- The first layer a rule needs that the version lacks. -/
def missingLayer (doc : Doc) (readings : List Read.Reading) (rule : Rule) : Option Needs :=
  rule.needs.find? (!(present doc readings).contains ·)

/-- The rules that run for a version: those that are not off and need no absent layer, with
the severity and budget of their settings. -/
def running (settings : Settings) (rules : List Rule) (doc : Doc)
    (readings : List Read.Reading) : List Rule :=
  (configure rules settings).filter fun rule => (missingLayer doc readings rule).isNone

end Baroco.Style
