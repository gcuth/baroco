import Baroco.Report.Waiver
import Baroco.Style.Pack
import Baroco.Wire.Annotations
import Baroco.Wire.Lexicon
import Baroco.Wire.Log

/-!
# Style checks in a response

A response with style findings also lists the rules, so a reader can see which rules ran and
which did not. A rule does not run when a layer it needs is absent. A rule that ran names the
layers that refine it but that it ran without; its result is then an approximation. A rule
also names the blocks where the source waives it, and it drops its hits in those blocks.

The syntax layer of a version consists of the current annotations by its readers. For the
rules, one annotation is in force for each paragraph: that of the reader whose name sorts
first. A rule ran without the syntax layer if the rule does not read that layer, or if some
paragraph with words has no annotation in force. The warnings and notes of every current
annotation are also findings of the response.

The reading layer consists of the well-formed readings of the version. No reading is in
force: a rule that a reading refines reads the document as each reader reads it
(`Style.Rule.findingsWith`). Such a rule ran without the layer if the version has no
well-formed reading, or if some paragraph with words is read by none of them.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Report
open Baroco.Source
open Baroco.Style

/-- Wire name of a layer that a rule can need. -/
def needsName : Needs → String
  | .words => "words"
  | .syntax => "syntax"
  | .reading => "reading"
  | .markdown => "markdown"
  | .sources => "sources"

/-- What a style check did with a rule. -/
inductive RuleState where
  /-- The rule is off, by the owner's setting or by default. -/
  | off
  /-- The rule did not run because `layer` is absent. -/
  | notRun (layer : Needs)
  /-- The rule ran. `without` lists the layers that refine it and that it ran without. -/
  | ran (without : List Needs)
  deriving DecidableEq, Repr

/-- Names layers in words: `layer syntax`, or `layers syntax and reading`. -/
def layersText : List Needs → String
  | [layer] => s!"layer {needsName layer}"
  | layers => s!"layers {" and ".intercalate (layers.map needsName)}"

/--
A style check: the packs the caller chose, the owner's settings, the document, and the
findings log.
-/
structure StyleRun where
  /-- The packs that run. -/
  packs : List Pack
  /-- The owner's settings. -/
  settings : Settings
  /-- The document. -/
  doc : Doc
  /-- The findings log. -/
  log : Log
  /-- Findings about the source. A response lists them together with the style findings, so
  that all findings get their ids from one log. -/
  source : List Finding := []
  /-- The waivers in the source. `doc` holds them too, so that a rule drops its hits in a
  block where the source waives it. -/
  waivers : List SourceWaiver := []
  /-- The paragraphs whose findings the response lists; `none` lists every finding. The
  rules always read the whole document. -/
  only : Option (List ParaId) := none
  /-- Decisions that the style check made itself. `log` already includes them, and their
  records go to the workspace log together with the records of new findings. -/
  decisions : List Disposition := []
  /-- The syntax layer: the current annotations of the version. `doc` holds the annotation in
  force for each paragraph (`parsesOf`). -/
  layer : List Current := []
  /-- Findings of the version's readings and their comparisons (T2), and of the coherence
  checks (T3). A response lists them with the other findings, so that all findings get their
  ids from one log. -/
  uptake : List Finding := []
  /-- The version's well-formed readings, sorted by reader name. A rule that a reading
  refines reads the document as each of these readers reads it. -/
  readings : List Read.Reading := []

namespace StyleRun

/-- The rules of the packs that run. -/
def rules (run : StyleRun) : List Rule := run.packs.flatMap (·.rules)

/-- The rules that are not off, with the severity and budget from their settings. -/
def active (run : StyleRun) : List Rule := configure run.rules run.settings

/-- The annotation in force for each paragraph that has one, as the paragraph and the reader
name, in text order. -/
def inForce (run : StyleRun) : List (ParaId × String) :=
  run.doc.paras.filterMap fun para => para.parse.map fun parse => (para.block.id, parse.reader)

/-- The paragraphs that have words but no annotation in force, in text order. -/
def gaps (run : StyleRun) : List ParaId :=
  (run.doc.paras.filter fun para => !para.words.isEmpty && para.parse.isNone).map (·.block.id)

/-- The paragraphs that have words but are read by none of the version's readings, in text
order. The readings' scopes are collected once, not once per paragraph. -/
def unread (run : StyleRun) : List ParaId :=
  let read := run.readings.flatMap (·.scope)
  (run.doc.paras.filter fun para =>
    !para.words.isEmpty && !read.contains para.block.id).map (·.block.id)

/-- The paragraphs with words that lack a layer, in text order: for the syntax layer, those
with no annotation in force; for the reading layer, those that no reading reads. Every
paragraph has its words and its Markdown structure. -/
def gapsOf (run : StyleRun) : Needs → List ParaId
  | .syntax => run.gaps
  | .reading => run.unread
  | .words | .markdown | .sources => []

/-- The layers that the document provides to the rules. The segmenter always reads the
Markdown structure, so that layer is present along with the words. The syntax layer is
present if some paragraph has an annotation in force, and the reading layer if the version
has a well-formed reading. -/
def present (run : StyleRun) : List Needs := Style.present run.doc run.readings

/-- The first layer that a rule needs but that is absent. -/
def missingLayer (run : StyleRun) (rule : Rule) : Option Needs :=
  Style.missingLayer run.doc run.readings rule

/-- The rules that ran: the active rules that need no absent layer. -/
def ran (run : StyleRun) : List Rule := running run.settings run.rules run.doc run.readings

/-- The layers, among those that a rule needs or is refined by, that it ran without. A rule
ran without a layer if the layer is absent, if the rule does not read it, or if some
paragraph with words lacks it (`gapsOf`). -/
def without (run : StyleRun) (rule : Rule) : List Needs :=
  Needs.all.filter fun layer =>
    (rule.needs.contains layer || rule.refines.contains layer) &&
    !(run.present.contains layer && rule.reads layer && (run.gapsOf layer).isEmpty)

/-- The syntax-layer findings: the warnings and notes of the current annotations (validation
findings that do not reject an annotation), and the words that two current annotations of a
paragraph attach to different heads (`DIFF-ATTACH`). -/
def remarks (run : StyleRun) : List Finding :=
  run.layer.flatMap (·.remarks) ++ attachments run.layer

/-- The current findings: first the findings with a place, in text order; then the findings
about the source; then the document-level findings of the style rules and of the readings.
The findings with a place come from the style rules, the current annotations and the
readings.

The style rules run here, with the version's readings. A subcommand computes the current
findings once and passes them to the functions that build its response (`entriesOf`,
`response`). -/
def current (run : StyleRun) : List Finding :=
  let style := findings run.ran run.doc run.readings
  placedInOrder run.doc
      (style.filter (·.place.isSome) ++ run.remarks ++ run.uptake.filter (·.place.isSome)) ++
    run.source ++ style.filter (·.place.isNone) ++ run.uptake.filter (·.place.isNone)

/-- The current findings `found`, each with its id and state from the log. -/
def entriesOf (run : StyleRun) (found : List Finding) : List Entry :=
  run.log.record run.doc.blocks found

/-- The current findings, each with its id and state from the log. -/
def entries (run : StyleRun) : List Entry := run.entriesOf run.current

/-- The style check with the source waivers `waivers` applied. -/
def waiving (run : StyleRun) (waivers : List SourceWaiver) : StyleRun :=
  { run with
    waivers
    doc := run.doc.waiving (waivers.map fun waiver => (waiver.rule, waiver.target)) }

/-- The style check with the waivers in the source blocks `parts` applied, but without the
findings about the source. -/
def withWaivers (run : StyleRun) (parts : List Part) : StyleRun :=
  run.waiving (sourceWaivers (Style.rules.map (·.id)) parts).1

/-- The style check with what the blocks `parts` of `source` contribute besides the text: the
waivers in the source, and the findings about the source. A comment addressed to the checker
that waives nothing produces one of these findings. -/
def withSource (run : StyleRun) (source : List Char) (parts : List Part) : StyleRun :=
  let (waivers, faults) := sourceWaivers (Style.rules.map (·.id)) parts
  { run.waiving waivers with source := sourceFindings source parts ++ faults }

/-- The blocks where the source waives the rule `rule`, in source order. -/
def waivedFor (run : StyleRun) (rule : String) : List ParaId :=
  ((run.waivers.filter (·.rule == rule)).map (·.target)).eraseDups

/-- The reason recorded when a finding is reopened. -/
def stillThere : String := "The next version of the text still has the finding."

/-- The style check of the next version of a document, whose current findings are `found`,
against the log of the previous version. A finding marked `fixed` that still occurs was not
corrected, so the style check reopens it with a decision of its own. -/
def reopening (run : StyleRun) (found : List Finding) : StyleRun :=
  let again : List Disposition :=
    ((run.entriesOf found).filter (·.status == .fixed)).map fun entry =>
      { finding := entry.id, status := .open, blame := .open, reason := stillThere }
  { run with
    log := { run.log with dispositions := run.log.dispositions ++ again }
    decisions := again }

/-- The current findings in `entries` that the response lists: all of them, or only those in
the paragraphs the caller chose. A document-level finding is in no paragraph. -/
def listedOf (run : StyleRun) (entries : List Entry) : List Entry :=
  match run.only with
  | none => entries
  | some ids => entries.filter fun entry => entry.finding.place.any (ids.contains ·.para)

/-- The findings that the response lists. -/
def listed (run : StyleRun) : List Entry := run.listedOf run.entries

/-- What the style check did with a rule. -/
def stateOf (run : StyleRun) (rule : Rule) : RuleState :=
  if isOff run.settings rule then .off
  else match run.missingLayer rule with
    | some layer => .notRun layer
    | none => .ran (run.without rule)

/-- Encodes one rule for a response: its id, pack, title, severity, budget, what the style
check did with it, and the blocks where the source waives it. -/
def ruleJson (run : StyleRun) (pack : String) (rule : Rule) : Json :=
  let shown := ((configure [rule] run.settings).head?).getD rule
  let state : List (String × Json) := match run.stateOf rule with
    | .off => [("status", "off")]
    | .notRun layer => [("status", "not-run"), ("needs", needsName layer)]
    | .ran [] => [("status", "run")]
    | .ran without =>
      [("status", "run"), ("without", Json.arr (without.map (Json.str ∘ needsName)).toArray)]
  Json.mkObj <|
    [("id", (rule.id : Json)), ("pack", pack), ("title", rule.title),
     ("severity", severityName shown.severity)] ++
    (shown.budget.map fun budget => ("budget", budgetJson budget)).toList ++ state ++
    (match run.waivedFor rule.id with
      | [] => []
      | blocks => [("waived", Json.arr (blocks.map fun id => (id.toString : Json)).toArray)])

/-- The text line that lists the annotations in force, grouped by reader in name order. There
is no line if no paragraph has an annotation in force. -/
def inForceLines (run : StyleRun) : List String := Wire.inForceLines run.inForce

/-- The number of lexicon entries with a part of speech that did not apply in every
paragraph: all such entries if no paragraph has an annotation in force, or if some paragraph
with words has none; otherwise 0. -/
def inactiveEntries (run : StyleRun) : Nat :=
  if !run.inForce.isEmpty && run.gaps.isEmpty then 0 else run.doc.lexicon.taggedCount

/-- The text line about the lexicon entries with a part of speech that did not apply. When
some paragraphs have an annotation in force, the line names the other paragraphs. There is no
line when every such entry applied, or when the lexicon has none. -/
def inactiveLines (run : StyleRun) : List String :=
  let places :=
    if run.inForce.isEmpty then ""
    else s!" in {", ".intercalate (run.gaps.map (·.toString))}"
  match run.inactiveEntries with
  | 0 => []
  | 1 =>
    [s!"1 lexicon entry with a part of speech did not apply{places}: it needs the layer syntax."]
  | count =>
    [s!"{count} lexicon entries with a part of speech did not apply{places}: they need the " ++
     "layer syntax."]

/-- The report line that names the paragraphs with words that no reading reads, if there are
any. A version with no well-formed reading gets no such line, because the report already says
that it has no reading, or lists the findings of each malformed reading. -/
def unreadLines (run : StyleRun) : List String :=
  match run.unread with
  | [] => []
  | gaps =>
    if run.readings.isEmpty then []
    else [s!"No well-formed reading reads {", ".intercalate (gaps.map (·.toString))}."]

/-- The report line that names the paragraphs with words but no annotation in force, if there
are any. -/
def gapLines (run : StyleRun) : List String :=
  match run.gaps with
  | [] => []
  | gaps => [s!"No syntax annotation is in force for {", ".intercalate (gaps.map (·.toString))}."]

/-- The annotation in force for each paragraph that has one, as response JSON. -/
def inForceJson (run : StyleRun) : Json := Wire.inForceJson run.inForce

/-- The text lines about the rules that are off, did not run, or ran without a layer. One
line names all the rules in each state, so the text stays short when there are many rules.

A layer that is present for some paragraphs but not for others gets two lines: one for the
rules that do not read the layer, and one, naming the paragraphs that lack it, for the rules
that do. -/
def stateLines (run : StyleRun) : List String :=
  let line (label : String) (holds : Rule → Bool) : List String :=
    match (run.rules.filter holds).map (·.id) with
    | [] => []
    | ids => [s!"{label}: {", ".intercalate ids}."]
  let ranWithout (layer : Needs) (rule : Rule) : Bool :=
    match run.stateOf rule with
    | .ran without => without.contains layer
    | _ => false
  line "Off" (run.stateOf · == .off) ++
  (Needs.all.flatMap fun layer =>
    line s!"Not run, because the layer {needsName layer} is absent"
      (run.stateOf · == .notRun layer)) ++
  (Needs.all.flatMap fun layer =>
    let label := s!"Run without the layer {needsName layer}"
    if run.present.contains layer then
      line label (fun rule => ranWithout layer rule && !rule.reads layer) ++
      line s!"{label} for {", ".intercalate ((run.gapsOf layer).map (·.toString))}"
        (fun rule => ranWithout layer rule && rule.reads layer)
    else line label (ranWithout layer))

/-- The text line that lists the source waivers for the rules of the running packs, if there
are any. -/
def waiverLines (run : StyleRun) : List String :=
  match run.rules.flatMap fun rule =>
      (run.waivedFor rule.id).map fun id => s!"{rule.id} in {id}" with
  | [] => []
  | waived => [s!"Waived in the source: {", ".intercalate waived}."]

/-- The rules of the running packs, each encoded by `ruleJson`. -/
def rulesJson (run : StyleRun) : Json :=
  Json.arr (run.packs.flatMap fun pack => pack.rules.map (run.ruleJson pack.name)).toArray

/-- The names of the packs that run. -/
def packsJson (run : StyleRun) : Json := Json.arr (run.packs.map fun pack => (pack.name : Json)).toArray

/-- The response fields for the result of the style rules on a document whose current
findings are `entries`. -/
def fieldsOf (run : StyleRun) (entries : List Entry) : List (String × Json) :=
  findingsFields run.doc.blocks (run.listedOf entries) entries run.decisions ++
  [("packs", run.packsJson), ("rules", run.rulesJson),
   ("in_force", run.inForceJson),
   ("inactive_entries", run.inactiveEntries)]

end StyleRun

/-- The text lines for the result of the style rules on a document whose current findings
are `all`. -/
def StyleRun.linesOf (run : StyleRun) (all : List Entry) : List String :=
  let entries := run.listedOf all
  let stillOpen := (entries.filter (·.status == .open)).length
  let chosen : List ParaId := match run.only with
    | none => []
    | some ids => (run.doc.blocks.map fun block => block.id).filter ids.contains
  let places :=
    if run.only.isNone then ""
    else s!" in {", ".intercalate (chosen.map fun id => id.toString)}"
  let aboutSource := (entries.filter fun entry => run.source.contains entry.finding).length
  let aboutSyntax := (entries.filter fun entry => run.remarks.contains entry.finding).length
  let fromRules := entries.length - aboutSource - aboutSyntax
  (if run.source.isEmpty then []
   else [s!"Source: {aboutSource} finding{if aboutSource == 1 then "" else "s"}."]) ++
  (if run.layer.isEmpty then []
   else [s!"Syntax: {aboutSyntax} finding{if aboutSyntax == 1 then "" else "s"}."]) ++
  [s!"Style: {fromRules} finding{if fromRules == 1 then "" else "s"}{places} from " ++
   s!"{run.ran.length} rule{if run.ran.length == 1 then "" else "s"}" ++
   (if stillOpen == entries.length then "." else s!"; {stillOpen} open.")] ++
  findingsLines run.doc.blocks entries ++
  (match run.decisions.map fun decision => findingId decision.finding with
   | [] => []
   | again => [s!"Open again, because the text still has the fault: {", ".intercalate again}."]) ++
  run.inForceLines ++ run.stateLines ++ run.waiverLines ++ run.inactiveLines

/-- The text lines and response fields for the result of the style rules on a document whose
current findings are `found` (see `StyleRun.current`). -/
def StyleRun.response (run : StyleRun) (found : List Finding) :
    List String × List (String × Json) :=
  let entries := run.entriesOf found
  (run.linesOf entries, run.fieldsOf entries)

/-- The text lines for the result of the style rules on a document. -/
def StyleRun.lines (run : StyleRun) : List String := (run.response run.current).1

/-- The response fields for the result of the style rules on a document. -/
def StyleRun.fields (run : StyleRun) : List (String × Json) := (run.response run.current).2

/-- The registered source texts in the request field `sources`, an object that maps citation
keys to texts, sorted by key. Without the field, there are none. -/
def Fields.sources (fields : Fields) : Decoded (List SourceText) :=
  match fields.optional "sources" with
  | none => pure []
  | some cursor =>
    match cursor.value with
    | .obj entries => entries.toList.mapM fun (key, value) => do
      unless isCitationKey key do
        throw <| badRequest <|
          s!"The field \"{cursor.path}\" has the key \"{key}\". A key is the citation key " ++
          "of a source, such as \"smith2020\"."
      let text ← ({ path := s!"{cursor.path}.{key}", value } : Cursor).string
      pure (SourceText.of key text.toList)
    | _ => cursor.mustBe "an object: for the citation key of a source, its text"

/-- The packs named in the request field `packs`, in catalogue order. Without the field, every
pack is selected. The list must name at least one pack and none twice. -/
def Fields.packs (fields : Fields) : Decoded (List Pack) :=
  match fields.optional "packs" with
  | none => pure Style.packs
  | some cursor => do
    let items ← cursor.array
    let names ← items.mapM fun item => do
      let name ← item.string
      unless Style.packs.any (·.name == name) do
        item.mustBe (alternatives (Style.packs.map (·.name)))
      pure name
    if names.isEmpty then
      throw <| badRequest s!"The field \"{cursor.path}\" must name one pack at least."
    for (item, index) in items.zipIdx do
      let name := names.getD index ""
      if (names.take index).contains name then
        throw <| badRequest s!"The field \"{item.path}\" repeats the pack \"{name}\"."
    pure (Style.packs.filter fun pack => names.contains pack.name)

end Baroco.Wire
