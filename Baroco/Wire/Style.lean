import Baroco.Report.Waiver
import Baroco.Style.Pack
import Baroco.Wire.Annotations
import Baroco.Wire.Lexicon
import Baroco.Wire.Log

/-!
# Style checks in a response

A response that holds style findings also lists the rules, so a reader sees
which rules ran and which did not run. A rule does not run when a layer that
it needs is absent. A rule that ran names the layers that refine it and that
it ran without: its result is then an approximation. A rule also names the
blocks for which the source waives it: the rule leaves out its hits in these
blocks.

The syntax layer of a version is the current annotations of its readers. For
the rules, one annotation is in force for a paragraph: that of the reader
whose name is first in the order of the names. A rule ran without the layer
if this build does not read the layer for the rule, or if a paragraph with a
word has no annotation in force. The warnings and the notes of each current
annotation are findings of the response too.

The layer of the readings is the well-formed readings of the version. No
reading is in force: a rule that a reading refines reads the document as each
reader reads it (`Style.Rule.findingsWith`). Such a rule ran without the
layer if the version has no well-formed reading, or if no such reading reads
a paragraph with a word.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Report
open Baroco.Source
open Baroco.Style

/-- The name of a layer that a rule can need. -/
def needsName : Needs → String
  | .words => "words"
  | .syntax => "syntax"
  | .reading => "reading"
  | .markdown => "markdown"
  | .sources => "sources"

/-- What a style check did with a rule. -/
inductive RuleState where
  /-- The rule is off: by a setting of the owner, or by default. -/
  | off
  /-- The rule did not run: the layer `layer` is absent. -/
  | notRun (layer : Needs)
  /-- The rule ran. The layers `without` refine the rule and are absent. -/
  | ran (without : List Needs)
  deriving DecidableEq, Repr

/-- Layers in words: `layer syntax`, or `layers syntax and reading`. -/
def layersText : List Needs → String
  | [layer] => s!"layer {needsName layer}"
  | layers => s!"layers {" and ".intercalate (layers.map needsName)}"

/--
A style check: the packs that the caller chose, the settings of the owner,
the document, and the findings log.
-/
structure StyleRun where
  /-- The packs that run. -/
  packs : List Pack
  /-- The settings of the owner. -/
  settings : Settings
  /-- The document. -/
  doc : Doc
  /-- The findings log. -/
  log : Log
  /-- The findings about the source. A response lists them with the findings of the style
  rules, so that each finding gets its id from one log. -/
  source : List Finding := []
  /-- The waivers in the source. The document `doc` has them too, so that a rule leaves out
  its hits in a block for which the source waives it. -/
  waivers : List SourceWaiver := []
  /-- The paragraphs whose findings the response lists. With no choice, the response lists
  each finding. The rules read the whole document in each case. -/
  only : Option (List ParaId) := none
  /-- The decisions that the style check made itself. The log `log` has them, and their
  records go to the log of the workspace with the records of the new findings. -/
  decisions : List Disposition := []
  /-- The syntax layer: the current annotations of the version. The document `doc` has the
  annotation in force for each paragraph (`parsesOf`). -/
  layer : List Current := []
  /-- The findings of the readings of the version and of their comparisons (tier T2), and
  those of the checks of the coherence of the text (tier T3). A response lists them with the
  other findings, so that each finding gets its id from one log. -/
  uptake : List Finding := []
  /-- The well-formed readings of the version, in the order of the names of their readers. A
  rule that a reading refines reads the document as each of these readers reads it. -/
  readings : List Read.Reading := []

namespace StyleRun

/-- The rules of the packs that run. -/
def rules (run : StyleRun) : List Rule := run.packs.flatMap (·.rules)

/-- The rules that are not off, with the severity and the budget of their setting. -/
def active (run : StyleRun) : List Rule := configure run.rules run.settings

/-- The annotation in force for each paragraph that has one: the paragraph and the name of
the reader, in text order. -/
def inForce (run : StyleRun) : List (ParaId × String) :=
  run.doc.paras.filterMap fun para => para.parse.map fun parse => (para.block.id, parse.reader)

/-- The paragraphs with a word and with no annotation in force, in text order. -/
def gaps (run : StyleRun) : List ParaId :=
  (run.doc.paras.filter fun para => !para.words.isEmpty && para.parse.isNone).map (·.block.id)

/-- The paragraphs with a word that no reading of the version reads, in text order. The
paragraphs that the readings read are found one time, and not for each paragraph. -/
def unread (run : StyleRun) : List ParaId :=
  let read := run.readings.flatMap (·.scope)
  (run.doc.paras.filter fun para =>
    !para.words.isEmpty && !read.contains para.block.id).map (·.block.id)

/-- The paragraphs with a word for which the version does not have a layer, in text order:
those with no annotation in force for the syntax layer, and those that no reading reads for
the layer of the readings. Each paragraph has its words and its Markdown structure. -/
def gapsOf (run : StyleRun) : Needs → List ParaId
  | .syntax => run.gaps
  | .reading => run.unread
  | .words | .markdown | .sources => []

/-- The layers that the document gives to a rule. The segmenter reads the Markdown structure
of each document, so this layer is present with the words. The syntax layer is present if a
paragraph has an annotation in force, and the layer of the readings is present if the
version has a well-formed reading. -/
def present (run : StyleRun) : List Needs := Style.present run.doc run.readings

/-- The first layer that a rule needs and that is absent. -/
def missingLayer (run : StyleRun) (rule : Rule) : Option Needs :=
  Style.missingLayer run.doc run.readings rule

/-- The rules that ran: the active rules that need no absent layer. -/
def ran (run : StyleRun) : List Rule := running run.settings run.rules run.doc run.readings

/-- The layers that a rule ran without, of the layers that it needs and that refine it. A
rule ran without a layer if the layer is absent, or if this build does not read the layer
for the rule. A rule ran without a layer too if a paragraph with a word does not have the
layer (`gapsOf`). -/
def without (run : StyleRun) (rule : Rule) : List Needs :=
  Needs.all.filter fun layer =>
    (rule.needs.contains layer || rule.refines.contains layer) &&
    !(run.present.contains layer && rule.reads layer && (run.gapsOf layer).isEmpty)

/-- The findings of the syntax layer: the warnings and the notes of the current annotations,
which are findings of the validation that do not reject an annotation, and the words to
which two current annotations of one paragraph give two heads (`DIFF-ATTACH`). -/
def remarks (run : StyleRun) : List Finding :=
  run.layer.flatMap (·.remarks) ++ attachments run.layer

/-- The current findings: the findings in words in text order, then the findings about the
source, then the findings about the document as a whole of the style rules and of the
readings. The findings in words are those of the style rules, of the current annotations
and of the readings.

The style rules run here, with the readings of the version. A subcommand computes the
current findings one time, and gives them to the functions that make its response
(`entriesOf`, `response`). -/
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

/-- The style check with the waivers `waivers` of the source. -/
def waiving (run : StyleRun) (waivers : List SourceWaiver) : StyleRun :=
  { run with
    waivers
    doc := run.doc.waiving (waivers.map fun waiver => (waiver.rule, waiver.target)) }

/-- The style check with the waivers in the source with the blocks `parts`, and with no
finding about the source. -/
def withWaivers (run : StyleRun) (parts : List Part) : StyleRun :=
  run.waiving (sourceWaivers (Style.rules.map (·.id)) parts).1

/-- The style check with what the blocks `parts` of the source `source` give besides the
text: the waivers in the source, and the findings about the source. A comment that is for
the checker and waives nothing gives one of these findings. -/
def withSource (run : StyleRun) (source : List Char) (parts : List Part) : StyleRun :=
  let (waivers, faults) := sourceWaivers (Style.rules.map (·.id)) parts
  { run.waiving waivers with source := sourceFindings source parts ++ faults }

/-- The blocks for which the source waives the rule with the id `rule`, in source order. -/
def waivedFor (run : StyleRun) (rule : String) : List ParaId :=
  ((run.waivers.filter (·.rule == rule)).map (·.target)).eraseDups

/-- The reason of the decision that opens a finding again. -/
def stillThere : String := "The next version of the text still has the finding."

/-- The style check of the next version of a document, whose current findings are `found`.
The log is the log of the version before it. A finding with the decision `fixed` that is
still a finding was not corrected, so it is open again: the style check makes this
decision. -/
def reopening (run : StyleRun) (found : List Finding) : StyleRun :=
  let again : List Disposition :=
    ((run.entriesOf found).filter (·.status == .fixed)).map fun entry =>
      { finding := entry.id, status := .open, blame := .open, reason := stillThere }
  { run with
    log := { run.log with dispositions := run.log.dispositions ++ again }
    decisions := again }

/-- The findings that the response lists among the current findings `entries`: each of them,
or the findings in the paragraphs that the caller chose. A finding about the document as a
whole is in no paragraph. -/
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

/-- One rule in a response: its id, its pack, its title, its severity, its budget, what the
style check did with it, and the blocks for which the source waives it. -/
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

/-- The line of text about the annotations in force: for each reader, in the order of the
names, the paragraphs. There is no line if no paragraph has an annotation in force. -/
def inForceLines (run : StyleRun) : List String := Wire.inForceLines run.inForce

/-- The number of lexicon entries with a part of speech that did not apply in each
paragraph: each such entry, if a paragraph with a word has no annotation in force. -/
def inactiveEntries (run : StyleRun) : Nat :=
  if !run.inForce.isEmpty && run.gaps.isEmpty then 0 else run.doc.lexicon.taggedCount

/-- The line of text about the lexicon entries with a part of speech that did not apply. With
an annotation in force for some paragraphs, the line names the other paragraphs. There is no
line when each such entry applied, or when the lexicon has none. -/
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

/-- The line of a report about the paragraphs with a word that no reading reads, or no
line. A version with no well-formed reading has no such line: the report says that it has no
reading, or it has the findings of each reading that is not well-formed. -/
def unreadLines (run : StyleRun) : List String :=
  match run.unread with
  | [] => []
  | gaps =>
    if run.readings.isEmpty then []
    else [s!"No well-formed reading reads {", ".intercalate (gaps.map (·.toString))}."]

/-- The line of a report about the paragraphs with a word and with no annotation in force,
or no line. -/
def gapLines (run : StyleRun) : List String :=
  match run.gaps with
  | [] => []
  | gaps => [s!"No syntax annotation is in force for {", ".intercalate (gaps.map (·.toString))}."]

/-- The annotation in force for each paragraph that has one, as a response has it. -/
def inForceJson (run : StyleRun) : Json := Wire.inForceJson run.inForce

/-- The lines of text about the rules that did not run or that ran without a layer. One line
names the rules of each state, so the text stays short when the rules are many.

A layer that the version has for some paragraphs and not for others has two lines: one for
the rules that do not read the layer in this build, and one, with the paragraphs that do
not have the layer, for the rules that read it. -/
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

/-- The line of text about the waivers of the source for the rules of the packs that run, or
no line. -/
def waiverLines (run : StyleRun) : List String :=
  match run.rules.flatMap fun rule =>
      (run.waivedFor rule.id).map fun id => s!"{rule.id} in {id}" with
  | [] => []
  | waived => [s!"Waived in the source: {", ".intercalate waived}."]

/-- The rules of the packs that run, each as `ruleJson` gives it. -/
def rulesJson (run : StyleRun) : Json :=
  Json.arr (run.packs.flatMap fun pack => pack.rules.map (run.ruleJson pack.name)).toArray

/-- The names of the packs that run. -/
def packsJson (run : StyleRun) : Json := Json.arr (run.packs.map fun pack => (pack.name : Json)).toArray

/-- The fields of a response that hold the result of the style rules on a document, whose
current findings are `entries`. -/
def fieldsOf (run : StyleRun) (entries : List Entry) : List (String × Json) :=
  findingsFields run.doc.blocks (run.listedOf entries) entries run.decisions ++
  [("packs", run.packsJson), ("rules", run.rulesJson),
   ("in_force", run.inForceJson),
   ("inactive_entries", run.inactiveEntries)]

end StyleRun

/-- The lines of text for the result of the style rules on a document, whose current
findings are `all`. -/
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

/-- The lines of text and the fields of a response for the result of the style rules on a
document, whose current findings are `found` (`StyleRun.current`). -/
def StyleRun.response (run : StyleRun) (found : List Finding) :
    List String × List (String × Json) :=
  let entries := run.entriesOf found
  (run.linesOf entries, run.fieldsOf entries)

/-- The lines of text for the result of the style rules on a document. -/
def StyleRun.lines (run : StyleRun) : List String := (run.response run.current).1

/-- The fields of a response that hold the result of the style rules on a document. -/
def StyleRun.fields (run : StyleRun) : List (String × Json) := (run.response run.current).2

/-- The registered source texts in the field `sources` of a request: for the citation key of
a source, its text. A request with no field `sources` has none. The texts are in the order of
their keys. -/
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

/-- The packs in the field `packs` of a request, in the order of the catalogue. A request
with no field `packs` names each pack. -/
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
