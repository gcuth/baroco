import Baroco.Report.Waiver
import Baroco.Style.Pack
import Baroco.Wire.Lexicon
import Baroco.Wire.Log

/-!
# Style checks in a response

A response that holds style findings also lists the rules, so a reader sees
which rules ran and which did not run. A rule does not run when a layer that
it needs is absent. A rule that ran names the layers that refine it and that
are absent: its result is then an approximation. A rule also names the blocks
for which the source waives it: the rule leaves out its hits in these blocks.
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

/-- The layers that this build gives to a rule. The segmenter reads the Markdown structure of
each document, so this layer is present with the words. -/
def presentLayers : List Needs := [.words, .markdown]

/-- The first layer that a rule needs and that is absent. -/
def missingLayer (rule : Rule) : Option Needs := rule.needs.find? (!presentLayers.contains ·)

/-- The rules that can run: the rules that need no absent layer. -/
def runnable (rules : List Rule) : List Rule := rules.filter (missingLayer · |>.isNone)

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

namespace StyleRun

/-- The rules of the packs that run. -/
def rules (run : StyleRun) : List Rule := run.packs.flatMap (·.rules)

/-- The rules that are not off, with the severity and the budget of their setting. -/
def active (run : StyleRun) : List Rule := configure run.rules run.settings

/-- The rules that ran: the active rules that need no absent layer. -/
def ran (run : StyleRun) : List Rule := runnable run.active

/-- The current findings, each with its id and state from the log: the findings in words in
text order, then the findings about the source, then the findings of the style rules about
the document as a whole. -/
def entries (run : StyleRun) : List Entry :=
  let style := findings run.ran run.doc
  run.log.record run.doc.blocks <|
    style.filter (·.place.isSome) ++ run.source ++ style.filter (·.place.isNone)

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

/-- The style check of the next version of a document. The log is the log of the version
before it. A finding with the decision `fixed` that is still a finding was not corrected, so
it is open again: the style check makes this decision. -/
def reopening (run : StyleRun) : StyleRun :=
  let again : List Disposition := (run.entries.filter (·.status == .fixed)).map fun entry =>
    { finding := entry.id, status := .open, blame := .open, reason := stillThere }
  { run with
    log := { run.log with dispositions := run.log.dispositions ++ again }
    decisions := again }

/-- The findings that the response lists: each current finding, or the findings in the
paragraphs that the caller chose. A finding about the document as a whole is in no
paragraph. -/
def listed (run : StyleRun) : List Entry :=
  match run.only with
  | none => run.entries
  | some ids => run.entries.filter fun entry => entry.finding.place.any (ids.contains ·.para)

/-- What the style check did with a rule. -/
def stateOf (run : StyleRun) (rule : Rule) : RuleState :=
  if isOff run.settings rule then .off
  else match missingLayer rule with
    | some layer => .notRun layer
    | none => .ran (rule.refines.filter (!presentLayers.contains ·))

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

/-- The lines of text about the rules that did not run or that ran without a layer. One line
names the rules of each state, so the text stays short when the rules are many. -/
def stateLines (run : StyleRun) : List String :=
  let line (label : String) (holds : RuleState → Bool) : List String :=
    match (run.rules.filter fun rule => holds (run.stateOf rule)).map (·.id) with
    | [] => []
    | ids => [s!"{label}: {", ".intercalate ids}."]
  line "Off" (· == .off) ++
  (Needs.all.flatMap fun layer =>
    line s!"Not run, because the layer {needsName layer} is absent" (· == .notRun layer)) ++
  (Needs.all.flatMap fun layer =>
    line s!"Run without the layer {needsName layer}" fun state => match state with
      | .ran without => without.contains layer
      | _ => false)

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

/-- The line of text about the packs that run and have no rule in this build, or no line. -/
def emptyPackLines (run : StyleRun) : List String :=
  match (run.packs.filter (·.rules.isEmpty)).map (·.name) with
  | [] => []
  | [name] => [s!"The pack {name} has no rule in this build."]
  | names => [s!"The packs {" and ".intercalate names} have no rule in this build."]

/-- The fields of a response that hold the result of the style rules on a document. -/
def fields (run : StyleRun) : List (String × Json) :=
  findingsFields run.doc.blocks run.listed run.entries run.decisions ++
  [("packs", run.packsJson), ("rules", run.rulesJson),
   ("inactive_entries", run.doc.lexicon.taggedCount)]

end StyleRun

/-- The line of text about the lexicon entries with a part of speech, which do not apply
without a syntax annotation. There is no line when the lexicon has no such entry. -/
def inactiveLines (lexicon : Lexicon) : List String :=
  match lexicon.taggedCount with
  | 0 => []
  | 1 => ["1 lexicon entry with a part of speech did not apply: it needs the layer syntax."]
  | count =>
    [s!"{count} lexicon entries with a part of speech did not apply: they need the layer syntax."]

/-- The lines of text for the result of the style rules on a document. -/
def StyleRun.lines (run : StyleRun) : List String :=
  let entries := run.listed
  let stillOpen := (entries.filter (·.status == .open)).length
  let chosen : List ParaId := match run.only with
    | none => []
    | some ids => (run.doc.blocks.map fun block => block.id).filter ids.contains
  let places :=
    if run.only.isNone then ""
    else s!" in {", ".intercalate (chosen.map fun id => id.toString)}"
  let aboutSource := (entries.filter fun entry => run.source.contains entry.finding).length
  let fromRules := entries.length - aboutSource
  (if run.source.isEmpty then []
   else [s!"Source: {aboutSource} finding{if aboutSource == 1 then "" else "s"}."]) ++
  [s!"Style: {fromRules} finding{if fromRules == 1 then "" else "s"}{places} from " ++
   s!"{run.ran.length} rule{if run.ran.length == 1 then "" else "s"}" ++
   (if stillOpen == entries.length then "." else s!"; {stillOpen} open.")] ++
  findingsLines run.doc.blocks entries ++
  (match run.decisions.map fun decision => findingId decision.finding with
   | [] => []
   | again => [s!"Open again, because the text still has the fault: {", ".intercalate again}."]) ++
  run.stateLines ++ run.waiverLines ++
  run.emptyPackLines ++
  inactiveLines run.doc.lexicon

/-- A list of names for a message: `"a", "b" or "c"`. -/
private def alternatives (names : List String) : String :=
  let quoted := names.map fun name => s!"\"{name}\""
  match quoted.reverse with
  | [] => ""
  | [only] => only
  | last :: before => s!"{", ".intercalate before.reverse} or {last}"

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
