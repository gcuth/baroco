import Baroco.Style.Pack
import Baroco.Wire.Lexicon
import Baroco.Wire.Log

/-!
# Style checks in a response

A response that holds style findings also lists the rules, so a reader sees
which rules ran and which did not run. A rule does not run when a layer that
it needs is absent.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Style

/-- The name of a layer that a rule can need. -/
def needsName : Needs → String
  | .words => "words"
  | .syntax => "syntax"
  | .reading => "reading"
  | .markdown => "markdown"

/-- The layers that this build gives to a rule. -/
def presentLayers : List Needs := [.words]

/-- The first layer that a rule needs and that is absent. -/
def missingLayer (rule : Rule) : Option Needs := rule.needs.find? (!presentLayers.contains ·)

/-- The rules that can run: the rules that need no absent layer. -/
def runnable (rules : List Rule) : List Rule := rules.filter (missingLayer · |>.isNone)

/--
A style check: the rules of the executable, the settings of the owner, the
document, and the findings log.
-/
structure StyleRun where
  /-- The rules of the executable. -/
  rules : List Rule
  /-- The settings of the owner. -/
  settings : Settings
  /-- The document. -/
  doc : Doc
  /-- The findings log. -/
  log : Log

namespace StyleRun

/-- The rules that are not off, with the severity and the budget of their setting. -/
def active (run : StyleRun) : List Rule := configure run.rules run.settings

/-- The rules that ran: the active rules that need no absent layer. -/
def ran (run : StyleRun) : List Rule := runnable run.active

/-- The current findings, each with its id and state from the log. -/
def entries (run : StyleRun) : List Entry := run.log.record (findings run.ran run.doc)

/-- One rule in a response: its id, its title, its severity, its budget, and whether it
ran. -/
def ruleJson (run : StyleRun) (rule : Rule) : Json :=
  let shown := ((configure [rule] run.settings).head?).getD rule
  let status : List (String × Json) :=
    if isOff run.settings rule.id then [("status", "off")]
    else match missingLayer rule with
      | none => [("status", "run")]
      | some layer => [("status", "not-run"), ("needs", needsName layer)]
  Json.mkObj <|
    [("id", (rule.id : Json)), ("title", rule.title), ("severity", severityName shown.severity)] ++
    (shown.budget.map fun budget => ("budget", budgetJson budget)).toList ++ status

/-- The line of text for a rule that did not run, and no line for a rule that ran. -/
def idleLine (run : StyleRun) (rule : Rule) : Option String :=
  if isOff run.settings rule.id then some s!"{rule.id} is off."
  else (missingLayer rule).map fun layer =>
    s!"{rule.id} did not run: it needs the layer {needsName layer}."

/-- The fields of a response that hold the result of the style rules on a document. -/
def fields (run : StyleRun) : List (String × Json) :=
  findingsFields (run.doc.paras.map (·.block)) run.entries ++
  [("rules", Json.arr (run.rules.map run.ruleJson).toArray),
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
  let entries := run.entries
  let stillOpen := (entries.filter (·.status == .open)).length
  [s!"Style: {entries.length} finding{if entries.length == 1 then "" else "s"} from " ++
   s!"{run.ran.length} rule{if run.ran.length == 1 then "" else "s"}" ++
   (if stillOpen == entries.length then "." else s!"; {stillOpen} open.")] ++
  findingsLines entries ++ run.rules.filterMap run.idleLine ++ inactiveLines run.doc.lexicon

end Baroco.Wire
