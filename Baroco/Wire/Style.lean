import Baroco.Style.Pack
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

/-- The name of the reaction to a hit of a rule. -/
def severityName : Style.Severity → String
  | .ban => "ban"
  | .warn => "warn"
  | .note => "note"

/-- The layers that this build gives to a rule. -/
def presentLayers : List Needs := [.words]

/-- The first layer that a rule needs and that is absent. -/
def missingLayer (rule : Rule) : Option Needs := rule.needs.find? (!presentLayers.contains ·)

/-- The rules that can run: the rules that need no absent layer. -/
def runnable (rules : List Rule) : List Rule := rules.filter (missingLayer · |>.isNone)

/-- One rule in a response: its id, its title, its severity, and whether it ran. -/
def ruleJson (rule : Rule) : Json :=
  Json.mkObj <|
    [("id", (rule.id : Json)), ("title", rule.title), ("severity", severityName rule.severity)] ++
    match missingLayer rule with
    | none => [("status", "run")]
    | some layer => [("status", "not-run"), ("needs", needsName layer)]

/-- The current findings of the style rules on a document, each with its id and state from
the log. -/
def styleEntries (rules : List Rule) (doc : Doc) (log : Log) : List Entry :=
  log.record (findings (runnable rules) doc)

/-- The fields of a response that hold the result of the style rules on a document. -/
def styleFields (rules : List Rule) (doc : Doc) (log : Log) : List (String × Json) :=
  findingsFields (doc.paras.map (·.block)) (styleEntries rules doc log) ++
  [("rules", Json.arr (rules.map ruleJson).toArray),
   ("inactive_entries", doc.lexicon.taggedCount)]

/-- The line of text about the lexicon entries with a part of speech, which do not apply
without a syntax annotation. There is no line when the lexicon has no such entry. -/
def inactiveLines (lexicon : Lexicon) : List String :=
  match lexicon.taggedCount with
  | 0 => []
  | 1 => ["1 lexicon entry with a part of speech did not apply: it needs the layer syntax."]
  | count =>
    [s!"{count} lexicon entries with a part of speech did not apply: they need the layer syntax."]

/-- The lines of text for the result of the style rules on a document. -/
def styleLines (rules : List Rule) (doc : Doc) (log : Log) : List String :=
  let entries := styleEntries rules doc log
  let stillOpen := (entries.filter (·.status == .open)).length
  let idle := rules.filter (missingLayer · |>.isSome)
  [s!"Style: {entries.length} finding{if entries.length == 1 then "" else "s"} from " ++
   s!"{(runnable rules).length} rule{if (runnable rules).length == 1 then "" else "s"}" ++
   (if stillOpen == entries.length then "." else s!"; {stillOpen} open.")] ++
  findingsLines entries ++
  (idle.map fun rule =>
    s!"{rule.id} did not run: it needs the layer {(missingLayer rule).map needsName |>.getD ""}.") ++
  inactiveLines doc.lexicon

end Baroco.Wire
