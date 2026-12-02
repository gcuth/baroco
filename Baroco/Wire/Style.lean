import Baroco.Style.Pack
import Baroco.Wire.Finding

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

/-- The fields of a response that hold the result of the style rules on a document. -/
def styleFields (rules : List Rule) (doc : Doc) : List (String × Json) :=
  findingsFields (doc.paras.map (·.block)) (findings (runnable rules) doc) ++
  [("rules", Json.arr (rules.map ruleJson).toArray)]

/-- The lines of text for the result of the style rules on a document. -/
def styleLines (rules : List Rule) (doc : Doc) : List String :=
  let found := findings (runnable rules) doc
  let idle := rules.filter (missingLayer · |>.isSome)
  [s!"Style: {found.length} finding{if found.length == 1 then "" else "s"} from " ++
   s!"{(runnable rules).length} rule{if (runnable rules).length == 1 then "" else "s"}."] ++
  findingsLines found ++
  idle.map fun rule =>
    s!"{rule.id} did not run: it needs the layer {(missingLayer rule).map needsName |>.getD ""}."

end Baroco.Wire
