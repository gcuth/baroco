import Baroco.Report.Waiver
import Baroco.Style.Pack.Clarity
import Baroco.Style.Pack.Estimative
import Baroco.Style.Pack.Format
import Baroco.Style.Pack.Scholarly
import Baroco.Style.Pack.Tropes

/-!
# Style rule catalogue

Every style rule belongs to one of five packs: `tropes`, `clarity`, `format`, `estimative`
and `scholarly`. A caller can choose which packs run.
-/

namespace Baroco.Style

/-- The five packs. Their order fixes the order of `rules`. -/
def packs : List Pack :=
  [Pack.tropes, Pack.clarity, Pack.format, Pack.estimative, Pack.scholarly]

/-- Every style rule, pack by pack. -/
def rules : List Rule := packs.flatMap (·.rules)

/-- Applies to the document the waivers written in the source, whose blocks are `parts`, so
that a rule drops its hits in every block where the source waives it. -/
def waived (doc : Doc) (parts : List Source.Part) : Doc :=
  doc.waiving ((Report.sourceWaivers (rules.map (·.id)) parts).1.map fun waiver =>
    (waiver.rule, waiver.target))

/-- The ids of the rules in `pack` that fail for a version: those that run and report at
least one finding, in pack order. `readings` are the well-formed readings of the version.
Neither a waived hit nor a hit within the budget of its rule counts as a finding. -/
def failing (settings : Settings) (doc : Doc) (readings : List Read.Reading) (pack : String) :
    List String :=
  let ofPack := (packs.filter (·.name == pack)).flatMap (·.rules)
  ((running settings ofPack doc readings).filter fun rule =>
    !(rule.findingsWith doc readings).isEmpty).map (·.id)

/-- The ids of the rules that do not run for a version, in pack order: rules that are off,
and rules that need a layer the version lacks. -/
def idle (settings : Settings) (doc : Doc) (readings : List Read.Reading) : List String :=
  let ran := (running settings rules doc readings).map (·.id)
  (rules.map (·.id)).filter (!ran.contains ·)

end Baroco.Style
