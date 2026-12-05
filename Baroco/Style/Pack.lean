import Baroco.Report.Waiver
import Baroco.Style.Pack.Clarity
import Baroco.Style.Pack.Estimative
import Baroco.Style.Pack.Format
import Baroco.Style.Pack.Scholarly
import Baroco.Style.Pack.Tropes

/-!
# The catalogue of style rules

The specification, section 12.6, names five packs. Each rule of the executable
is in one of them. A caller can choose the packs that run.
-/

namespace Baroco.Style

/-- The packs, in the order of the specification, section 12.6. -/
def packs : List Pack :=
  [Pack.tropes, Pack.clarity, Pack.format, Pack.estimative, Pack.scholarly]

/-- Each style rule of the executable, in the order of the packs. -/
def rules : List Rule := packs.flatMap (·.rules)

/-- The document with the waivers in the source with the blocks `parts`: a rule leaves out
its hits in a block for which the source waives it. -/
def waived (doc : Doc) (parts : List Source.Part) : Doc :=
  doc.waiving ((Report.sourceWaivers (rules.map (·.id)) parts).1.map fun waiver =>
    (waiver.rule, waiver.target))

/-- The ids of the rules of the pack `pack` that fail for a version: the rules that run and
give one finding or more, in the order of the pack. `readings` are the well-formed readings
of the version. A finding in a block for which the source waives the rule is no finding,
and a hit inside the budget of its rule is none. -/
def failing (settings : Settings) (doc : Doc) (readings : List Read.Reading) (pack : String) :
    List String :=
  let ofPack := (packs.filter (·.name == pack)).flatMap (·.rules)
  ((running settings ofPack doc readings).filter fun rule =>
    !(rule.findingsWith doc readings).isEmpty).map (·.id)

/-- The ids of the rules that do not run for a version, in the order of the packs: a rule
that is off, and a rule that needs a layer that the version does not have. -/
def idle (settings : Settings) (doc : Doc) (readings : List Read.Reading) : List String :=
  let ran := (running settings rules doc readings).map (·.id)
  (rules.map (·.id)).filter (!ran.contains ·)

end Baroco.Style
