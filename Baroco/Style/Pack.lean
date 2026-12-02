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

end Baroco.Style
