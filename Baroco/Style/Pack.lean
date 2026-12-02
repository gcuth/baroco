import Baroco.Style.Pack.Estimative
import Baroco.Style.Pack.Format
import Baroco.Style.Pack.Tropes

/-!
# The catalogue of style rules

Each rule of the executable is in this catalogue.
-/

namespace Baroco.Style

/-- Each style rule of the executable, in the order of the catalogue. -/
def rules : List Rule := Pack.tropes ++ Pack.format ++ Pack.estimative

end Baroco.Style
