import Baroco.Style.Pack.Estimative
import Baroco.Style.Pack.Format
import Baroco.Style.Pack.Tropes

/-!
# The catalogue of style rules

The specification, section 12.6, names five packs. Each rule of the executable
is in one of them. A caller can choose the packs that run.

The rules of the pack `clarity` need a syntax annotation or a reading, and the
rules of the pack `scholarly` need the Markdown structure. A pack with no rule
in this build runs nothing, and each response says so.
-/

namespace Baroco.Style

/-- The pack `clarity`. -/
def Pack.clarity : Pack := { name := "clarity", rules := [] }

/-- The pack `scholarly`. -/
def Pack.scholarly : Pack := { name := "scholarly", rules := [] }

/-- The packs, in the order of the specification, section 12.6. -/
def packs : List Pack :=
  [Pack.tropes, Pack.clarity, Pack.format, Pack.estimative, Pack.scholarly]

/-- Each style rule of the executable, in the order of the packs. -/
def rules : List Rule := packs.flatMap (·.rules)

end Baroco.Style
