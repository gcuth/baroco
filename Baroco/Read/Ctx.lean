/-!
# Contexts

A text can suppose something for the sake of argument. The unit that makes the
supposition opens a context, and every unit and step that depends on the
supposition lies inside it. All other units and steps are in the root context.
-/

namespace Baroco.Read

/-- The context of a unit or of a step. -/
inductive Ctx where
  /-- No supposition is open. -/
  | root
  /-- The supposition made by the unit with this id is open. -/
  | within (unit : String)
  deriving DecidableEq, Repr

namespace Ctx

/-- Wire name of the root context. No unit has this id. -/
def rootName : String := "root"

/-- Wire name of a context: `root`, or the id of the unit that opens it. -/
def name : Ctx → String
  | .root => rootName
  | .within unit => unit

/-- Parses a wire name into a context. -/
def parse (name : String) : Ctx := if name == rootName then .root else .within name

end Ctx

end Baroco.Read
