/-!
# The context of a unit or of a step

A text can suppose something for the sake of an argument. The unit that makes
the supposition opens a context, and the units and the steps that depend on
the supposition are in this context. Each other unit and step is in the root
context (the specification, section 7.4).
-/

namespace Baroco.Read

/-- The context of a unit or of a step. -/
inductive Ctx where
  /-- No supposition is open. -/
  | root
  /-- The supposition of a unit is open: the id of that unit. -/
  | within (unit : String)
  deriving DecidableEq, Repr

namespace Ctx

/-- The name on the wire of the context with no supposition. No unit has this id. -/
def rootName : String := "root"

/-- The name of a context on the wire. -/
def name : Ctx → String
  | .root => rootName
  | .within unit => unit

/-- The context with the name `name`. -/
def parse (name : String) : Ctx := if name == rootName then .root else .within name

end Ctx

end Baroco.Read
