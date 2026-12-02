import Baroco.Wire.Envelope

/-!
# The subcommands of `baroco`

Each tool of the MCP server is one subcommand with the same name.
-/

namespace Baroco

/-- The subcommands, in the order that `--help` and the MCP server list them. -/
def commands : List (String × Wire.Handler) := []

end Baroco
