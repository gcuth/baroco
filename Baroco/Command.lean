import Baroco.Command.DocOpen
import Baroco.Command.FindingSet
import Baroco.Command.Guide
import Baroco.Command.StyleCheck
import Baroco.Command.Words

/-!
# The subcommands of `baroco`

Each tool of the MCP server is one subcommand with the same name.
-/

namespace Baroco

/--
The subcommands, in the order that `--help` and the MCP server list them.

`topics` are the texts that `guide` serves.
-/
def commands (topics : List Command.Topic) : List (String × Wire.Handler) :=
  [("guide", Command.guide topics),
   ("doc_open", Command.docOpen),
   ("words", Command.words),
   ("style_check", Command.styleCheck),
   ("finding_set", Command.findingSet)]

end Baroco
