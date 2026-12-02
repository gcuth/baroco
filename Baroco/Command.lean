import Baroco.Command.DocOpen
import Baroco.Command.DocRevise
import Baroco.Command.DocStatus
import Baroco.Command.FindingSet
import Baroco.Command.Guide
import Baroco.Command.Lexicon
import Baroco.Command.Obligations
import Baroco.Command.ReadingPut
import Baroco.Command.Report
import Baroco.Command.StyleCheck
import Baroco.Command.SyntaxPut
import Baroco.Command.Words

/-!
# The subcommands of `baroco`

Each tool of the MCP server is one subcommand with the same name.
-/

namespace Baroco

/--
The subcommands, in the order that `--help` and the MCP server list them.

`topics` are the texts that `guide` serves, and `version` is the version of the executable.
-/
def commands (topics : List Command.Topic) (version : String) : List (String × Wire.Handler) :=
  [("guide", Command.guide topics),
   ("doc_open", Command.docOpen),
   ("doc_revise", Command.docRevise),
   ("doc_status", Command.docStatus),
   ("words", Command.words),
   ("style_check", Command.styleCheck),
   ("lexicon", Command.lexicon),
   ("finding_set", Command.findingSet),
   ("report", Command.report version),
   ("syntax_put", Command.syntaxPut),
   ("obligations", Command.obligations),
   ("reading_put", Command.readingPut)]

end Baroco
