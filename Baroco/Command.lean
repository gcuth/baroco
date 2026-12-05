import Baroco.Command.BlindPacket
import Baroco.Command.Certify
import Baroco.Command.Check
import Baroco.Command.Diff
import Baroco.Command.DocOpen
import Baroco.Command.DocRevise
import Baroco.Command.DocStatus
import Baroco.Command.FindingSet
import Baroco.Command.Guide
import Baroco.Command.IntentPut
import Baroco.Command.Job
import Baroco.Command.Lexicon
import Baroco.Command.Obligations
import Baroco.Command.ReaderState
import Baroco.Command.ReadingPut
import Baroco.Command.Report
import Baroco.Command.SourcePut
import Baroco.Command.StyleCheck
import Baroco.Command.SyntaxParse
import Baroco.Command.SyntaxPut
import Baroco.Command.Words

/-!
# The subcommands of `baroco`

Each tool of the MCP server is one subcommand with the same name.
-/

namespace Baroco

/-- The texts of `kit/` that the executable has. -/
structure Kit where
  /-- The usage text. -/
  usage : String
  /-- The protocol text of a blind reader. -/
  readBlind : String
  /-- The protocol text of a syntax reader. -/
  annotateSyntax : String
  /-- The protocol text of a reader who gives the forms of the propositions. -/
  formalise : String
  /-- The protocol text of a reader who reviews the forms of another reader. -/
  reviewForms : String
  /-- The protocol text of the decisions about the findings. -/
  triage : String
  /-- The protocol text of a revision. -/
  revise : String

/-- The texts that `guide` serves, in the order of its list: the usage text, and then the
protocol texts in the order of the work on a document. -/
def Kit.topics (kit : Kit) : List Command.Topic :=
  [{ name := "usage", text := kit.usage },
   { name := "read-blind", text := kit.readBlind },
   { name := "annotate-syntax", text := kit.annotateSyntax },
   { name := "formalise", text := kit.formalise },
   { name := "review-forms", text := kit.reviewForms },
   { name := "triage", text := kit.triage },
   { name := "revise", text := kit.revise }]

/--
The subcommands, in the order that `--help` and the MCP server list them.

`kit` has the texts of `kit/`, and `version` is the version of the executable.
-/
def commands (kit : Kit) (version : String) : List (String × Wire.Handler) :=
  [("guide", Command.guide kit.topics),
   ("doc_open", Command.docOpen),
   ("doc_revise", Command.docRevise),
   ("doc_status", Command.docStatus),
   ("words", Command.words),
   ("style_check", Command.styleCheck),
   ("lexicon", Command.lexicon),
   ("finding_set", Command.findingSet),
   ("report", Command.report version),
   ("syntax_put", Command.syntaxPut),
   ("syntax_parse", Command.syntaxParse),
   ("obligations", Command.obligations),
   ("blind_packet", Command.blindPacket kit.readBlind),
   ("reading_put", Command.readingPut),
   ("intent_put", Command.intentPut),
   ("source_put", Command.sourcePut),
   ("diff", Command.diff),
   ("check", Command.check),
   ("reader_state", Command.readerState),
   ("certify", Command.certify version),
   ("job", Command.job)]

end Baroco
