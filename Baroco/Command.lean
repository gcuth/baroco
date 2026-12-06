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
# Subcommands of `baroco`

Every tool of the MCP server is a subcommand of the same name.
-/

namespace Baroco

/-- Texts of `kit/` that the executable carries. -/
structure Kit where
  /-- The usage text. -/
  usage : String
  /-- Protocol for a blind reader. -/
  readBlind : String
  /-- Protocol for a syntax reader. -/
  annotateSyntax : String
  /-- Protocol for a reader who writes the forms of the propositions. -/
  formalise : String
  /-- Protocol for a reader who reviews another reader's forms. -/
  reviewForms : String
  /-- Protocol for deciding what to do about findings. -/
  triage : String
  /-- Protocol for revising a document. -/
  revise : String

/-- Topics that `guide` serves, in the order it lists them: the usage text first, then the
protocols in the order that work on a document follows. -/
def Kit.topics (kit : Kit) : List Command.Topic :=
  [{ name := "usage", text := kit.usage },
   { name := "read-blind", text := kit.readBlind },
   { name := "annotate-syntax", text := kit.annotateSyntax },
   { name := "formalise", text := kit.formalise },
   { name := "review-forms", text := kit.reviewForms },
   { name := "triage", text := kit.triage },
   { name := "revise", text := kit.revise }]

/--
The subcommands and their handlers, in the order that `--help` and the MCP
server list them.

`kit` holds the texts of `kit/`, and `version` is the version of the executable.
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
