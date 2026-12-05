import Baroco.Doc
import Baroco.Lexicon.Audit

/-!
# The audit of the pack `clarity`

A rule cannot flag a word that nobody classified (the specification, section
12.2). The rules of the pack `clarity` read two classes that the audit of the
lexicon asks about: `animate`, for the verbs, and `nominal`, for the nouns
that look like nominalisations. They read the part of speech of a word too,
so they need a syntax annotation.

The pack is certified for a document only if its rules can flag each word
that they ask about: each paragraph with a word has a syntax annotation in
force, and each verb and each noun that the audit asks about has a decision.
The other packs read classes with closed lists, and need no audit.
-/

namespace Baroco.Style

open Baroco.Source

/-- The name of the pack that needs the audit. -/
def auditedPack : String := "clarity"

/-- What the audit of the pack `clarity` finds in a document. -/
structure ClarityAudit where
  /-- The verbs with no decision on the class `animate`. -/
  verbs : List Undecided
  /-- The nouns that look like nominalisations, with no decision on the class `nominal`. -/
  nouns : List Undecided
  /-- The paragraphs with a word and with no syntax annotation in force, in text order. -/
  bare : List ParaId
  /-- Does a paragraph have a syntax annotation in force? -/
  parsed : Bool
  deriving DecidableEq, Repr

/-- The audit of the pack `clarity` for a document. -/
def clarityAudit (doc : Doc) : ClarityAudit :=
  let rowsOf (para : ParaId) : Option (List Syntax.Row) :=
    (doc.paras.find? (·.block.id == para)).bind fun found => found.parse.map (·.rows)
  { verbs := undecidedVerbs doc.lexicon doc.blocks rowsOf
    nouns := undecidedNouns doc.lexicon doc.blocks rowsOf
    bare := (doc.paras.filter fun para => !para.words.isEmpty && para.parse.isNone).map
      (·.block.id)
    parsed := doc.paras.any (·.parse.isSome) }

/-- The reasons why the pack `clarity` is not certified for the document: a list of the audit
is not empty, or a paragraph with a word has no annotation in force. -/
def ClarityAudit.reasons (audit : ClarityAudit) : List String :=
  let bare := audit.bare.map (·.toString)
  (if audit.verbs.isEmpty && audit.nouns.isEmpty then []
   else ["the lists of the audit are not empty"]) ++
  (if !audit.parsed then ["no paragraph has a syntax annotation in force"]
   else if bare.isEmpty then []
   else [s!"{", ".intercalate bare} {if bare.length == 1 then "has" else "have"} no syntax " ++
         "annotation in force"])

/-- Is the pack `clarity` certified for the document? -/
def ClarityAudit.certifies (audit : ClarityAudit) : Bool := audit.reasons.isEmpty

end Baroco.Style
