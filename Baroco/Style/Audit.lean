import Baroco.Doc
import Baroco.Lexicon.Audit

/-!
# Clarity audit

A rule cannot flag a word that nobody has classified. The `clarity` rules read two classes
that the lexicon audit asks about: `animate` for verbs, and `nominal` for nouns that look like
nominalisations. They also read the part of speech of each word, so they need a syntax
annotation.

The pack is certified for a document only if its rules could flag every word they ask about:
every paragraph that contains a word has a syntax annotation in force, and every verb and noun
that the audit asks about has a decision. The other packs read classes with closed lists, so
they need no audit.
-/

namespace Baroco.Style

open Baroco.Source

/-- Name of the pack that needs the audit. -/
def auditedPack : String := "clarity"

/-- What the `clarity` audit finds in a document. -/
structure ClarityAudit where
  /-- The verbs with no decision on the class `animate`. -/
  verbs : List Undecided
  /-- The nouns that look like nominalisations, with no decision on the class `nominal`. -/
  nouns : List Undecided
  /-- Paragraphs that contain a word but have no syntax annotation in force, in text order. -/
  bare : List ParaId
  /-- Whether any paragraph has a syntax annotation in force. -/
  parsed : Bool
  deriving DecidableEq, Repr

/-- Runs the `clarity` audit on a document. -/
def clarityAudit (doc : Doc) : ClarityAudit :=
  let rowsOf (para : ParaId) : Option (List Syntax.Row) :=
    (doc.paras.find? (·.block.id == para)).bind fun found => found.parse.map (·.rows)
  { verbs := undecidedVerbs doc.lexicon doc.blocks rowsOf
    nouns := undecidedNouns doc.lexicon doc.blocks rowsOf
    bare := (doc.paras.filter fun para => !para.words.isEmpty && para.parse.isNone).map
      (·.block.id)
    parsed := doc.paras.any (·.parse.isSome) }

/-- Reasons why the `clarity` pack is not certified for the document: an audit list is not
empty, or a paragraph that contains a word has no annotation in force. -/
def ClarityAudit.reasons (audit : ClarityAudit) : List String :=
  let bare := audit.bare.map (·.toString)
  (if audit.verbs.isEmpty && audit.nouns.isEmpty then []
   else ["the lists of the audit are not empty"]) ++
  (if !audit.parsed then ["no paragraph has a syntax annotation in force"]
   else if bare.isEmpty then []
   else [s!"{", ".intercalate bare} {if bare.length == 1 then "has" else "have"} no syntax " ++
         "annotation in force"])

/-- Whether the `clarity` pack is certified for the document. -/
def ClarityAudit.certifies (audit : ClarityAudit) : Bool := audit.reasons.isEmpty

end Baroco.Style
