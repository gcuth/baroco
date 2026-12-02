import Baroco.Lexicon.Lex
import Baroco.Report.Finding
import Baroco.Source.Sentence

/-!
# Style rules

A style rule is a total function from a document to hits, with a line of
configuration: its id, its title, the layers that it needs, its severity and
its repairs. A hit points at the words that break the rule.
-/

namespace Baroco.Style

open Baroco.Source
open Baroco.Report

/-- A layer that a rule can need. -/
inductive Needs where
  /-- Layer L1: words. -/
  | words
  /-- Layer L2: syntax. -/
  | syntax
  /-- Layers L3 to L5: a reading. -/
  | reading
  /-- The Markdown structure of layer L0. -/
  | markdown
  deriving DecidableEq, Repr

/-- The reaction to a hit of a rule. -/
inductive Severity where
  /-- The pattern is not permitted. A hit is an error. -/
  | ban
  /-- A hit probably needs a change. -/
  | warn
  /-- A hit is information. -/
  | note
  deriving DecidableEq, Repr

/-- The severity of the finding for a hit. -/
def Severity.toReport : Severity → Report.Severity
  | .ban => .error
  | .warn => .warn
  | .note => .note

/-- One paragraph, with its words and its sentences. -/
structure Para where
  /-- The block. -/
  block : Block
  /-- The words of the block. -/
  words : List Word
  /-- The sentences of the block: spans that cover the words in order. Without a syntax
  annotation, these are the provisional sentences. -/
  sentences : List Span

/-- What a rule sees of a document. -/
structure Doc where
  /-- The paragraphs, in text order. -/
  paras : List Para
  /-- The lexicon. -/
  lexicon : Lexicon

/-- The name of the class of the lexicon that holds the abbreviations. A full stop after
one of them does not end a sentence. -/
def abbreviationClass : String := "abbreviation"

/-- The document for some blocks and a lexicon. -/
def Doc.of (blocks : List Block) (lexicon : Lexicon) : Doc :=
  { paras := blocks.map fun block =>
      let words := block.words
      { block, words, sentences := sentences (lexicon.has abbreviationClass) words }
    lexicon }

/-- One place where a rule gives a hit. -/
structure Hit where
  /-- The paragraph. -/
  para : ParaId
  /-- The words. -/
  span : Span
  /-- The class or the pattern that the words match. -/
  why : String
  deriving DecidableEq, Repr

/-- A style rule. -/
structure Rule where
  /-- The id of the rule, such as `STY-W02`. -/
  id : String
  /-- The name of the rule, with a capital letter, such as `Stock vocabulary`. -/
  title : String
  /-- The layers that the rule needs. -/
  needs : List Needs
  /-- The reaction to a hit. -/
  severity : Severity
  /-- Ways to repair a hit. -/
  repairs : List String
  /-- The hits of the rule in a document, in text order. -/
  detect : Doc → List Hit

/-- The finding for a hit of a rule. -/
def Rule.finding (rule : Rule) (doc : Doc) (hit : Hit) : Finding :=
  let place : Place := { para := hit.para, span := hit.span }
  let quoted := (quote (doc.paras.map (·.block)) place).getD ""
  { check := rule.id
    severity := rule.severity.toReport
    place := some place
    message := s!"{rule.title}: \"{quoted}\" ({hit.why})."
    evidence := [("rule", .text rule.title), ("why", .text hit.why)]
    repairs := rule.repairs }

/-- Put a finding into a list that is in order of the first word, then of the check id. -/
private def insertFinding (finding : Finding) : List Finding → List Finding
  | [] => [finding]
  | other :: rest =>
    let start (f : Finding) : Nat := (f.place.map (·.span.start)).getD 0
    if start finding < start other || (start finding == start other && finding.check < other.check)
    then finding :: other :: rest
    else other :: insertFinding finding rest

/-- The findings of some rules in a document, in text order: by paragraph, then by the first
word, then by the check id. -/
def findings (rules : List Rule) (doc : Doc) : List Finding :=
  let all := rules.flatMap fun rule => (rule.detect doc).map (rule.finding doc)
  doc.paras.flatMap fun para =>
    (all.filter fun finding => finding.place.any (·.para == para.block.id)).foldr insertFinding []

end Baroco.Style
