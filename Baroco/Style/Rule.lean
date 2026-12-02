import Baroco.Lexicon.Lex
import Baroco.Report.Finding
import Baroco.Sort
import Baroco.Source.Sentence
import Baroco.Syntax.View

/-!
# Style rules

A style rule is a total function from a document to hits, with a line of
configuration: its id, its title, the layers that it needs, its severity and
its repairs. A hit points at the words that break the rule.

A rule does not read code or mathematics: they are opaque spans with no
words. A rule also does not read the inside of a quotation or of a block
quotation, if the rule does not say otherwise.

An author can waive a rule for one block in the source. The rule then leaves
out its hits in this block.

Some rules of the specification list more than one layer. Such a rule runs
when the layers that it needs are present. Each other layer of its list
refines the result, and a report names the refining layers that were absent.

A paragraph can have a parse: the syntax annotation of a reader that is in
force for the paragraph. Its sentences are then the sentences of the
annotation. A finding rests on an annotation if the rule does not give its
hit for the document without the annotations. Such a finding names the reader
of the annotation.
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

/-- Each layer that a rule can need, in the order of the layers. -/
def Needs.all : List Needs := [.words, .syntax, .reading, .markdown]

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

/-- A budget: the number of hits that a rule permits in a document. -/
inductive Budget where
  /-- At most `limit` hits in a document. -/
  | count (limit : Nat)
  /-- At most `limit` hits for each `per` words of the document. -/
  | rate (limit per : Nat)
  /-- At most `limit` hits for each `per` clauses of the paragraphs with a syntax annotation
  in force. -/
  | share (limit per : Nat)
  deriving DecidableEq, Repr

/--
The number of hits that a budget permits in a document of `words` words and
`clauses` clauses. A budget for each number of clauses is the same in words:
`1 for each 10 clauses` permits 1 hit in a text of 10 clauses and 2 hits in a
text of 11 clauses.

A rate permits `limit × words / per` hits, rounded up: the budget `1 for each
200 words` permits 1 hit in a text of 150 words and 2 hits in a text of 250
words. A rule is over its budget when `hits × per > limit × words`, apart from
the rounding.
-/
def Budget.allowed (budget : Budget) (words clauses : Nat) : Nat :=
  match budget with
  | .count limit => limit
  | .rate limit per => if per == 0 then 0 else (limit * words + per - 1) / per
  | .share limit per => if per == 0 then 0 else (limit * clauses + per - 1) / per

/-- A budget in words, such as `2 for each document`. -/
def Budget.describe : Budget → String
  | .count limit => s!"{limit} for each document"
  | .rate limit per => s!"{limit} for each {per} words"
  | .share limit per => s!"{limit} for each {per} clauses"

/-- A parse: the syntax annotation that is in force for a paragraph. -/
structure Parse where
  /-- The name of the reader who gave the annotation. -/
  reader : String
  /-- The typed rows of the annotation: the row of the word `n` is the item `n`. -/
  rows : List Syntax.Row

/-- One paragraph, with its words and its sentences. -/
structure Para where
  /-- The block. -/
  block : Block
  /-- The words of the block. -/
  words : List Word
  /-- The sentences of the block: spans that cover the words in order. With a parse, these
  are the sentences of the annotation. Without one, they are the provisional sentences. -/
  sentences : List Span
  /-- The syntax annotation in force for the block, if the block has one. -/
  parse : Option Parse := none
  /-- The quoted words of the block: the words between two quotation marks, and each word of
  a block quotation. A rule does not read them, if the rule does not say otherwise. -/
  quoted : List Span := []
  /-- The ids of the rules that the source waives for the block. Such a rule leaves out its
  hits in the block. -/
  waived : List String := []

/-- What a rule sees of a document. -/
structure Doc where
  /-- The paragraphs, in text order. -/
  paras : List Para
  /-- The lexicon. -/
  lexicon : Lexicon

/-- The name of the class of the lexicon that holds the abbreviations. A full stop after
one of them does not end a sentence. -/
def abbreviationClass : String := "abbreviation"

/--
The quoted words of some words: for each pair of quotation marks, the words
between them. `opened` is the number of the mark that is open.

A quotation mark is the straight double mark, which opens and closes, or one
of the two curly double marks. A mark with no partner quotes nothing, so that
a missing mark does not hide the rest of a paragraph. A single quotation mark
is not read as a mark of a quotation, because it can be an apostrophe.
-/
private def quotedFrom (opened : Option Nat) : List Word → List Span
  | [] => []
  | word :: rest =>
    match opened with
    | none =>
      quotedFrom (if word.form == "\"" || word.form == "“" then some word.index else none) rest
    | some first =>
      if word.form == "\"" || word.form == "”" then
        ⟨first + 1, word.index⟩ :: quotedFrom none rest
      else quotedFrom opened rest

/-- The provisional sentences of a block: the split at the end marks, for a paragraph with no
syntax annotation in force. -/
private def provisional (lexicon : Lexicon) (block : Block) (words : List Word) : List Span :=
  sentences (lexicon.has abbreviationClass) words (standIns block words)

/-- The document for some blocks and a lexicon. `parses` holds the syntax annotation in
force for each block that has one. -/
def Doc.of (blocks : List Block) (lexicon : Lexicon) (parses : List (ParaId × Parse) := []) :
    Doc :=
  { paras := blocks.map fun block =>
      let words := block.words
      let parse := parses.lookup block.id
      { block, words, parse
        sentences := match parse with
          | some found => Syntax.sentenceSpans found.rows
          | none => provisional lexicon block words
        quoted := if block.kind == .quote then [⟨0, words.length⟩] else quotedFrom none words }
    lexicon }

/-- The document without its syntax annotations: each paragraph has no parse, and its
sentences are the provisional sentences. -/
def Doc.plain (doc : Doc) : Doc :=
  { doc with paras := doc.paras.map fun para =>
      { para with parse := none, sentences := provisional doc.lexicon para.block para.words } }

/-- The row of the word with the number `word` in the syntax annotation in force for the
paragraph, if the paragraph has one. -/
def Para.rowOf (para : Para) (word : Nat) : Option Syntax.Row :=
  para.parse.bind fun found => Syntax.rowAt found.rows word

/-- The reader of the syntax annotation in force for a paragraph. -/
def Doc.readerOf (doc : Doc) (para : ParaId) : Option String :=
  (doc.paras.find? (·.block.id == para)).bind fun found => found.parse.map (·.reader)

/-- The readers with a syntax annotation in force in the document, in the order of their
names. -/
def Doc.readers (doc : Doc) : List String :=
  sortBy (· < ·) ((doc.paras.filterMap fun para => para.parse.map (·.reader)).eraseDups)

/-- The document with the waivers of the source. Each waiver is the id of a rule and the
block for which the source waives the rule. -/
def Doc.waiving (doc : Doc) (waivers : List (String × ParaId)) : Doc :=
  { doc with paras := doc.paras.map fun para =>
      { para with waived := (waivers.filter (·.2 == para.block.id)).map (·.1) } }

/-- Does the source waive the rule with the id `rule` for the block `para`? -/
def Doc.waives (doc : Doc) (rule : String) (para : ParaId) : Bool :=
  doc.paras.any fun item => item.block.id == para && item.waived.contains rule

/-- The blocks of a document, in text order. -/
def Doc.blocks (doc : Doc) : List Block := doc.paras.map (·.block)

/-- The number of words of a document. A punctuation mark is not a word here. -/
def Doc.wordCount (doc : Doc) : Nat :=
  (doc.paras.map fun para => Source.wordCount para.words).sum

/-- The number of words of the paragraphs that have a syntax annotation in force. A
punctuation mark is not a word here. -/
def Doc.parsedWordCount (doc : Doc) : Nat :=
  ((doc.paras.filter (·.parse.isSome)).map fun para => Source.wordCount para.words).sum

/-- The number of clauses of the paragraphs that have a syntax annotation in force. -/
def Doc.clauseCount (doc : Doc) : Nat :=
  (doc.paras.map fun para =>
    ((para.parse.map fun parse => (Syntax.clauseHeads parse.rows).length).getD 0)).sum

/-- The flag of a finding whose hit depends on the analysis of a word: a live alternative
of the word removes the hit. -/
def analysisDependent : String := "analysis-dependent"

/-- The analyses of a paragraph that its reader gave as live alternatives: for each live
alternative of each word, the word, and the rows with the alternative in the place of the
head and the relation of the word. The validation of an annotation makes sure that these
rows are a tree with one root for each sentence. -/
def Parse.alternatives (parse : Parse) : List (Syntax.Row × List Syntax.Row) :=
  parse.rows.flatMap fun row =>
    (row.alts.filter (·.live)).map fun alt =>
      (row, parse.rows.map fun other =>
        if other.word == row.word then { other with head := alt.head, relation := alt.relation }
        else other)

/-- One place where a rule gives a hit. -/
structure Hit where
  /-- The paragraph. -/
  para : ParaId
  /-- The words. -/
  span : Span
  /-- The class or the pattern that the words match. -/
  why : String
  /-- The reaction to this hit, when it is not the reaction of the rule: some rules have a
  second reaction for the hits of one kind. The budget of the rule does not count such a
  hit. -/
  severity : Option Severity := none
  deriving DecidableEq, Repr

/-- The hits in text order: by paragraph, then by the first word, then by the word after the
last word. Hits with one span keep their order. -/
def inTextOrder (doc : Doc) (hits : List Hit) : List Hit :=
  doc.paras.flatMap fun para =>
    sortBy (·.span.isBefore ·.span) (hits.filter (·.para == para.block.id))

/-- A style rule. -/
structure Rule where
  /-- The id of the rule, such as `STY-W02`. -/
  id : String
  /-- The name of the rule, with a capital letter, such as `Stock vocabulary`. -/
  title : String
  /-- The layers that the rule needs. Without one of them, the rule does not run. -/
  needs : List Needs
  /-- The layers that refine the rule: with one of them, the rule gives a narrower or a more
  complete result. Without it, the rule runs and the report says so. -/
  refines : List Needs := []
  /-- The refining layers that this build reads for the rule. A layer of `refines` that is
  not here does not change the result yet, so the rule runs without it in each document. -/
  built : List Needs := []
  /-- The reaction to a hit. -/
  severity : Severity
  /-- Ways to repair a hit. -/
  repairs : List String
  /-- The budget of the rule. A rule with no budget permits no hit. -/
  budget : Option Budget := none
  /-- The hits of the rule in a document, in any order. -/
  detect : Doc → List Hit
  /-- Does the rule read the inside of a quotation? A rule about the characters of the
  document does. Each other rule leaves out a hit whose words are all quoted: the words are
  not the words of the author. -/
  inQuotations : Bool := false
  /-- Is the rule off when the owner gives no setting for it? A setting can turn it on. -/
  off : Bool := false
  /-- The reasons for a finding about the document as a whole. Such a finding has no place.
  A reason does not change when the text changes in a way that keeps the fault, so the
  finding keeps its key. -/
  detectWhole : Doc → List String := fun _ => []

/-- Does this build read the syntax layer for the rule, where a paragraph has an annotation
in force? -/
def Rule.readsSyntax (rule : Rule) : Bool :=
  rule.needs.contains .syntax || rule.built.contains .syntax

/-- Are the words of the hit all quoted: inside one quotation of their paragraph? -/
def Doc.isQuoted (doc : Doc) (hit : Hit) : Bool :=
  doc.paras.any fun para =>
    para.block.id == hit.para && para.quoted.any fun quotation =>
      quotation.start ≤ hit.span.start && hit.span.stop ≤ quotation.stop

/-- The hits that a rule finds in a document, in text order. A hit whose words are all quoted
is left out, if the rule does not read quotations. -/
def Rule.found (rule : Rule) (doc : Doc) : List Hit :=
  let found := rule.detect doc
  inTextOrder doc (if rule.inQuotations then found else found.filter (!doc.isQuoted ·))

/-- The hits of a rule in a document, in text order: the hits that the rule finds, without
the hits in a block for which the source waives the rule. A hit that a waiver leaves out is
no finding, and it does not count for a budget. -/
def Rule.hits (rule : Rule) (doc : Doc) : List Hit :=
  (rule.found doc).filter fun hit => !doc.waives rule.id hit.para

/--
The hits of a rule that depend on the analysis, each with a word whose live
alternative removes the hit.

A paragraph with a syntax annotation in force has one analysis for each live
alternative of one of its words (`Parse.alternatives`). A hit depends on the
analysis if the rule gives it for the paragraph alone, and does not give it
for the paragraph alone with one of these analyses. A hit that only an
alternative gives is no hit of the rule. A rule that does not read the syntax
layer has no such hit.
-/
def Rule.unstable (rule : Rule) (doc : Doc) : List (Hit × Syntax.Row) :=
  if !rule.readsSyntax then [] else
    doc.paras.flatMap fun para =>
      match para.parse with
      | none => []
      | some parse =>
        let alone (rows : List Syntax.Row) : List Hit :=
          rule.hits { doc with paras := [{ para with parse := some { parse with rows } }] }
        match parse.alternatives with
        | [] => []
        | alternatives =>
          let given := alone parse.rows
          alternatives.flatMap fun (word, rows) =>
            let other := alone rows
            (given.filter (!other.contains ·)).map (·, word)

/-- A rule that reads the sentences. With a syntax annotation in force, these are the
sentences of the annotation. Without one, they are the provisional sentences. So the syntax
layer refines the rule, and this build reads the layer for it. -/
def onSentences (rule : Rule) : Rule :=
  { rule with refines := .syntax :: rule.refines, built := .syntax :: rule.built }

/-- A pack: a list of rules with a name. A caller can choose the packs that run. -/
structure Pack where
  /-- The name of the pack, such as `tropes`. -/
  name : String
  /-- The rules of the pack, in the order of the specification, appendix A. -/
  rules : List Rule

/--
The finding for a hit of a rule.

The message names the rule and says which class or pattern the words match. It
does not repeat the words: the place of the finding gives them.

For a rule with a budget, `over` holds the number of the hit among the `total`
hits of the document. The message gives these numbers. The evidence gives only
the budget, so the key of the finding stays the same when another hit of the
document changes.

`reader` is the reader on whose syntax annotation the hit rests, if it rests
on one. The finding names this reader.

`alternatives` holds the forms of the words whose live alternative removes
the hit (`Rule.unstable`). With one such word or more, the finding has the
flag `analysis-dependent`, and the message names the words. The flag and the
message are not in the key of a finding, so the finding keeps its id.
-/
def Rule.finding (rule : Rule) (over : Option (Nat × Nat × Budget)) (hit : Hit)
    (reader : Option String := none) (alternatives : List String := []) : Finding :=
  let counted := match over with
    | some (number, total, budget) =>
      s!" This is hit {number} of {total}; the budget is {budget.describe}."
    | none => ""
  let dependent :=
    if alternatives.isEmpty then ""
    else
      " The hit is not there with the alternative analysis of " ++
      " or ".intercalate (alternatives.map fun form => s!"\"{form}\"") ++ "."
  { check := rule.id
    severity := (hit.severity.getD rule.severity).toReport
    place := some { para := hit.para, span := hit.span }
    message := s!"{rule.title} ({hit.why}).{counted}{dependent}"
    evidence := [("rule", .text rule.title), ("why", .text hit.why)] ++
      (over.map fun (_, _, budget) => ("budget", Datum.text budget.describe)).toList
    repairs := rule.repairs
    readers := reader.toList
    flags := if alternatives.isEmpty then [] else [analysisDependent] }

/-- The findings for some hits of a rule with a budget that permits `allowed` of the `total`
hits that the budget counts. `seen` is the number of counted hits before these hits, and
`found` gives the finding for a hit, with its number if the budget counts it. -/
private def overBudget (budget : Budget) (allowed total : Nat)
    (found : Option (Nat × Nat × Budget) → Hit → Finding) : Nat → List Hit → List Finding
  | _, [] => []
  | seen, hit :: rest =>
    if hit.severity.isSome then
      found none hit :: overBudget budget allowed total found seen rest
    else
      let number := seen + 1
      (if number > allowed then [found (some (number, total, budget)) hit] else []) ++
        overBudget budget allowed total found number rest

/-- The finding of a rule about the document as a whole, for the reason `why`. -/
def Rule.wholeFinding (rule : Rule) (why : String) : Finding :=
  { check := rule.id
    severity := rule.severity.toReport
    place := none
    message := s!"{rule.title} ({why})."
    evidence := [("rule", .text rule.title), ("why", .text why)]
    repairs := rule.repairs }

/--
The findings of one rule in a document: the findings in words, in text order,
and then the findings about the document as a whole.

A rule with a budget gives a finding for each hit over the budget: the hits
after the first hits of the text that the budget permits. The budget counts
only the hits with the reaction of the rule. A hit with a severity of its own
is always a finding. A rule that needs the syntax layer reads only the
paragraphs with an annotation in force, so a budget for a number of words
counts the words of these paragraphs.

A finding of a hit that depends on the analysis has the flag
`analysis-dependent` (`Rule.unstable`).

A finding rests on a syntax annotation if the rule does not give its hit for
the document without the annotations (`Doc.plain`). Such a finding names the
reader of the annotation in force for its paragraph. A finding about the
document as a whole that the rule does not give without the annotations names
each reader with an annotation in force. Each other finding names no reader,
so it is the same finding before and after a reader gives an annotation.
-/
def Rule.findings (rule : Rule) (doc : Doc) : List Finding :=
  let hits := rule.hits doc
  let plain := if doc.readers.isEmpty then none else some doc.plain
  let known := (plain.map rule.hits).getD []
  let readerOf (hit : Hit) : Option String :=
    if plain.isSome && !known.contains hit then doc.readerOf hit.para else none
  let unstable := rule.unstable doc
  let found (over : Option (Nat × Nat × Budget)) (hit : Hit) : Finding :=
    let words := ((unstable.filter (·.1 == hit)).map fun (_, word) =>
      (word.word, word.form)).eraseDups
    rule.finding over hit (readerOf hit) (words.map (·.2))
  let words := if rule.needs.contains .syntax then doc.parsedWordCount else doc.wordCount
  let inWords := match rule.budget with
    | none => hits.map (found none)
    | some budget =>
      overBudget budget (budget.allowed words doc.clauseCount)
        (hits.filter (·.severity.isNone)).length found 0 hits
  inWords ++ (rule.detectWhole doc).map fun why =>
    { rule.wholeFinding why with
      readers :=
        if plain.any fun bare => !(rule.detectWhole bare).contains why then doc.readers
        else [] }

/-- Is the finding `first` before the finding `second` in one paragraph? The order is the
text order of their spans, then the order of their check ids. -/
private def isBefore (first second : Finding) : Bool :=
  let span (finding : Finding) : Span := (finding.place.map (·.span)).getD ⟨0, 0⟩
  (span first).isBefore (span second) ||
  (span first == span second && first.check < second.check)

/-- The findings in words among `found`, in text order: by paragraph, then by the first word,
then by the word after the last word, then by the check id. Two findings with one place and
one check keep their order. -/
def placedInOrder (doc : Doc) (found : List Finding) : List Finding :=
  doc.paras.flatMap fun para =>
    sortBy isBefore (found.filter fun finding => finding.place.any (·.para == para.block.id))

/-- The findings of some rules in a document. The findings in words are first, in text
order. The findings about the document as a whole are last, in the order of the rules. -/
def findings (rules : List Rule) (doc : Doc) : List Finding :=
  let all := rules.flatMap (·.findings doc)
  placedInOrder doc all ++ all.filter (·.place.isNone)

/-- What the owner changes for one rule. A field with no value keeps what the rule has. -/
structure Setting where
  /-- The reaction to a hit. -/
  severity : Option Severity := none
  /-- The budget. -/
  budget : Option Budget := none
  /-- `true` turns the rule off, and `false` turns it on. -/
  off : Option Bool := none
  deriving DecidableEq, Repr

/-- The settings of the owner: for the id of a rule, what changes. -/
abbrev Settings := List (String × Setting)

/-- The settings of both. For a rule that both name, the later setting replaces the fields
that it gives and keeps the others. -/
def mergeSettings (earlier later : Settings) : Settings :=
  let merged := earlier.map fun (id, setting) =>
    match later.lookup id with
    | some change =>
      (id, { severity := change.severity <|> setting.severity
             budget := change.budget <|> setting.budget
             off := change.off <|> setting.off : Setting })
    | none => (id, setting)
  merged ++ later.filter fun (id, _) => !earlier.any (·.1 == id)

/-- Is the rule off? A setting of the owner for the rule decides. With no such setting, a
rule is off only if it is off by default. -/
def isOff (settings : Settings) (rule : Rule) : Bool :=
  ((settings.lookup rule.id).bind (·.off)).getD rule.off

/-- The rule with the severity `chosen` for each hit. A hit that had a severity of its own
keeps one, so the budget still does not count it. -/
private def withSeverity (rule : Rule) (chosen : Severity) : Rule :=
  { rule with
    severity := chosen
    detect := fun doc => (rule.detect doc).map fun hit =>
      { hit with severity := hit.severity.map fun _ => chosen } }

/-- The rules with the settings applied: a rule that is off is not in the result, and the
other rules have the severity and the budget of their setting. A severity of the owner is
the severity of each finding of the rule. -/
def configure (rules : List Rule) (settings : Settings) : List Rule :=
  (rules.filter fun rule => !isOff settings rule).map fun rule =>
    match settings.lookup rule.id with
    | some setting =>
      let graded := (setting.severity.map (withSeverity rule)).getD rule
      { graded with budget := setting.budget <|> rule.budget }
    | none => rule

end Baroco.Style
