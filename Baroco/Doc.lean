import Baroco.Lexicon.Lex
import Baroco.Read.Reading
import Baroco.Sort
import Baroco.Source.Sentence
import Baroco.Syntax.View

/-!
# Document view

Checks see a document as a list of paragraphs, each with its block, its words
and its sentences. Style rules, obligations and reading checks all share this
view.

A paragraph can carry a parse: the syntax annotation in force for it. Its
sentences then come from the annotation. Without a parse they are the
provisional sentences, split at end marks with the help of a list of
abbreviations, and they can be wrong.

A view can also carry one reader's reading, and then shows the document as
that reader reads it. A style rule that a reading refines uses that reading's
answers. A version can have several readings, and so several views.

Word counts include only words that contain a letter or a digit.
-/

namespace Baroco

open Baroco.Source

/-- A parse: the syntax annotation in force for a paragraph. -/
structure Parse where
  /-- Name of the reader who wrote the annotation. -/
  reader : String
  /-- Typed rows of the annotation; item `n` is the row of word `n`. -/
  rows : List Syntax.Row
  deriving DecidableEq, Repr

/-- A paragraph with its words and sentences. -/
structure Para where
  /-- The block. -/
  block : Block
  /-- The words of the block. -/
  words : List Word
  /-- Sentences of the block, as spans that cover the words in order. With a parse they come
  from the annotation; otherwise they are the provisional sentences. -/
  sentences : List Span
  /-- The syntax annotation in force for the block, if any. -/
  parse : Option Parse := none
  /-- Quoted words of the block: words between two quotation marks, and every word of a block
  quotation. Rules skip them unless they say otherwise. -/
  quoted : List Span := []
  /-- Ids of the rules that the source waives for the block. Such a rule drops its hits in the
  block. -/
  waived : List String := []
  deriving DecidableEq, Repr

/-- A registered source text: the text of a cited source, as words that a rule can compare
quoted words with. -/
structure SourceText where
  /-- Citation key of the source. -/
  key : String
  /-- Code (`Word.code`) of every word in the text that contains a letter or a digit, in text
  order. -/
  words : List Nat
  deriving DecidableEq, Repr

/-- What a check sees of a document. -/
structure Doc where
  /-- The paragraphs, in text order. -/
  paras : List Para
  /-- The lexicon. -/
  lexicon : Lexicon
  /-- One reader's reading, if the view shows the document as that reader reads it. -/
  reading : Option Read.Reading := none
  /-- Registered source texts for some of the sources that the document cites. -/
  sources : List SourceText := []
  /-- The document's obligations, if the view holds them (`Oblig.held`). They depend on the
  paragraphs and the lexicon, so a view whose paragraphs change holds none. -/
  raised : Option Oblig.Raised := none
  deriving DecidableEq, Repr

/-- Builds the registered source text for a citation key from the characters of its text,
which is cut into words the same way as a document. -/
def SourceText.of (key : String) (text : List Char) : SourceText :=
  { key
    words := (segment text).flatMap fun block =>
      (block.words.filter Word.isLexical).map (·.code) }

/-- Name of the lexicon class that holds abbreviations. A full stop after one of them does
not end a sentence. -/
def abbreviationClass : String := "abbreviation"

/--
Quoted spans among some words: for every pair of quotation marks, the words
between them. `opened` is the index of the open mark, if any.

A quotation mark is the straight double mark, which both opens and closes, or
one of the two curly double marks. An unpaired mark quotes nothing, so that a
missing mark does not hide the rest of a paragraph. Single quotation marks are
ignored, because they can be apostrophes.
-/
private def quotedFrom (opened : Option Nat) : List Word → List Span
  | [] => []
  | word :: rest =>
    match opened with
    | none =>
      quotedFrom (if word.isMark '"' || word.isMark '“' then some word.index else none) rest
    | some first =>
      if word.isMark '"' || word.isMark '”' then
        ⟨first + 1, word.index⟩ :: quotedFrom none rest
      else quotedFrom opened rest

/-- Provisional sentences of a block, split at end marks, for a paragraph with no syntax
annotation in force. -/
private def provisional (abbreviations : List Nat) (block : Block) (words : List Word) :
    List Span :=
  sentences abbreviations.contains words (standIns block words)

/-- Builds the view of some blocks under a lexicon. `parses` maps every block that has a
syntax annotation in force to that annotation. -/
def Doc.of (blocks : List Block) (lexicon : Lexicon) (parses : List (ParaId × Parse) := []) :
    Doc :=
  let abbreviations := lexicon.formCodes abbreviationClass
  { paras := blocks.map fun block =>
      let words := block.words
      let parse := parses.lookup block.id
      { block, words, parse
        sentences := match parse with
          | some found => Syntax.sentenceSpans found.rows
          | none => provisional abbreviations block words
        quoted := if block.kind == .quote then [⟨0, words.length⟩] else quotedFrom none words }
    lexicon }

/-- Drops every syntax annotation, so every paragraph has its provisional sentences. The view
keeps its reading but holds no obligations, because those belong to the old sentences. -/
def Doc.plain (doc : Doc) : Doc :=
  { doc with
    raised := none
    paras := doc.paras.map fun para =>
      { para with parse := none, sentences := provisional (doc.lexicon.formCodes abbreviationClass) para.block para.words } }

/-- Drops the syntax annotation of paragraph `id`, which then has its provisional sentences.
The view holds no obligations. -/
def Doc.plainAt (doc : Doc) (id : ParaId) : Doc :=
  { doc with
    raised := none
    paras := doc.paras.map fun para =>
      if para.block.id == id then
        { para with parse := none, sentences := provisional (doc.lexicon.formCodes abbreviationClass) para.block para.words }
      else para }

/-- The document as a reader reads it: the view that carries `reading`. -/
def Doc.readBy (doc : Doc) (reading : Read.Reading) : Doc := { doc with reading := some reading }

/-- Body of the view's answer to the obligation `key`, without its alternatives. There is
none if the view has no reading, or if the reading has no answer or gives a reason for no
answer. -/
def Doc.answerTo (doc : Doc) (key : Oblig.Key) : Option Read.Body :=
  doc.reading.bind fun reading => (reading.answers.lookup key).bind (·.body)

/-- Chain of a word in a reader's view: the chain with a mention that contains the word or,
failing that, the chain named by the reading's answer to the `REF` obligation at the word. A
view with no reading has no chains. -/
def Doc.chainAt (doc : Doc) (para : ParaId) (word : Nat) : Option Read.Chain :=
  doc.reading.bind fun reading =>
    (reading.chains.find? fun chain => chain.mentions.any fun mention =>
      mention.para == para && mention.span.start ≤ word && word < mention.span.stop) <|>
    (match doc.answerTo ⟨para, .ref, word⟩ with
     | some (.reference (.chain id) _) => reading.chains.find? (·.id == id)
     | _ => none)

/-- Text of the words in a span of the paragraph, or the empty string for an empty span or
one outside the paragraph. Uses the paragraph's words, so the block is not cut into words
again (`Block.quoteIn`). -/
def Para.quote (para : Para) (span : Span) : String :=
  ((para.block.quoteIn para.words span).map String.ofList).getD ""

/-- Row of word number `word` in the syntax annotation in force for the paragraph, if there
is one. -/
def Para.rowOf (para : Para) (word : Nat) : Option Syntax.Row :=
  para.parse.bind fun found => Syntax.rowAt found.rows word

/-- The reader of the syntax annotation in force for a paragraph. -/
def Doc.readerOf (doc : Doc) (para : ParaId) : Option String :=
  (doc.paras.find? (·.block.id == para)).bind fun found => found.parse.map (·.reader)

/-- Readers with a syntax annotation in force anywhere in the document, sorted by name. -/
def Doc.readers (doc : Doc) : List String :=
  sortBy (· < ·) ((doc.paras.filterMap fun para => para.parse.map (·.reader)).eraseDups)

/-- Applies the source's waivers. Each waiver is a rule id and the block for which the source
waives that rule. -/
def Doc.waiving (doc : Doc) (waivers : List (String × ParaId)) : Doc :=
  { doc with paras := doc.paras.map fun para =>
      { para with waived := (waivers.filter (·.2 == para.block.id)).map (·.1) } }

/-- Whether the source waives rule `rule` for block `para`. -/
def Doc.waives (doc : Doc) (rule : String) (para : ParaId) : Bool :=
  doc.paras.any fun item => item.block.id == para && item.waived.contains rule

/-- The blocks of a document, in text order. -/
def Doc.blocks (doc : Doc) : List Block := doc.paras.map (·.block)

/-- Number of words in the document, not counting punctuation marks. -/
def Doc.wordCount (doc : Doc) : Nat :=
  (doc.paras.map fun para => Source.wordCount para.words).sum

/-- Number of words in the paragraphs with a syntax annotation in force, not counting
punctuation marks. -/
def Doc.parsedWordCount (doc : Doc) : Nat :=
  ((doc.paras.filter (·.parse.isSome)).map fun para => Source.wordCount para.words).sum

/-- Number of clauses in the paragraphs with a syntax annotation in force. -/
def Doc.clauseCount (doc : Doc) : Nat :=
  (doc.paras.map fun para =>
    ((para.parse.map fun parse => (Syntax.clauseHeads parse.rows).length).getD 0)).sum

/-- Analyses that the reader recorded as live alternatives. For every live alternative of
every word, returns the word's row and all rows with that word's head and relation replaced
by the alternative. Validation of the annotation ensures that these rows form a tree with one
root per sentence. -/
def Parse.alternatives (parse : Parse) : List (Syntax.Row × List Syntax.Row) :=
  parse.rows.flatMap fun row =>
    (row.alts.filter (·.live)).map fun alt =>
      (row, parse.rows.map fun other =>
        if other.word == row.word then { other with head := alt.head, relation := alt.relation }
        else other)

/-- The syntax annotation in force for the paragraph `para`, if it has one. -/
def Doc.parseOf (doc : Doc) (para : ParaId) : Option Parse :=
  (doc.paras.find? (·.block.id == para)).bind (·.parse)

/-- Whether the words of `span` in paragraph `para` all lie inside one quotation of the
paragraph. -/
def Doc.isQuoted (doc : Doc) (para : ParaId) (span : Span) : Bool :=
  doc.paras.any fun item =>
    item.block.id == para && item.quoted.any fun quotation =>
      quotation.start ≤ span.start && span.stop ≤ quotation.stop

/-- One sentence of a paragraph, with its words. -/
structure Sentence where
  /-- Position of the sentence, as a span of the paragraph. -/
  span : Span
  /-- The words of the sentence. -/
  words : List Word

namespace Sentence

/-- Words of the sentence that contain a letter or a digit. -/
def lexical (sentence : Sentence) : List Word := sentence.words.filter Word.isLexical

/-- Number of words in the sentence, not counting punctuation marks. -/
def length (sentence : Sentence) : Nat := sentence.lexical.length

/-- Whether the sentence ends in a question mark. The closing marks are read back from the
last word: closing quotation marks, closing brackets and end marks. -/
def isQuestion (sentence : Sentence) : Bool :=
  (sentence.words.reverse.takeWhile fun word => joinsEnd word.chars).any (·.isMark '?')

/-- Whether the sentence asks a question: it has at least one word and ends in a question
mark. Such a sentence raises a `QUEST` obligation at its first word. -/
def asks (sentence : Sentence) : Bool := sentence.length != 0 && sentence.isQuestion

/-- Whether the sentence ends in an end mark. Words with no end mark, such as a title, do not
count as a sentence for a rule about short sentences. -/
def hasEnd (sentence : Sentence) : Bool :=
  (sentence.words.reverse.takeWhile fun word => joinsEnd word.chars).any fun word =>
    isEndMark word.chars

end Sentence

/-- The sentences of a paragraph, each with its words. -/
def Para.sentenceWords (para : Para) : List Sentence :=
  para.sentences.map fun span =>
    { span, words := (para.words.drop span.start).take (span.stop - span.start) }

end Baroco
