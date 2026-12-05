import Baroco.Lexicon.Lex
import Baroco.Read.Reading
import Baroco.Sort
import Baroco.Source.Sentence
import Baroco.Syntax.View

/-!
# The view of a document

The checks read a document as paragraphs. A paragraph has its block, its
words and its sentences. The style rules, the obligations and the checks of
a reading share this view.

A paragraph can have a parse: the syntax annotation of a reader that is in
force for the paragraph. Its sentences are then the sentences of the
annotation. Without a parse, they are the provisional sentences: a split by
end marks and a list of abbreviations, which can be wrong.

A view can have the reading of one reader: it is then the document as this
reader reads it. A style rule that a reading refines reads the answers of
this reading. A version can have more than one reading, so it can have more
than one view.

A count of words is a count of the words with a letter or a digit.
-/

namespace Baroco

open Baroco.Source

/-- A parse: the syntax annotation that is in force for a paragraph. -/
structure Parse where
  /-- The name of the reader who gave the annotation. -/
  reader : String
  /-- The typed rows of the annotation: the row of the word `n` is the item `n`. -/
  rows : List Syntax.Row
  deriving DecidableEq, Repr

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
  deriving DecidableEq, Repr

/-- A registered source text: the text of a source that a document cites, as the words that
a rule compares quoted words with. -/
structure SourceText where
  /-- The citation key of the source. -/
  key : String
  /-- The number of each word of the text that has a letter or a digit (`Word.code`), in
  text order. -/
  words : List Nat
  deriving DecidableEq, Repr

/-- What a check sees of a document. -/
structure Doc where
  /-- The paragraphs, in text order. -/
  paras : List Para
  /-- The lexicon. -/
  lexicon : Lexicon
  /-- The reading of one reader, if the view is the document as this reader reads it. -/
  reading : Option Read.Reading := none
  /-- The registered source texts: the texts of some sources that the document cites. -/
  sources : List SourceText := []
  /-- The obligations of the document, if the view holds them (`Oblig.held`). They are a
  function of the paragraphs and of the lexicon: a view with other paragraphs holds none. -/
  raised : Option Oblig.Raised := none
  deriving DecidableEq, Repr

/-- The registered source text for a citation key and the characters of its text. The text
is cut into words as a document is. -/
def SourceText.of (key : String) (text : List Char) : SourceText :=
  { key
    words := (segment text).flatMap fun block =>
      (block.words.filter Word.isLexical).map (·.code) }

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
      quotedFrom (if word.isMark '"' || word.isMark '“' then some word.index else none) rest
    | some first =>
      if word.isMark '"' || word.isMark '”' then
        ⟨first + 1, word.index⟩ :: quotedFrom none rest
      else quotedFrom opened rest

/-- The provisional sentences of a block: the split at the end marks, for a paragraph with no
syntax annotation in force. -/
private def provisional (abbreviations : List Nat) (block : Block) (words : List Word) :
    List Span :=
  sentences abbreviations.contains words (standIns block words)

/-- The document for some blocks and a lexicon. `parses` holds the syntax annotation in
force for each block that has one. -/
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

/-- The document without its syntax annotations: each paragraph has no parse, and its
sentences are the provisional sentences. The view keeps its reading, and it holds no
obligations: they are those of other sentences. -/
def Doc.plain (doc : Doc) : Doc :=
  { doc with
    raised := none
    paras := doc.paras.map fun para =>
      { para with parse := none, sentences := provisional (doc.lexicon.formCodes abbreviationClass) para.block para.words } }

/-- The document with no syntax annotation of the paragraph `id`: this paragraph has its
provisional sentences. The view holds no obligations. -/
def Doc.plainAt (doc : Doc) (id : ParaId) : Doc :=
  { doc with
    raised := none
    paras := doc.paras.map fun para =>
      if para.block.id == id then
        { para with parse := none, sentences := provisional (doc.lexicon.formCodes abbreviationClass) para.block para.words }
      else para }

/-- The document as a reader reads it: the view with the reading `reading`. -/
def Doc.readBy (doc : Doc) (reading : Read.Reading) : Doc := { doc with reading := some reading }

/-- The answer of the reading of the view to the obligation with the key `key`: the body of
the answer, without its alternatives. There is none if the view has no reading, or if the
reading has no answer or gives a reason for no answer. -/
def Doc.answerTo (doc : Doc) (key : Oblig.Key) : Option Read.Body :=
  doc.reading.bind fun reading => (reading.answers.lookup key).bind (·.body)

/-- The chain of a word in the view of a reader: the chain of the reading with a mention that
has the word or, if there is none, the chain that the answer of the reading to the obligation
of the kind `REF` at the word names. A view with no reading has no chain. -/
def Doc.chainAt (doc : Doc) (para : ParaId) (word : Nat) : Option Read.Chain :=
  doc.reading.bind fun reading =>
    (reading.chains.find? fun chain => chain.mentions.any fun mention =>
      mention.para == para && mention.span.start ≤ word && word < mention.span.stop) <|>
    (match doc.answerTo ⟨para, .ref, word⟩ with
     | some (.reference (.chain id) _) => reading.chains.find? (·.id == id)
     | _ => none)

/-- The text of the words of a span of a paragraph, or no text for an empty span or for a
span that is not inside the paragraph. The paragraph has its words, so the block is not cut
into words one more time (`Block.quoteIn`). -/
def Para.quote (para : Para) (span : Span) : String :=
  ((para.block.quoteIn para.words span).map String.ofList).getD ""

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

/-- The syntax annotation in force for the paragraph `para`, if it has one. -/
def Doc.parseOf (doc : Doc) (para : ParaId) : Option Parse :=
  (doc.paras.find? (·.block.id == para)).bind (·.parse)

/-- Are the words `span` of the paragraph `para` all quoted: inside one quotation of the
paragraph? -/
def Doc.isQuoted (doc : Doc) (para : ParaId) (span : Span) : Bool :=
  doc.paras.any fun item =>
    item.block.id == para && item.quoted.any fun quotation =>
      quotation.start ≤ span.start && span.stop ≤ quotation.stop

/-- One sentence of a paragraph, with its words. -/
structure Sentence where
  /-- The words of the sentence, as a span of the paragraph. -/
  span : Span
  /-- The words of the sentence. -/
  words : List Word

namespace Sentence

/-- The words of a sentence that have a letter or a digit. -/
def lexical (sentence : Sentence) : List Word := sentence.words.filter Word.isLexical

/-- The number of words of a sentence. A punctuation mark is not a word here. -/
def length (sentence : Sentence) : Nat := sentence.lexical.length

/-- Does the sentence end in a question mark? The marks that end the sentence are read from
its last word back: closing quotation marks, closing brackets and end marks. -/
def isQuestion (sentence : Sentence) : Bool :=
  (sentence.words.reverse.takeWhile fun word => joinsEnd word.chars).any (·.isMark '?')

/-- Does the sentence ask a question: it has a word, and it ends in a question mark? Such a
sentence raises an obligation of the kind `QUEST` at its first word. -/
def asks (sentence : Sentence) : Bool := sentence.length != 0 && sentence.isQuestion

/-- Does the sentence end in an end mark? Words with no end mark, such as a title, are not
a sentence for a rule about short sentences. -/
def hasEnd (sentence : Sentence) : Bool :=
  (sentence.words.reverse.takeWhile fun word => joinsEnd word.chars).any fun word =>
    isEndMark word.chars

end Sentence

/-- The sentences of a paragraph, each with its words. -/
def Para.sentenceWords (para : Para) : List Sentence :=
  para.sentences.map fun span =>
    { span, words := (para.words.drop span.start).take (span.stop - span.start) }

end Baroco
