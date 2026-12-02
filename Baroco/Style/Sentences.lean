import Baroco.Style.Rule

/-!
# Detectors that read sentences

The detectors here read the sentences of each paragraph. Without a syntax
annotation, these are the provisional sentences: a split by end marks and a
list of abbreviations, which can be wrong. A rule that uses one of these
detectors names the syntax layer as a layer that refines it, so each report
says that the rule ran without it.

A count of words is a count of the words with a letter or a digit.
-/

namespace Baroco.Style

open Baroco.Source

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

/-- The key of the first word of a sentence. -/
def opening (sentence : Sentence) : Option String := sentence.lexical.head?.map (·.key)

/-- The keys of the first two words of a sentence, if the sentence has two words. -/
def firstTwo (sentence : Sentence) : Option (String × String) :=
  match sentence.lexical with
  | first :: second :: _ => some (first.key, second.key)
  | _ => none

/-- Does the sentence end in a question mark? The marks that end the sentence are read from
its last word back: closing quotation marks, closing brackets and end marks. -/
def isQuestion (sentence : Sentence) : Bool :=
  (sentence.words.reverse.takeWhile fun word => joinsEnd word.form).any (·.form == "?")

/-- The largest number of words of a short sentence. -/
def shortLimit : Nat := 8

/-- Is the sentence short: does it have a word, and at most `shortLimit` words? -/
def isShort (sentence : Sentence) : Bool := 0 < sentence.length && sentence.length ≤ shortLimit

end Sentence

/-- The sentences of a paragraph, each with its words. -/
def Para.sentenceWords (para : Para) : List Sentence :=
  para.sentences.map fun span =>
    { span, words := (para.words.drop span.start).take (span.stop - span.start) }

/-- The maximal runs of sentences that follow each other and have one key. -/
private def runs {κ : Type} [BEq κ] (key : Sentence → κ) (sentences : List Sentence) :
    List (List Sentence) :=
  sentences.splitBy fun first second => key first == key second

/-- The span from the first word of the first sentence of a run to the last word of its last
sentence. -/
private def spanOf (first : Sentence) (rest : List Sentence) : Span :=
  ⟨first.span.start, ((rest.getLast?.getD first).span.stop)⟩

/-- Does the first word of the sentence belong to the class `name` of the lexicon? -/
private def opensWith (lexicon : Lexicon) (name : String) (sentence : Sentence) : Bool :=
  sentence.opening.any (lexicon.has name)

/-! ## Sentences that open with a denial, then a short sentence -/

/-- The smallest number of sentences that open with a denial. -/
def denialRun : Nat := 2

/-- The hits for the run of sentences `previous` and the runs after it. A hit is a run of
sentences that open with a denial, with the short sentence after it. -/
private def countdownFrom (lexicon : Lexicon) (para : ParaId) (previous : List Sentence) :
    List (List Sentence) → List Hit
  | [] => []
  | run :: rest =>
    let here : List Hit := match previous.head?, run.head? with
      | some first, some next =>
        if opensWith lexicon "denial" first && previous.length ≥ denialRun && next.isShort then
          [{ para, span := ⟨first.span.start, next.span.stop⟩
             why := s!"{previous.length} sentences that open with a denial, then a short " ++
                    "sentence" }]
        else []
      | _, _ => []
    here ++ countdownFrom lexicon para run rest

/-- The hits of the countdown of denials: two sentences or more in a row that open with a
word of the class `denial`, then a short sentence that does not. -/
def countdown (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    countdownFrom doc.lexicon para.block.id []
      (runs (opensWith doc.lexicon "denial") para.sentenceWords)

/-! ## A question, then a short sentence -/

/-- The hits for the sentence `previous` and the sentences after it. -/
private def answeredFrom (para : ParaId) (previous : Sentence) : List Sentence → List Hit
  | [] => []
  | sentence :: rest =>
    let here : List Hit :=
      if previous.isQuestion && !sentence.isQuestion && sentence.isShort then
        [{ para, span := ⟨previous.span.start, sentence.span.stop⟩
           why := s!"a question, then a sentence of at most {Sentence.shortLimit} words" }]
      else []
    here ++ answeredFrom para sentence rest

/-- The hits of the question that is answered at once: a sentence that ends in a question
mark, then a short sentence that is not a question, in one paragraph. -/
def answered (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.sentenceWords with
    | [] => []
    | first :: rest => answeredFrom para.block.id first rest

/-! ## Sentences with the same first two words -/

/-- The smallest number of sentences in a row that make a repeated pattern. -/
def repeatRun : Nat := 3

/-- The hits of repeated openings: three sentences or more in a row, in one paragraph, with
the same first two words. -/
def repeatedOpenings (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    (runs Sentence.firstTwo para.sentenceWords).filterMap fun run =>
      match run with
      | first :: rest =>
        match first.firstTwo with
        | some (one, two) =>
          if run.length ≥ repeatRun then
            some { para := para.block.id, span := spanOf first rest
                   why := s!"{run.length} sentences open with \"{one} {two}\"" }
          else none
        | none => none
      | [] => none

/-! ## Semicolons in one sentence -/

/-- The smallest number of semicolons that make a chain. -/
def semicolonRun : Nat := 2

/-- The hits of semicolon chains: a sentence with two semicolons or more. -/
def semicolonChains (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    para.sentenceWords.filterMap fun sentence =>
      let count := (sentence.words.filter (·.form == ";")).length
      if count ≥ semicolonRun then
        some { para := para.block.id, span := sentence.span
               why := s!"{count} semicolons in one sentence" }
      else none

/-! ## Sentences or paragraphs that open with ordinals -/

/-- The hits in one paragraph: three sentences or more in a row that open with a word of the
class `ordinal`. -/
private def ordinalSentences (lexicon : Lexicon) (para : Para) : List Hit :=
  (runs (opensWith lexicon "ordinal") para.sentenceWords).filterMap fun run =>
    match run with
    | first :: rest =>
      if opensWith lexicon "ordinal" first && run.length ≥ repeatRun then
        some { para := para.block.id, span := spanOf first rest
               why := s!"{run.length} sentences open with an ordinal" }
      else none
    | [] => none

/-- The first word of a paragraph, if it is a word of the class `ordinal` and opens the
first sentence. -/
private def openingOrdinal (lexicon : Lexicon) (para : Para) : Option Word :=
  (para.sentenceWords.head?.bind (·.lexical.head?)).filter fun word =>
    lexicon.has "ordinal" word.form

/-- The hits of paragraphs: three paragraphs or more in a row that open with an ordinal. The
hit is the ordinal of the first of these paragraphs. -/
private def ordinalParagraphs (doc : Doc) : List Hit :=
  (doc.paras.splitBy fun first second =>
    (openingOrdinal doc.lexicon first).isSome == (openingOrdinal doc.lexicon second).isSome
  ).filterMap fun run =>
    match run.head?, run.head?.bind (openingOrdinal doc.lexicon) with
    | some para, some word =>
      if run.length ≥ repeatRun then
        some { para := para.block.id, span := ⟨word.index, word.index + 1⟩
               why := s!"{run.length} paragraphs open with an ordinal" }
      else none
    | _, _ => none

/-- The hits of a list that is written as prose: three sentences of one paragraph, or three
paragraphs, in a row that open with a word of the class `ordinal`. -/
def ordinalRuns (doc : Doc) : List Hit :=
  (doc.paras.flatMap (ordinalSentences doc.lexicon)) ++ ordinalParagraphs doc

end Baroco.Style
