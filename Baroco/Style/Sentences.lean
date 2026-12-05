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

/-- The first word of a sentence. -/
def _root_.Baroco.Sentence.opening (sentence : Sentence) : Option Word :=
  sentence.lexical.head?

/-- The first two words of a sentence, if the sentence has two words. -/
def _root_.Baroco.Sentence.firstTwo (sentence : Sentence) : Option (Word × Word) :=
  match sentence.lexical with
  | first :: second :: _ => some (first, second)
  | _ => none

/-- The numbers of the keys of the first two words of a sentence, if the sentence has two
words: two sentences open with the same words if they have the same numbers. -/
def _root_.Baroco.Sentence.firstTwoCodes (sentence : Sentence) : Option (Nat × Nat) :=
  sentence.firstTwo.map fun (first, second) => (first.code, second.code)

/-- The largest number of words of a short sentence. -/
def _root_.Baroco.Sentence.shortLimit : Nat := 8

/-- Is the sentence short: does it have a word, and at most `shortLimit` words? -/
def _root_.Baroco.Sentence.isShort (sentence : Sentence) : Bool :=
  0 < sentence.length && sentence.length ≤ Sentence.shortLimit

/-- The maximal runs of sentences that follow each other and have one key. -/
private def runs {κ : Type} [BEq κ] (key : Sentence → κ) (sentences : List Sentence) :
    List (List Sentence) :=
  sentences.splitBy fun first second => key first == key second

/-- The span from the first word of the first sentence of a run to the last word of its last
sentence. -/
private def spanOf (first : Sentence) (rest : List Sentence) : Span :=
  ⟨first.span.start, ((rest.getLast?.getD first).span.stop)⟩

/-- Does the first word of the sentence belong to a class of the lexicon? `forms` are the
numbers of the members of the class (`Lexicon.formCodes`). -/
private def opensWith (forms : List Nat) (sentence : Sentence) : Bool :=
  sentence.opening.any fun word => forms.contains word.code

/-! ## Sentences that open with a denial, then a short sentence -/

/-- The smallest number of sentences that open with a denial. -/
def denialRun : Nat := 2

/-- The hits for the run of sentences `previous` and the runs after it. A hit is a run of
sentences that open with a denial, with the short sentence after it. -/
private def countdownFrom (denials : List Nat) (para : ParaId) (previous : List Sentence) :
    List (List Sentence) → List Hit
  | [] => []
  | run :: rest =>
    let here : List Hit := match previous.head?, run.head? with
      | some first, some next =>
        if opensWith denials first && previous.length ≥ denialRun && next.isShort then
          [{ para, span := ⟨first.span.start, next.span.stop⟩
             why := s!"{previous.length} sentences that open with a denial, then a short " ++
                    "sentence" }]
        else []
      | _, _ => []
    here ++ countdownFrom denials para run rest

/-- The hits of the countdown of denials: two sentences or more in a row that open with a
word of the class `denial`, then a short sentence that does not. -/
def countdown (doc : Doc) : List Hit :=
  let denials := doc.lexicon.formCodes "denial"
  doc.paras.flatMap fun para =>
    countdownFrom denials para.block.id [] (runs (opensWith denials) para.sentenceWords)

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

/-- The reason of the hit of a question that a reader takes as rhetorical. -/
def rhetoricalQuestion : String := "a rhetorical question"

/-- The hits of the question that is answered at once: a sentence that ends in a question
mark, then a short sentence that is not a question, in one paragraph.

In the view of a reader, a question that the reader takes as rhetorical is a hit too, at the
words of the question: the answer of the reading to its obligation of the kind `QUEST` is
`rhetorical`. A question with a hit on words has no second hit. -/
def answered (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    let sentences := para.sentenceWords
    let onWords := match sentences with
      | [] => []
      | first :: rest => answeredFrom para.block.id first rest
    let isRhetorical (sentence : Sentence) : Bool :=
      match doc.answerTo ⟨para.block.id, .quest, sentence.span.start⟩ with
      | some (.rhetorical _) => true
      | _ => false
    onWords ++ sentences.filterMap fun sentence =>
      if sentence.asks && isRhetorical sentence &&
          !onWords.any (·.span.start == sentence.span.start) then
        some { para := para.block.id, span := sentence.span, why := rhetoricalQuestion }
      else none

/-! ## Sentences with the same first two words -/

/-- The smallest number of sentences in a row that make a repeated pattern. -/
def repeatRun : Nat := 3

/-- The hits of repeated openings: three sentences or more in a row, in one paragraph, with
the same first two words. -/
def repeatedOpenings (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    (runs Sentence.firstTwoCodes para.sentenceWords).filterMap fun run =>
      match run with
      | first :: rest =>
        match first.firstTwo with
        | some (one, two) =>
          if run.length ≥ repeatRun then
            some { para := para.block.id, span := spanOf first rest
                   why := s!"{run.length} sentences open with \"{one.key} {two.key}\"" }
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
      let count := (sentence.words.filter (·.isMark ';')).length
      if count ≥ semicolonRun then
        some { para := para.block.id, span := sentence.span
               why := s!"{count} semicolons in one sentence" }
      else none

/-! ## Short sentences -/

/-- The largest number of words of a sentence that is short for effect. -/
def effectLimit : Nat := 4

/-- A number of words in words: `1 word` or `3 words`. -/
private def wordsText (count : Nat) : String := s!"{count} word{if count == 1 then "" else "s"}"

/-- The hits of one paragraph. -/
private def shortIn (para : Para) : List Hit :=
  match para.sentenceWords with
  | [only] =>
    if para.block.kind == .para && only.hasEnd && only.isShort then
      [{ para := para.block.id, span := only.span
         why := s!"a paragraph of one sentence with {wordsText only.length}"
         severity := some .ban }]
    else []
  | sentences => sentences.filterMap fun sentence =>
      if sentence.hasEnd && 0 < sentence.length && sentence.length ≤ effectLimit then
        some { para := para.block.id, span := sentence.span
               why := s!"a sentence of {wordsText sentence.length}" }
      else none

/--
The hits of short sentences for effect.

A sentence of at most `effectLimit` words in a paragraph of more than one
sentence is a hit with the reaction of the rule. A paragraph of one sentence
with at most `Sentence.shortLimit` words is a hit with a ban. A sentence ends
in an end mark here: a title is not a sentence. A heading, a list item, a block
quotation and a footnote definition are not paragraphs for the second kind.
-/
def shortSentences (doc : Doc) : List Hit := doc.paras.flatMap shortIn

/-! ## Sentences of nearly one length -/

/-- The smallest number of sentences for a judgement of the rhythm of a document. -/
def rhythmSentences : Nat := 12

/--
Is the coefficient of variation of the lengths under 0.35?

The coefficient is the standard deviation of the lengths divided by their
mean. Its square is `(count × squares − sum²) / sum²`, where `squares` is the
sum of the squares of the lengths. The test compares this square with
`0.35² = 49/400` by cross-multiplication, so it uses whole numbers only.
-/
def isFlat (lengths : List Nat) : Bool :=
  let sum := lengths.sum
  let squares := (lengths.map fun length => length * length).sum
  400 * (lengths.length * squares - sum * sum) < 49 * (sum * sum)

/-- The reason for a finding of flat rhythm, or no reason: the document has 12 sentences or
more, and the coefficient of variation of their lengths is under 0.35. A sentence with no
word does not count. -/
def flatRhythm (doc : Doc) : List String :=
  let lengths := ((doc.paras.flatMap (·.sentenceWords)).map (·.length)).filter (0 < ·)
  if lengths.length ≥ rhythmSentences && isFlat lengths then
    ["the lengths of the sentences vary by less than 35% of their mean"]
  else []

/-! ## Sentences or paragraphs that open with ordinals -/

/-- The hits in one paragraph: three sentences or more in a row that open with a word of the
class `ordinal`. -/
private def ordinalSentences (ordinals : List Nat) (para : Para) : List Hit :=
  (runs (opensWith ordinals) para.sentenceWords).filterMap fun run =>
    match run with
    | first :: rest =>
      if opensWith ordinals first && run.length ≥ repeatRun then
        some { para := para.block.id, span := spanOf first rest
               why := s!"{run.length} sentences open with an ordinal" }
      else none
    | [] => none

/-- The first word of a paragraph, if it is a word of the class `ordinal` and opens the
first sentence. A list item is not a paragraph: a list is not a list written as prose. -/
private def openingOrdinal (ordinals : List Nat) (para : Para) : Option Word :=
  (para.sentenceWords.head?.bind (·.lexical.head?)).filter fun word =>
    para.block.kind == .para && ordinals.contains word.code

/-- The hits of paragraphs: three paragraphs or more in a row that open with an ordinal. The
hit is the ordinal of the first of these paragraphs. -/
private def ordinalParagraphs (ordinals : List Nat) (doc : Doc) : List Hit :=
  (doc.paras.splitBy fun first second =>
    (openingOrdinal ordinals first).isSome == (openingOrdinal ordinals second).isSome
  ).filterMap fun run =>
    match run.head?, run.head?.bind (openingOrdinal ordinals) with
    | some para, some word =>
      if run.length ≥ repeatRun then
        some { para := para.block.id, span := ⟨word.index, word.index + 1⟩
               why := s!"{run.length} paragraphs open with an ordinal" }
      else none
    | _, _ => none

/-- The hits of a list that is written as prose: three sentences of one paragraph, or three
paragraphs, in a row that open with a word of the class `ordinal`. -/
def ordinalRuns (doc : Doc) : List Hit :=
  let ordinals := doc.lexicon.formCodes "ordinal"
  (doc.paras.flatMap (ordinalSentences ordinals)) ++ ordinalParagraphs ordinals doc

end Baroco.Style
