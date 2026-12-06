import Baroco.Style.Rule

/-!
# Sentence detectors

These detectors read the sentences of each paragraph. Without a syntax annotation, these are
the provisional sentences, cut at end marks with the help of a list of abbreviations, and
they can be wrong. A rule that uses one of these detectors names the syntax layer as a
refining layer, so a report says when the rule ran without it.

Word counts include only words that contain a letter or digit.
-/

namespace Baroco.Style

open Baroco.Source

/-- The first word of a sentence. -/
def _root_.Baroco.Sentence.opening (sentence : Sentence) : Option Word :=
  sentence.lexical.head?

/-- The first two words of a sentence, if it has at least two. -/
def _root_.Baroco.Sentence.firstTwo (sentence : Sentence) : Option (Word × Word) :=
  match sentence.lexical with
  | first :: second :: _ => some (first, second)
  | _ => none

/-- The key codes of the first two words of a sentence, if it has at least two. Two sentences
open with the same words if these codes are equal. -/
def _root_.Baroco.Sentence.firstTwoCodes (sentence : Sentence) : Option (Nat × Nat) :=
  sentence.firstTwo.map fun (first, second) => (first.code, second.code)

/-- Maximum number of words in a short sentence. -/
def _root_.Baroco.Sentence.shortLimit : Nat := 8

/-- Whether the sentence is short: it has at least one word and at most `shortLimit`. -/
def _root_.Baroco.Sentence.isShort (sentence : Sentence) : Bool :=
  0 < sentence.length && sentence.length ≤ Sentence.shortLimit

/-- Splits sentences into maximal runs of consecutive sentences with the same key. -/
private def runs {κ : Type} [BEq κ] (key : Sentence → κ) (sentences : List Sentence) :
    List (List Sentence) :=
  sentences.splitBy fun first second => key first == key second

/-- The span of a run of sentences, from the first word of its first sentence to the last word
of its last. -/
private def spanOf (first : Sentence) (rest : List Sentence) : Span :=
  ⟨first.span.start, ((rest.getLast?.getD first).span.stop)⟩

/-- Whether the first word of the sentence belongs to a lexicon class. `forms` are the codes
of the class members (`Lexicon.formCodes`). -/
private def opensWith (forms : List Nat) (sentence : Sentence) : Bool :=
  sentence.opening.any fun word => forms.contains word.code

/-! ## Sentences that open with a denial, then a short sentence -/

/-- Minimum number of consecutive sentences that open with a denial. -/
def denialRun : Nat := 2

/-- Hits for the run of sentences `previous` and the runs after it. A hit is a run of
sentences that open with a denial, together with the short sentence that follows. -/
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

/-- Hits for a countdown of denials: two or more consecutive sentences that open with a word
of the class `denial`, then a short sentence that does not. -/
def countdown (doc : Doc) : List Hit :=
  let denials := doc.lexicon.formCodes "denial"
  doc.paras.flatMap fun para =>
    countdownFrom denials para.block.id [] (runs (opensWith denials) para.sentenceWords)

/-! ## A question, then a short sentence -/

/-- Hits for the sentence `previous` and the sentences after it. -/
private def answeredFrom (para : ParaId) (previous : Sentence) : List Sentence → List Hit
  | [] => []
  | sentence :: rest =>
    let here : List Hit :=
      if previous.isQuestion && !sentence.isQuestion && sentence.isShort then
        [{ para, span := ⟨previous.span.start, sentence.span.stop⟩
           why := s!"a question, then a sentence of at most {Sentence.shortLimit} words" }]
      else []
    here ++ answeredFrom para sentence rest

/-- Reason for the hit on a question that a reader takes as rhetorical. -/
def rhetoricalQuestion : String := "a rhetorical question"

/-- Hits for a question answered at once: within one paragraph, a sentence that ends in a
question mark, followed by a short sentence that is not a question.

In a reader's view, a question that the reader takes as rhetorical is a hit too, on the words
of the question: the reading answers its `QUEST` obligation with `rhetorical`. A question
that already has a hit on the words gets no second hit. -/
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

/-- Minimum number of consecutive sentences that make a repeated pattern. -/
def repeatRun : Nat := 3

/-- Hits for repeated openings: three or more consecutive sentences in one paragraph with the
same first two words. -/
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

/-- Minimum number of semicolons that make a chain. -/
def semicolonRun : Nat := 2

/-- Hits for semicolon chains: sentences with two or more semicolons. -/
def semicolonChains (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    para.sentenceWords.filterMap fun sentence =>
      let count := (sentence.words.filter (·.isMark ';')).length
      if count ≥ semicolonRun then
        some { para := para.block.id, span := sentence.span
               why := s!"{count} semicolons in one sentence" }
      else none

/-! ## Short sentences -/

/-- Maximum number of words in a sentence that is short for effect. -/
def effectLimit : Nat := 4

/-- Writes out a word count: `1 word` or `3 words`. -/
private def wordsText (count : Nat) : String := s!"{count} word{if count == 1 then "" else "s"}"

/-- Hits for short sentences in one paragraph. -/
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
Hits for sentences that are short for effect.

In a paragraph of several sentences, a sentence of at most `effectLimit` words is a hit at
the rule's own severity. A paragraph of a single sentence with at most `Sentence.shortLimit`
words is a hit with a ban. Here a sentence must end in an end mark, so a title is not a
sentence. For the second kind, headings, list items, block quotations and footnote
definitions do not count as paragraphs.
-/
def shortSentences (doc : Doc) : List Hit := doc.paras.flatMap shortIn

/-! ## Sentences of nearly equal length -/

/-- Minimum number of sentences needed to judge the rhythm of a document. -/
def rhythmSentences : Nat := 12

/--
Whether the coefficient of variation of the lengths is under 0.35.

The coefficient is the standard deviation of the lengths divided by their mean. Its square
is `(count × squares − sum²) / sum²`, where `squares` is the sum of the squared lengths. The
test compares this square with `0.35² = 49/400` by cross-multiplication, so it uses only
whole numbers.
-/
def isFlat (lengths : List Nat) : Bool :=
  let sum := lengths.sum
  let squares := (lengths.map fun length => length * length).sum
  400 * (lengths.length * squares - sum * sum) < 49 * (sum * sum)

/-- The reason for a flat-rhythm finding, if there is one: the document has at least 12
sentences, and the coefficient of variation of their lengths is under 0.35. Sentences with
no words do not count. -/
def flatRhythm (doc : Doc) : List String :=
  let lengths := ((doc.paras.flatMap (·.sentenceWords)).map (·.length)).filter (0 < ·)
  if lengths.length ≥ rhythmSentences && isFlat lengths then
    ["the lengths of the sentences vary by less than 35% of their mean"]
  else []

/-! ## Sentences or paragraphs that open with ordinals -/

/-- Hits in one paragraph: three or more consecutive sentences that open with a word of the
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

/-- The first word of a paragraph, if it opens the first sentence and belongs to the class
`ordinal`. A list item does not count as a paragraph, because a real list is not a list
written as prose. -/
private def openingOrdinal (ordinals : List Nat) (para : Para) : Option Word :=
  (para.sentenceWords.head?.bind (·.lexical.head?)).filter fun word =>
    para.block.kind == .para && ordinals.contains word.code

/-- Hits for three or more consecutive paragraphs that open with an ordinal. The hit is the
ordinal of the first of them. -/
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

/-- Hits for a list written as prose: three or more consecutive sentences of one paragraph,
or three or more consecutive paragraphs, that open with a word of the class `ordinal`. -/
def ordinalRuns (doc : Doc) : List Hit :=
  let ordinals := doc.lexicon.formCodes "ordinal"
  (doc.paras.flatMap (ordinalSentences ordinals)) ++ ordinalParagraphs ordinals doc

end Baroco.Style
