import Baroco.Style.Duplicate
import Baroco.Style.Lexical
import Baroco.Style.Pattern
import Baroco.Style.Reading
import Baroco.Style.Sentences
import Baroco.Style.Structural
import Baroco.Style.Units

/-!
# Tropes pack

Rules against the tropes of formulaic prose: stock words and phrases, stock sentence
patterns, staged framings, and moves across the whole text such as restated points and
signposting.
-/

namespace Baroco.Style.Pack

/-- A rule on the words that bans every hit of a detector. -/
private def banned (id title repair : String) (detect : Doc → List Hit) : Rule :=
  { id, title, detect
    needs := [.words]
    severity := .ban
    repairs := [repair] }

/-- `STY-W01`: emphasis adverbs. -/
def styW01 : Rule :=
  banned "STY-W01" "Emphasis adverb" "Remove the adverb, or state what the emphasis stands for."
    (lexical "emphasis-adverb")

/-- `STY-W02`: stock vocabulary. -/
def styW02 : Rule :=
  banned "STY-W02" "Stock vocabulary" "Use a plain word, or remove the word." (lexical "stock")

/-- `STY-W03`: grand nouns. A word that the lexicon registers as `technical` is exempt. -/
def styW03 : Rule :=
  banned "STY-W03" "Grand noun"
    "Name the thing itself. If the word is a term of the field, register it as technical."
    (lexicalNonTechnical "grand-noun")

/-- `STY-W04`: "doing work". On the words alone, the rule finds a form of `do`, at most three
words, then `work`. A syntax annotation limits it to clauses whose subject is not a
person. -/
def styW04 : Rule :=
  { banned "STY-W04" "Doing work" "Say what the thing does." doingWorkRefined
    with refines := [.syntax], built := [.syntax] }

/-- `STY-W05`: force words. A word that the lexicon registers as `technical` is exempt. -/
def styW05 : Rule :=
  banned "STY-W05" "Force word"
    ("Say what one claim does to the other. If the word is a term of the field, register it " ++
     "as technical.")
    (lexicalNonTechnical "force-word")

/-- `STY-W06`: copula substitutes. On the words alone, the rule finds the members of the
class `copula-substitute`, such as `serves as`. A syntax annotation adds verbs such as `mark`
and `represent` with a predicate noun phrase. -/
def styW06 : Rule :=
  { banned "STY-W06" "Copula substitute" "Use a form of \"be\"."
      (fun doc => lexical "copula-substitute" doc ++ copulaVerbs doc)
    with refines := [.syntax], built := [.syntax] }

/-- `STY-W07`: sincerity markers. -/
def styW07 : Rule :=
  banned "STY-W07" "Sincerity marker" "Remove the marker." (lexical "sincerity")

/-- `STY-W08`: intensifiers, more than 1 for each 200 words. -/
def styW08 : Rule :=
  { id := "STY-W08"
    title := "Intensifiers"
    needs := [.words]
    severity := .warn
    repairs := ["Remove the intensifier, or state the degree with a fact."]
    budget := some (.rate 1 200)
    detect := lexical "intensifier" }

/-- `STY-W09`: adverb load. The rule needs a syntax annotation: it finds `-ly` adverbs, beyond
2 for each 100 words of the annotated paragraphs. -/
def styW09 : Rule :=
  { id := "STY-W09"
    title := "Adverb load"
    needs := [.words, .syntax]
    severity := .warn
    repairs := ["Remove the adverb, or use a verb or a noun that says it."]
    budget := some (.rate 2 100)
    detect := adverbLoad }

/-- A rule on the words that warns about every hit of a detector. -/
private def warned (id title repair : String) (detect : Doc → List Hit) : Rule :=
  { banned id title repair detect with severity := .warn }

/-- `STY-S01`: denial then correction. The rule needs a reading: a reader's answer to a `NEGC`
obligation says whether a unit of the text puts the denied claim forward. The hit is a ban
if no unit does. -/
def styS01 : Rule :=
  { warned "STY-S01" "Denial then correction"
      "State the claim of the correction without the denial, or name who holds the denied claim."
      denials
    with needs := [.words, .reading] }

/-- `STY-S02`: countdown of denials. -/
def styS02 : Rule :=
  onSentences <| banned "STY-S02" "Countdown of denials" "State the positive claim first."
    countdown

/-- `STY-S03`: question answered at once. On the words alone, the rule finds a question
followed by a short sentence. A reading adds the questions that its reader takes as
rhetorical. -/
def styS03 : Rule :=
  onSentences { banned "STY-S03" "Question answered at once" "State the answer as a claim."
                  answered with refines := [.reading], built := [.reading] }

/-- `STY-S04`: repeated openings. -/
def styS04 : Rule :=
  onSentences <| banned "STY-S04" "Repeated openings" "Vary the openings, or join the sentences."
    repeatedOpenings

/-- `STY-S05`: triads and semicolon chains. On the words alone, the rule finds sentences with
two or more semicolons, and each is a finding. A syntax annotation adds coordinations of
three like conjuncts, beyond 1 for each 300 words; the budget counts only these hits. -/
def styS05 : Rule :=
  onSentences
    { warned "STY-S05" "Triad or semicolon chain" "Divide the sentence."
        (fun doc =>
          (semicolonChains doc).map ({ · with severity := some .warn }) ++ triads doc)
      with budget := some (.rate 1 300) }

/-- `STY-S07`: trailing participle. The rule needs a syntax annotation. -/
def styS07 : Rule :=
  { banned "STY-S07" "Trailing participle"
      "State the point of the clause in a sentence of its own, or remove the clause."
      trailingParticiples
    with needs := [.words, .syntax] }

/-- `STY-S08`: range without a scale. The rule needs a reading: a reader's answer to a `RANGE`
obligation names the scale that joins the two ends of the range, or says that none does. -/
def styS08 : Rule :=
  { warned "STY-S08" "Range without a scale"
      "Name the things that the text speaks of, or give the scale that joins the two ends."
      scalelessRanges
    with needs := [.words, .reading] }

/-- `STY-S09`: gerund fragment. The rule needs a syntax annotation. -/
def styS09 : Rule :=
  { banned "STY-S09" "Gerund fragment"
      "Join the fragment to the sentence before it, or give it a finite verb." gerundFragments
    with needs := [.words, .syntax] }

/-- `STY-S06`: filler transitions. -/
def styS06 : Rule :=
  banned "STY-S06" "Filler transition" "Start with the claim itself." (lexical "throat")

/-- `STY-P01`: short sentences for effect. A short sentence is a warning, and the budget
permits 1 for each 300 words. A short paragraph of one sentence is a ban, and the budget
does not count it. -/
def styP01 : Rule :=
  onSentences { warned "STY-P01" "Short sentence for effect"
                  "Join the sentence to the sentence before it or after it." shortSentences
                with budget := some (.rate 1 300) }

/-- `STY-P02`: short abstract claim. The rule needs a syntax annotation: it finds a sentence
of at most 6 words with a word of the class `significance`. A reading adds sentences with an
abstract subject: one that belongs to a chain the reader gives the kind `abstract`. -/
def styP02 : Rule :=
  { banned "STY-P02" "Short abstract claim"
      "Give the grounds of the claim, or remove the sentence." shortClaims
    with needs := [.words, .syntax], refines := [.reading], built := [.reading] }

/-- `STY-P03`: list written as prose. -/
def styP03 : Rule :=
  onSentences <| warned "STY-P03" "List written as prose"
    "Write a list, or connect the points in prose." ordinalRuns

/-- `STY-T01`: false suspense. -/
def styT01 : Rule :=
  banned "STY-T01" "False suspense" "State the point." (lexical "suspense")

/-- `STY-T02`: classroom frame. -/
def styT02 : Rule :=
  banned "STY-T02" "Classroom frame" "Start the analysis; do not announce it." (lexical "classroom")

/-- `STY-T03`: analogy frame. -/
def styT03 : Rule :=
  warned "STY-T03" "Analogy frame" "State the claim; add the analogy only if it gives new information."
    (lexical "analogy")

/-- `STY-T04`: invitation to imagine. -/
def styT04 : Rule :=
  banned "STY-T04" "Invitation to imagine" "State the case as a supposition." (lexical "imagine")

/-- `STY-T05`: asserted obviousness. On the words alone, every member of the class `obvious`
is a warning. A reading makes the hit a ban where its reader finds nothing in the text that
supports the claim. -/
def styT05 : Rule :=
  { warned "STY-T05" "Asserted obviousness" "Remove the word, or give the reason."
      (unsupported "obvious") with refines := [.reading], built := [.reading] }

/-- `STY-T06`: inflated stakes. On the words alone, the rule finds a word of the class
`significance` directly before a word of the class `vague`, or a word of the class `scope`
directly before a word of the class `trend`. With a syntax annotation, it finds a word of
the first class anywhere in a modifier of a noun of the second. -/
def styT06 : Rule :=
  { banned "STY-T06" "Inflated stakes" "State the fact that makes the thing important."
      (modified [("significance", "vague"), ("scope", "trend")])
    with refines := [.syntax], built := [.syntax] }

/-- `STY-T07`: vague attribution. The rule needs a syntax annotation, and reads citations
from the Markdown structure. -/
def styT07 : Rule :=
  { banned "STY-T07" "Vague attribution" "Name the source, or give a citation of it."
      vagueAttributions
    with needs := [.words, .syntax, .markdown] }

/-- `STY-T08`: coined label. The rule needs a syntax annotation: it finds a noun phrase
headed by a noun of the class `problem-noun`, with a word that says what the label is about.
A reading makes the hit a ban where the label recurs and no unit of the reading defines
it. -/
def styT08 : Rule :=
  { warned "STY-T08" "Coined label"
      "Say in plain words what the label names, or define the label at its first use."
      coinedLabels
    with needs := [.words, .syntax], refines := [.reading], built := [.reading] }

/-- `STY-T09`: hype and filler. -/
def styT09 : Rule :=
  banned "STY-T09" "Hype or filler" "Remove the words, or give the fact that they stand for."
    fun doc => lexical "hype" doc ++ lexical "filler" doc

/-- `STY-T10`: staged candour. -/
def styT10 : Rule :=
  warned "STY-T10" "Staged candour" "Remove the frame and state the point." (lexical "candour")

/-- `STY-C01`: announced conclusion. -/
def styC01 : Rule :=
  banned "STY-C01" "Announced conclusion" "State the conclusion; do not announce it."
    (lexical "conclusion")

/-- `STY-C02`: duplicated text. -/
def styC02 : Rule :=
  banned "STY-C02" "Duplicated text" "Remove the second copy, or refer to the first place."
    duplicates

/-- A rule that needs a reading and warns about every hit of a detector on the units of the
reading. -/
private def onUnits (id title repair : String) (detect : Doc → List Hit) : Rule :=
  { warned id title repair detect with needs := [.words, .reading] }

/-- `STY-C03`: point restated. -/
def styC03 : Rule :=
  onUnits "STY-C03" "Point restated"
    "Say the point one time in the body of the text, or say something new about it." restated

/-- `STY-C04`: signposting at every level. The budget permits 1 unit about the text for each
250 words. A paragraph with a preview and a recap is a hit that the budget does not count. -/
def styC04 : Rule :=
  { onUnits "STY-C04" "Signposting at every level"
      "Remove the signpost, or keep one signpost for each part of the text." signposts
    with budget := some (.rate 1 250) }

/-- `STY-C05`: concession dismissed. -/
def styC05 : Rule :=
  onUnits "STY-C05" "Concession dismissed"
    ("Say what follows from the point that the text grants, or say why the point does not " ++
     "count against the claim.") dismissed

/-- `STY-C06`: stacked analogies. -/
def styC06 : Rule :=
  onUnits "STY-C06" "Stacked analogies"
    "Keep the analogy that does the most work, and state the point in plain words."
    stackedAnalogies

/-- `STY-C07`: flat rhythm. The finding is about the document as a whole. -/
def styC07 : Rule :=
  onSentences { id := "STY-C07", title := "Flat rhythm", needs := [.words], severity := .note
                repairs := ["Vary the length of the sentences."]
                detect := fun _ => [], detectWhole := flatRhythm }

/-- The pack `tropes`. -/
def tropes : Pack :=
  { name := "tropes"
    rules := [styW01, styW02, styW03, styW04, styW05, styW06, styW07, styW08, styW09, styS01,
              styS02, styS03, styS04, styS05, styS06, styS07, styS08, styS09, styP01, styP02,
              styP03,
              styT01, styT02, styT03, styT04, styT05, styT06, styT07, styT08, styT09, styT10,
              styC01, styC02, styC03, styC04, styC05, styC06, styC07] }

end Baroco.Style.Pack
