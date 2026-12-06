import Baroco.Oblig.Discharge
import Baroco.Style.Rule

/-!
# Reading detectors

Some rules find what only a reader can say, such as that nobody puts a denied claim forward.
The detectors in this module read a reader's view (`Doc.readBy`): the document together with
that reader's reading. They return no hits for a document without a reading.

`STY-S01`, denial then correction. The text denies a claim and then states the claim it
holds: `It is not a bug, but a feature.` These places are the `NEGC` obligations
(`Baroco.Oblig.Gen`), so the rule and the obligation kind share one definition of the
pattern. The reader's answer says whether a unit of the text puts the denied claim forward.
If none does, the text argues against nobody and the hit is a ban; if one does, the hit has
the rule's own severity. A place with no answer, or with a reason for no answer, is not a
hit: by giving such a reason, the reader says that the words correct no denial, as in
`not only ... but also`.

`STY-S08`, range without a scale. The text names two things as the ends of a range: `from
startups to banks`. These places are the `RANGE` obligations. The reader's answer names the
scale that joins the two ends. If the reader finds none, the two things are not the ends of
a range and the place is a hit. A place with a scale, with no answer, or with a reason for no
answer is not a hit.

Three rules read what joins the sentences of a paragraph. Two sentences are linked in a
reading if a chain has a mention in each, or if an answer of the reading joins them. The
ends of an answer are the words of its obligation and the units and words it names; an
answer joins two sentences if it has an end in each. So a connective joins the sentences on
its sides, a question joins its sentence to the sentence of its answer, and a word that
points at part of the discourse joins its sentence to that part.

All three rules report something that a reading lacks, so they read a sentence only if the
reading says something about every word of it that could carry a link: every obligation at
the words of the sentence has an answer, and the sentence contains no silent place (where a
narrow form raised no obligation). An unanswered obligation says nothing about a link, and
in a paragraph without a syntax annotation a reader gets no question about a narrow form
such as `that`.

* `STY-P04`, closing sentence adds nothing. In a paragraph of at least three sentences, the
  units of the last sentence express propositions, and the text states each of these
  propositions before that sentence. No chain has its first mention in the sentence. A
  sentence whose units express no proposition is not a hit, because the reading does not say
  what it adds.
* `STY-P05`, unconnected neighbours. Two consecutive sentences of one paragraph have no
  link. The rule reads only a reading with chains.
* `STY-P06`, contrast with nothing. A connective relates sides in two or more sentences by
  `contrast`, and the sentence of its second side has no link to the sentence of any other
  side: the answer to the connective is the only thing that joins them. The rule reads only
  a reading with chains.
-/

namespace Baroco.Style

open Baroco.Source
open Baroco.Oblig

/-- Reason for the hit on a denial of a claim that no unit of the text puts forward. -/
def denialOfNobody : String := "nobody puts the denied claim forward"

/-- Reason for the hit on a denial of a claim that a unit of the text puts forward. -/
def denialOfAClaim : String := "a unit of the text puts the denied claim forward"

/-- The obligations of a kind that the reading of a view answers, each paired with the body
of its answer. A view with no reading has none, and obligations with a reason for no answer
are left out. -/
def answersOf (doc : Doc) (kind : Kind) : List (Obligation × Read.Body) :=
  if doc.reading.isNone then [] else
    (obligationsOf doc kind).filterMap fun obligation =>
      (doc.answerTo obligation.key).map (obligation, ·)

/-- Hits for a denial with a correction, in a reader's view: every `NEGC` obligation that the
reading answers, on the words from the negation to the correction form. The hit is a ban if
the answer names no unit. -/
def denials (doc : Doc) : List Hit :=
  (answersOf doc .negc).filterMap fun (obligation, body) =>
    match body with
    | .denial none =>
      some { para := obligation.para, span := obligation.span, why := denialOfNobody
             severity := some .ban }
    | .denial (some _) =>
      some { para := obligation.para, span := obligation.span, why := denialOfAClaim }
    | _ => none

/-- Reason for the hit on a range whose two ends no scale joins. -/
def rangeWithNoScale : String := "no scale joins the two ends of the range"

/-- Hits for a range without a scale, in a reader's view: every `RANGE` obligation whose
answer names no scale, on the words from the start form to the end form. -/
def scalelessRanges (doc : Doc) : List Hit :=
  (answersOf doc .range).filterMap fun (obligation, body) =>
    match body with
    | .range none =>
      some { para := obligation.para, span := obligation.span, why := rangeWithNoScale }
    | _ => none

/-- Reason for the hit on a quotation with no source. -/
def quotationWithNoSource : String := "the text names no source for the quoted words"

/-- Hits for a quotation with no source, in a reader's view: every `QUOTE` obligation whose
answer names no source, on the quoted words. -/
def sourcelessQuotations (doc : Doc) : List Hit :=
  (answersOf doc .quote).filterMap fun (obligation, body) =>
    match body with
    | .quoted none =>
      some { para := obligation.para, span := obligation.span, why := quotationWithNoSource }
    | _ => none

/-! ## What joins the sentences of a paragraph -/

/-- Whether two places are in the same paragraph and share a word. -/
private def meets (first second : Place) : Bool :=
  first.para == second.para && first.span.overlaps second.span

/-- The chains of a sentence in a reading: chains with a mention that shares a word with the
sentence, and chains named by the answers to `REF` obligations at its words. -/
def chainsIn (reading : Read.Reading) (sentence : Place) : List String :=
  let mentioned := (reading.chains.filter (·.mentions.any (meets sentence))).map (·.id)
  let referred := reading.answers.filterMap fun (key, answer) =>
    match answer.body with
    | some (.reference (.chain id) _) =>
      if meets sentence ⟨key.para, ⟨key.word, key.word + 1⟩⟩ then some id else none
    | _ => none
  (mentioned ++ referred).eraseDups

/-- The ends of an answer in a reading: the first word of its obligation, the words of every
unit the answer names, and the words it names. -/
private def endsOf (reading : Read.Reading) (key : Key) (body : Read.Body) : List Place :=
  ⟨key.para, ⟨key.word, key.word + 1⟩⟩ ::
    (body.units.filterMap fun id => (reading.units.find? (·.id == id)).map (·.place)) ++
    body.places

/-- Whether two sentences are linked in a reading: by a chain in both, or by an answer with an
end in each. Answers to the obligations in `besides` are ignored. -/
def linked (reading : Read.Reading) (besides : List Key) (first second : Place) : Bool :=
  (chainsIn reading first).any (chainsIn reading second).contains ||
  reading.answers.any fun (key, answer) =>
    !besides.contains key && answer.body.any fun body =>
      let ends := endsOf reading key body
      ends.any (meets first) && ends.any (meets second)

/-- The sentences of a paragraph, each as a place. -/
private def sentencesOf (para : Para) : List Place := para.sentences.map (⟨para.block.id, ·⟩)

/-- The words of a document about which a reading says nothing: the words of every obligation
in `raised` that the reading leaves unanswered, and the words of every silent place, where a
narrow form raised no obligation. -/
private def gapsOf (raised : Raised) (reading : Read.Reading) : List Place :=
  ((raised.obligations.filter (stateOf reading · == .unanswered)).map
    fun obligation => ⟨obligation.para, obligation.span⟩) ++
  raised.silent.map fun place => ⟨place.para, place.span⟩

/-- Whether a place comes before a sentence in the document: it starts before the sentence
and shares no word with it. -/
private def isBefore (doc : Doc) (sentence place : Place) : Bool :=
  place.startsBefore (doc.paras.map (·.block.id)) sentence && !meets sentence place

/-- Whether a sentence introduces something: a chain mentioned in the sentence and not
before it, or a proposition that a unit of the sentence expresses and no earlier unit
does. -/
private def introduces (doc : Doc) (reading : Read.Reading) (sentence : Place) : Bool :=
  (reading.chains.any fun chain =>
    chain.mentions.any (meets sentence) && !chain.mentions.any (isBefore doc sentence)) ||
  ((reading.units.filter (meets sentence ·.place)).any fun unit =>
    unit.props.any fun prop => !reading.units.any fun other =>
      other.props.contains prop && isBefore doc sentence other.place)

/-- Minimum number of sentences a paragraph needs for its last sentence to count as a closing
sentence. -/
def closingSentences : Nat := 3

/-- Reason for the hit on a last sentence that introduces nothing. -/
def emptyClosing : String :=
  "the last sentence of the paragraph introduces no chain and no proposition"

/-- Hits for a closing sentence that adds nothing, in a reader's view: the last sentence of a
paragraph of at least three sentences, whose units express propositions but which
introduces no chain and no proposition. The hit is the sentence. -/
def emptyClosings (doc : Doc) : List Hit :=
  match doc.reading with
  | none => []
  | some reading =>
    let gaps := gapsOf (raisedOf doc) reading
    doc.paras.filterMap fun para =>
      (sentencesOf para).getLast?.bind fun last =>
        let says := (reading.units.filter (meets last ·.place)).any (!·.props.isEmpty)
        if closingSentences ≤ para.sentences.length && says && !gaps.any (meets last) &&
            !introduces doc reading last
        then some { para := last.para, span := last.span, why := emptyClosing } else none

/-- Reason for the hit on a sentence with no link to the sentence before it. -/
def unconnectedSentence : String :=
  "no chain and no answer of the reader joins the sentence to the sentence before it"

/-- Hits for unconnected neighbours, in the view of a reader with chains: two consecutive
sentences of one paragraph that have no link. The hit is the second sentence. -/
def unconnected (doc : Doc) : List Hit :=
  match doc.reading with
  | none => []
  | some reading =>
    if reading.chains.isEmpty then [] else
      let gaps := gapsOf (raisedOf doc) reading
      doc.paras.flatMap fun para =>
        let sentences := sentencesOf para
        (sentences.zip (sentences.drop 1)).filterMap fun (first, second) =>
          if gaps.any (meets first) || gaps.any (meets second) ||
              linked reading [] first second then none
          else some { para := second.para, span := second.span, why := unconnectedSentence }

/-- Reason for the hit on a contrast between sentences with no other link. -/
def emptyContrast : String :=
  "no chain and no other answer of the reader joins the sentences of the two sides"

/-- The sentence of a document in which a place starts. -/
private def sentenceOf (doc : Doc) (place : Place) : Option Place :=
  (doc.paras.find? (·.block.id == place.para)).bind fun para =>
    (sentencesOf para).find? fun sentence =>
      sentence.span.start ≤ place.span.start && place.span.start < sentence.span.stop

/-- The words of one side of a relation in a reading: the words of the unit the side names,
or the words it names directly. -/
private def sideOf (reading : Read.Reading) : Read.Target → Option Place
  | .unit id => (reading.units.find? (·.id == id)).map (·.place)
  | .words place => some place

/-- Hits for a contrast with nothing, in the view of a reader with chains: a connective that
the reader takes as a contrast between sides in two or more sentences, where the sentence of
the second side has no link to the sentence of any other side. The answer to the connective
itself does not count as a link. The hit is the connective. -/
def emptyContrasts (doc : Doc) : List Hit :=
  match doc.reading with
  | none => []
  | some reading =>
    if reading.chains.isEmpty then [] else
      let raised := gen doc
      let gaps := gapsOf raised reading
      (raised.obligations.filter (·.kind == .conn)).filterMap fun obligation =>
        match doc.answerTo obligation.key with
        | some (.relation .contrast sources target) =>
          ((sideOf reading target).bind (sentenceOf doc)).bind fun own =>
            let apart := ((sources.filterMap (sideOf reading)).filterMap (sentenceOf doc)).filter
              (· != own)
            let isRead := (own :: apart).all fun sentence => !gaps.any (meets sentence)
            if apart.isEmpty || !isRead || apart.any (linked reading [obligation.key] own)
            then none
            else some { para := obligation.para, span := obligation.span, why := emptyContrast }
        | _ => none

end Baroco.Style
