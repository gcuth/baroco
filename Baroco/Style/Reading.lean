import Baroco.Oblig.Discharge
import Baroco.Style.Rule

/-!
# Detectors that need a reading

Some rules of the specification, appendix A, find what only a reader can
say: that nobody put a denied claim forward, for example. A detector of this
module reads the view of a reader (`Doc.readBy`): the document with the
reading of this reader. It gives no hit for a document with no reading.

`STY-S01`, denial then correction. The text denies a claim, and then gives
the claim that it holds: `It is not a bug, but a feature.` The obligations
of the kind `NEGC` are these places (`Baroco.Oblig.Gen`), so the rule and
the kind have one definition of the pattern. The answer of the reader says
whether a unit of the text puts the denied claim forward. If no unit does,
the text argues against nobody, and the hit is a ban. If a unit does, the
hit has the reaction of the rule. A place with no answer, or with a reason
for no answer, is no hit: the reader says with such a reason that the words
correct no denial, as in `not only ... but also`.

`STY-S08`, range without a scale. The text names two things as the ends of a
range: `from startups to banks`. The obligations of the kind `RANGE` are
these places. The answer of the reader gives the scale that joins the two
ends. If the reader finds none, the two things are no ends of a range, and
the place is a hit. A place with a scale, with no answer, or with a reason
for no answer, is no hit.

Three rules read what joins the sentences of a paragraph. Two sentences have
a link in a reading if a chain has a mention in each of them, or if an answer
of the reading joins them: the words of its obligation, the units that it
names and the words that it names are the ends of an answer, and the answer
joins two sentences if it has an end in each. So a connective joins the
sentences of its sides, a question joins its sentence to the sentence of its
answer, and a word that points at a part of the discourse joins its sentence
to this part.

The three rules say that a reading does not have something. So they read a
sentence only if the reading says something about each of its words that
could have a link: the reading has an answer to each obligation at the words
of the sentence, and the sentence has no place where a narrow form raised no
obligation. An obligation with no answer says nothing about a link, and a
reader gets no question about a narrow form, such as `that`, in a paragraph
with no syntax annotation.

* `STY-P04`, closing sentence adds nothing. The units of the last sentence
  of a paragraph of three sentences or more express propositions, and the
  text has each of these propositions before the sentence. No chain has its
  first mention in the sentence. A sentence whose units express no
  proposition is no hit: the reading does not say what the sentence adds.
* `STY-P05`, unconnected neighbours. Two sentences in a row of one paragraph
  have no link. The rule reads a reading with chains only.
* `STY-P06`, contrast with nothing. A connective has the relation `contrast`
  between sides in two sentences or more, and the sentence of its second
  side has no link to the sentence of another side: the answer to the
  connective is the one thing that joins them. The rule reads a reading
  with chains only.
-/

namespace Baroco.Style

open Baroco.Source
open Baroco.Oblig

/-- The reason of the hit of a denial of a claim that no unit of the text puts forward. -/
def denialOfNobody : String := "nobody puts the denied claim forward"

/-- The reason of the hit of a denial of a claim that a unit of the text puts forward. -/
def denialOfAClaim : String := "a unit of the text puts the denied claim forward"

/-- The obligations of a kind that the reading of a view answers, each with the body of its
answer. A view with no reading has none, and an obligation with a reason for no answer is
not one of them. -/
def answersOf (doc : Doc) (kind : Kind) : List (Obligation × Read.Body) :=
  if doc.reading.isNone then [] else
    ((gen doc).obligations.filter (·.kind == kind)).filterMap fun obligation =>
      (doc.answerTo obligation.key).map (obligation, ·)

/-- The hits of a denial with a correction, in the view of a reader: each obligation of the
kind `NEGC` that the reading answers, at the words from the negation to the correction form.
The hit is a ban if the answer names no unit. -/
def denials (doc : Doc) : List Hit :=
  (answersOf doc .negc).filterMap fun (obligation, body) =>
    match body with
    | .denial none =>
      some { para := obligation.para, span := obligation.span, why := denialOfNobody
             severity := some .ban }
    | .denial (some _) =>
      some { para := obligation.para, span := obligation.span, why := denialOfAClaim }
    | _ => none

/-- The reason of the hit of a range whose two ends no scale joins. -/
def rangeWithNoScale : String := "no scale joins the two ends of the range"

/-- The hits of a range without a scale, in the view of a reader: each obligation of the
kind `RANGE` whose answer names no scale, at the words from the start form to the end
form. -/
def scalelessRanges (doc : Doc) : List Hit :=
  (answersOf doc .range).filterMap fun (obligation, body) =>
    match body with
    | .range none =>
      some { para := obligation.para, span := obligation.span, why := rangeWithNoScale }
    | _ => none

/-- The reason of the hit of a quotation with no source. -/
def quotationWithNoSource : String := "the text names no source for the quoted words"

/-- The hits of a quotation with no source, in the view of a reader: each obligation of the
kind `QUOTE` whose answer names no source, at the quoted words. -/
def sourcelessQuotations (doc : Doc) : List Hit :=
  (answersOf doc .quote).filterMap fun (obligation, body) =>
    match body with
    | .quoted none =>
      some { para := obligation.para, span := obligation.span, why := quotationWithNoSource }
    | _ => none

/-! ## What joins the sentences of a paragraph -/

/-- Do two places of one paragraph have a word in common? -/
private def meets (first second : Place) : Bool :=
  first.para == second.para && first.span.overlaps second.span

/-- The chains of a sentence in a reading: the chains with a mention that has a word of the
sentence, and the chains that the answers to the obligations of the kind `REF` at its words
name. -/
def chainsIn (reading : Read.Reading) (sentence : Place) : List String :=
  let mentioned := (reading.chains.filter (·.mentions.any (meets sentence))).map (·.id)
  let referred := reading.answers.filterMap fun (key, answer) =>
    match answer.body with
    | some (.reference (.chain id) _) =>
      if meets sentence ⟨key.para, ⟨key.word, key.word + 1⟩⟩ then some id else none
    | _ => none
  (mentioned ++ referred).eraseDups

/-- The ends of an answer of a reading: the first word of its obligation, the words of each
unit that the answer names, and the words that it names. -/
private def endsOf (reading : Read.Reading) (key : Key) (body : Read.Body) : List Place :=
  ⟨key.para, ⟨key.word, key.word + 1⟩⟩ ::
    (body.units.filterMap fun id => (reading.units.find? (·.id == id)).map (·.place)) ++
    body.places

/-- Do two sentences have a link in a reading: a chain of the two, or an answer with an end
in each of the two? The answers to the obligations `besides` are not read. -/
def linked (reading : Read.Reading) (besides : List Key) (first second : Place) : Bool :=
  (chainsIn reading first).any (chainsIn reading second).contains ||
  reading.answers.any fun (key, answer) =>
    !besides.contains key && answer.body.any fun body =>
      let ends := endsOf reading key body
      ends.any (meets first) && ends.any (meets second)

/-- The sentences of a paragraph, each as a place. -/
private def sentencesOf (para : Para) : List Place := para.sentences.map (⟨para.block.id, ·⟩)

/-- The words of a document about which a reading says nothing: the words of each obligation
`raised` of the document that the reading leaves with no answer, and the words of each place
where a narrow form raised no obligation. -/
private def gapsOf (raised : Raised) (reading : Read.Reading) : List Place :=
  ((raised.obligations.filter (stateOf reading · == .unanswered)).map
    fun obligation => ⟨obligation.para, obligation.span⟩) ++
  raised.silent.map fun place => ⟨place.para, place.span⟩

/-- Does a place come before a sentence in the text of a document: it starts before the
sentence, and it has no word of the sentence? -/
private def isBefore (doc : Doc) (sentence place : Place) : Bool :=
  place.startsBefore (doc.paras.map (·.block.id)) sentence && !meets sentence place

/-- Does a sentence introduce something: a chain with a mention in the sentence and no
mention before it, or a proposition that a unit of the sentence expresses and that no unit
before the sentence expresses? -/
private def introduces (doc : Doc) (reading : Read.Reading) (sentence : Place) : Bool :=
  (reading.chains.any fun chain =>
    chain.mentions.any (meets sentence) && !chain.mentions.any (isBefore doc sentence)) ||
  ((reading.units.filter (meets sentence ·.place)).any fun unit =>
    unit.props.any fun prop => !reading.units.any fun other =>
      other.props.contains prop && isBefore doc sentence other.place)

/-- The smallest number of sentences of a paragraph whose last sentence is a closing
sentence. -/
def closingSentences : Nat := 3

/-- The reason of the hit of a last sentence that introduces nothing. -/
def emptyClosing : String :=
  "the last sentence of the paragraph introduces no chain and no proposition"

/-- The hits of a closing sentence that adds nothing, in the view of a reader: the last
sentence of a paragraph of three sentences or more whose units express propositions, where
the sentence introduces no chain and no proposition. The hit is the sentence. -/
def emptyClosings (doc : Doc) : List Hit :=
  match doc.reading with
  | none => []
  | some reading =>
    let gaps := gapsOf (gen doc) reading
    doc.paras.filterMap fun para =>
      (sentencesOf para).getLast?.bind fun last =>
        let says := (reading.units.filter (meets last ·.place)).any (!·.props.isEmpty)
        if closingSentences ≤ para.sentences.length && says && !gaps.any (meets last) &&
            !introduces doc reading last
        then some { para := last.para, span := last.span, why := emptyClosing } else none

/-- The reason of the hit of a sentence with no link to the sentence before it. -/
def unconnectedSentence : String :=
  "no chain and no answer of the reader joins the sentence to the sentence before it"

/-- The hits of unconnected neighbours, in the view of a reader with chains: two sentences
in a row of one paragraph that have no link. The hit is the second sentence. -/
def unconnected (doc : Doc) : List Hit :=
  match doc.reading with
  | none => []
  | some reading =>
    if reading.chains.isEmpty then [] else
      let gaps := gapsOf (gen doc) reading
      doc.paras.flatMap fun para =>
        let sentences := sentencesOf para
        (sentences.zip (sentences.drop 1)).filterMap fun (first, second) =>
          if gaps.any (meets first) || gaps.any (meets second) ||
              linked reading [] first second then none
          else some { para := second.para, span := second.span, why := unconnectedSentence }

/-- The reason of the hit of a contrast between sentences with no other link. -/
def emptyContrast : String :=
  "no chain and no other answer of the reader joins the sentences of the two sides"

/-- The sentence of a document in which a place starts. -/
private def sentenceOf (doc : Doc) (place : Place) : Option Place :=
  (doc.paras.find? (·.block.id == place.para)).bind fun para =>
    (sentencesOf para).find? fun sentence =>
      sentence.span.start ≤ place.span.start && place.span.start < sentence.span.stop

/-- The words of a side of a relation in a reading: the words of the unit that the side
names, or the words that it names. -/
private def sideOf (reading : Read.Reading) : Read.Target → Option Place
  | .unit id => (reading.units.find? (·.id == id)).map (·.place)
  | .words place => some place

/-- The hits of a contrast with nothing, in the view of a reader with chains: a connective
that the reader takes as a contrast between sides in two sentences or more, where the
sentence of the second side has no link to the sentence of another side. The answer to the
connective is no link. The hit is the connective. -/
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
