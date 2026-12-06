import Baroco.Citation

/-!
# Obligation generation

`gen` computes a document's obligations as a pure function of its words, the
triggers of its lexicon and, where a paragraph has one, its syntax
annotation.

Every sentence raises a `UNIT` obligation, and a sentence that ends in a
question mark also raises a `QUEST`. A paragraph with a syntax annotation in
force takes its sentences from the annotation; every other paragraph has its
provisional sentences.

In a paragraph with a syntax annotation in force, the head of every clause
raises a `UNIT` at its word. A reading answers it with a unit that contains
the word: the clause's own unit, or the unit of a clause that contains it. A
sentence's unit sits at its first word. If that word heads a clause, it gets
only one unit, the clause's: a unit that contains the head is also a unit of
the sentence.

A lexicon trigger raises an obligation of its kind wherever its forms match
the words. At a given word the trigger with the most forms wins, and no
trigger of the same kind starts inside a match. Kinds do not hide each other:
the connective `it follows that` also raises a reference for `it`. Its answer
is short (`expletive`), and a rule that skipped it could hide a real question.

In a paragraph with a syntax annotation in force, a bare plural subject of a
present-tense clause raises a `QUANT` at its word: `dogs bark` does not say
how many dogs. A subject with a `QUANT` trigger at its word, or at one of its
dependents, gets only the trigger's obligation.

A sentence with two or more scope-bearing items raises a `SCOPE`. A
scope-bearing item is a place where a `SCOPE`, `MODAL` or `QUANT` form matches
the words. The forms of all three kinds match as one list, so `a few` is one
item, and so is `no one`. An item is weak if every form that matches it is
weak, like `a`. A weak item still counts as an item, but a sentence whose
items are all weak raises nothing. The obligation spans the sentence and lists
its items; an answer names an item by its first word.

A negation followed by a correction form raises a `NEGC`: `not ..., but ...`.
The lexicon forms of this kind are the negations and the correction forms.
The correction form must be in the negation's sentence or be the first word
of the next sentence, with no other form of the kind in between. The
obligation spans from the negation to the correction form.

The start form of a range followed by an end form raises a `RANGE`:
`from ... to ...`. The end form must be in the start form's sentence, with no
other form of the kind in between. The obligation spans from the start form
to the end form.

A comparative with no end form after it raises a `CMP`:
`the new tool is faster` does not say what the tool is faster than. The
lexicon forms of this kind are comparatives, such as `more`, and end forms,
such as `than`. In a paragraph with a syntax annotation in force, a word with
the feature `Degree=Cmp` is also a comparative. A comparative raises nothing
if the next form of the kind after it is an end form in the same sentence: the
words after the end form give the standard.

In a paragraph with a syntax annotation in force, a singular noun phrase with
the determiner `the` raises a `DEF` if no earlier word of the document
mentions its noun: `the door`, with no earlier `door`, does not say which
door. A word mentions the noun if its key is the key of the noun's form or of
its lemma. The obligation spans from the determiner to the noun. Like `TERM`,
this kind depends on the paragraphs before the obligation's own.

A quotation raises a `QUOTE` at its words: the words between two double
quotation marks, or the words of a block quotation. A sentence with at least
one citation raises a `CITE` at its words. A citation contains no words, so
`sentenceOf` finds its sentence. The question names every citation of the
sentence by its first key.

A word with the register `technical` is a use of a technical term. The first
use of every term in the document raises a `TERM`. A word's term is its lemma
if the paragraph has a syntax annotation in force and the lemma has the
register, so two forms of one lemma are one term; otherwise it is the word's
form. These obligations depend on the paragraphs before them. If the lexicon
assigns senses to a term, the text uses it in more than one sense: every use
then raises an obligation, and the question names the senses.

A narrow trigger raises an obligation only where the row of its first word
has one of its parts of speech. Every other place where it matches is a
silent place; the result lists these so that a report can count them
(principle P2).

Within a paragraph, obligations are ordered by first word, and at one word by
kind.
-/

namespace Baroco.Oblig

open Baroco.Source

/-- Question of an obligation, as text for a reader. `quote` is the words that raise the
obligation. Sentences raise `UNIT` and `QUEST`, and their questions do not quote the sentence;
a clause head can also raise `UNIT`, and a bare plural subject `QUANT`. For `SCOPE`, `quote`
lists the sentence's scope-bearing items; for `NEGC` it names the negation and the correction
form; for `RANGE` it holds the obligation's words; for `CITE` it names the sentence's
citations. A quotation raises `QUOTE`, whose question does not quote it. A technical term
raises `TERM`, a noun phrase of the syntax annotation `DEF`, and a sentence with a citation
`CITE`. Triggers raise every other obligation, and a word with the feature `Degree=Cmp` can
also raise `CMP`. -/
def question (kind : Kind) (origin : Origin) (quote : String) : String :=
  match kind with
  | .unit =>
    match origin with
    | .clause =>
      s!"What does the clause with the head \"{quote}\" say, with what force, and who says it?"
    | .sentence | .subject | .comparative | .phrase | .quotation | .citation | .trigger _
    | .term .. =>
      "What does this sentence say, with what force, and who says it?"
  | .quest => "Is this a real question, and where does the text answer it?"
  | .ref => s!"What does \"{quote}\" refer to?"
  | .conn => s!"Which relation does \"{quote}\" signal, and between which units?"
  | .attr =>
    s!"Whose view does \"{quote}\" introduce, how far does the view extend, and does the " ++
    "author endorse it?"
  | .stance => s!"What in the text supports the claim that \"{quote}\" marks?"
  | .prom => s!"What does \"{quote}\" promise, and where does the text deliver it?"
  | .back => s!"What does \"{quote}\" point at?"
  | .scope => s!"Which takes scope over which: {quote}?"
  | .modal => s!"Which kind of modality does \"{quote}\" have?"
  | .quant =>
    match origin with
    | .subject => s!"How many \"{quote}\" does the clause speak of?"
    | .sentence | .clause | .comparative | .phrase | .quotation | .citation | .trigger _
    | .term .. =>
      s!"How many does \"{quote}\" say, and of which things?"
  | .negc => s!"Was the claim that the text denies with {quote} put forward, and where?"
  | .term =>
    match origin.senses.reverse with
    | [] => s!"In which sense does the text use the term \"{quote}\"?"
    | last :: before =>
      let named := if before.isEmpty then last
        else s!"{", ".intercalate before.reverse} or {last}"
      s!"In which sense does the text use the term \"{quote}\": {named}?"
  | .definite => s!"What makes \"{quote}\" definite?"
  | .cmp => s!"What does \"{quote}\" compare with?"
  | .ex => s!"Which general claim does \"{quote}\" give an example of?"
  | .quote => "Who is quoted here?"
  | .cite => s!"Which claim of the text has the support of {quote}?"
  | .range => s!"Which scale joins the two ends of the range in \"{quote}\"?"

/-- Builds the obligation of a kind at some words of a paragraph, with its question. -/
private def raise (para : Para) (kind : Kind) (origin : Origin) (span : Span) : Obligation :=
  { kind, para := para.block.id, span, origin, question := question kind origin (para.quote span) }

/-- Obligations that a paragraph's sentences and clauses raise. A sentence with at least one
word raises a unit, and a question if it ends in a question mark. In a paragraph with a
syntax annotation in force, every clause head raises a unit at its word, and a sentence whose
first word is such a head raises no unit of its own. -/
private def ofSentences (para : Para) : List Obligation :=
  let heads := ((para.parse.map fun parse => Syntax.clauseHeads parse.rows).getD []).map (·.word)
  let ofSentence (sentence : Sentence) : List Obligation :=
    if sentence.length == 0 then []
    else
      (if heads.contains sentence.span.start then []
       else [raise para .unit .sentence sentence.span]) ++
      (if sentence.asks then [raise para .quest .sentence sentence.span] else [])
  para.sentenceWords.flatMap ofSentence ++
    heads.map fun head => raise para .unit .clause ⟨head, head + 1⟩

/-- `QUANT` obligations that the bare plural subjects of a paragraph raise, if a syntax
annotation is in force. `taken` holds the first words of the obligations that `QUANT` triggers
raise. A subject raises nothing if such a word is the subject or one of its dependents:
`few dogs` takes the question of `few`. -/
private def ofSubjects (para : Para) (taken : List Nat) : List Obligation :=
  match para.parse with
  | none => []
  | some parse =>
    (Syntax.barePluralSubjects parse.rows).filterMap fun row =>
      let isAsked := taken.contains row.word ||
        (Syntax.children parse.rows row.word).any (taken.contains ·.word)
      if isAsked then none else some (raise para .quant .subject ⟨row.word, row.word + 1⟩)

/-- Matches of the triggers of the kinds `kinds` in a paragraph's words. Each match carries
the first trigger that matches, the other triggers that match the same words, and its span.
No match starts inside the previous one.

The work per word is small. The triggers of the kinds are selected once per paragraph. At
every word, its key code is computed once, and only triggers that can start there are
compared with the words: those whose first form is that key or `*`. -/
private def occurrences (triggers : List Trigger) (kinds : List Kind) (words : List Word) :
    List (Trigger × List Trigger × Span) :=
  scan ((triggers.filter fun trigger => kinds.contains trigger.kind).map fun trigger =>
    (trigger, trigger.codes)) 0 words
where
  /-- Matches of the triggers `own`, each paired with the codes of its forms, in some words.
  `skip` is the number of leading words that lie inside the previous match. -/
  scan (own : List (Trigger × List Nat)) :
      Nat → List Word → List (Trigger × List Trigger × Span)
    | _, [] => []
    | skip + 1, _ :: rest => scan own skip rest
    | 0, word :: rest =>
      let code := word.code
      let starting := own.filter fun (_, codes) =>
        codes.head?.all fun first => first == Trigger.anyCode || first == code
      match triggersAt starting kinds (word :: rest) with
      | first :: others =>
        (first, others, ⟨word.index, word.index + first.forms.length⟩) ::
          scan own (first.forms.length - 1) rest
      | [] => scan own 0 rest

/-- The `SCOPE` obligation of a sentence with the scope-bearing items `items`. The question
names every item by its words and the number of its first word. -/
private def raiseScope (para : Para) (sentence : Span) (items : List Span) : Obligation :=
  let named := items.map fun item =>
    s!"\"{para.quote item}\" ({item.start})"
  { kind := .scope, para := para.block.id, span := sentence, origin := .sentence, items
    question := question .scope .sentence (", ".intercalate named) }

/-- `SCOPE` obligations of a paragraph, and the silent places of the narrow forms of the
kind. A match of scope-bearing forms is an item if at least one of its forms raises an
obligation at the row of its first word; the item is weak if all such forms are weak. An item
belongs to the sentence of its first word. A sentence with two or more items raises an
obligation unless all its items are weak. -/
private def ofScopes (triggers : List Trigger) (para : Para) : Raised :=
  let found : List (Span × List Trigger × List Trigger) :=
    (occurrences triggers Kind.scopeBearing para.words).map fun (first, others, span) =>
      let forms := first :: others
      (span, forms, forms.filter fun form => form.raises (para.rowOf span.start))
  let items : List (Span × Bool) := found.filterMap fun (span, _, raising) =>
    if raising.isEmpty then none else some (span, raising.all fun form => form.weak)
  { obligations := para.sentenceWords.filterMap fun sentence =>
      let own := items.filter fun (span, _) =>
        sentence.span.start ≤ span.start && span.start < sentence.span.stop
      if own.length < 2 || own.all (·.2) then none
      else some (raiseScope para sentence.span (own.map (·.1)))
    silent := found.filterMap fun (span, forms, raising) =>
      if !raising.isEmpty then none
      else (forms.find? fun form => form.kind == .scope).map fun form =>
        { kind := .scope, para := para.block.id, span, trigger := form.text } }

/-- Obligations of a kind whose forms come in two sorts, and the silent places of its narrow
forms: negations and correction forms for `NEGC`, start and end forms for `RANGE`. Matches are
taken in text order. A form of the first sort raises an obligation if the next match is a
form of the second sort in the same sentence; for `NEGC`, the second form can also be the
first word of the next sentence. The obligation spans from the first form to the second. -/
private def ofPairs (kind : Kind) (triggers : List Trigger) (para : Para) : Raised :=
  let isSecond (form : Trigger) : Bool := if kind == .negc then form.correction else form.closing
  let (found, quiet) := ((occurrences triggers [kind] para.words).map
    fun (form, _, span) => (form, span)).partition
      fun (form, span) => form.raises (para.rowOf span.start)
  let sentences := para.sentenceWords.map (·.span)
  let sentenceOf (word : Nat) : Option Nat :=
    sentences.findIdx? fun sentence => sentence.start ≤ word && word < sentence.stop
  let isPaired (first second : Span) : Bool :=
    match sentenceOf first.start, sentenceOf second.start with
    | some one, some other =>
      one == other ||
        (kind == .negc && other == one + 1 && sentences.any (·.start == second.start))
    | _, _ => false
  { obligations := (found.zip (found.drop 1)).filterMap fun ((form, first), (next, second)) =>
      if isSecond form || !isSecond next || !isPaired first second then none
      else
        let span : Span := ⟨first.start, second.stop⟩
        some {
          kind, para := para.block.id, span, origin := .trigger form.text
          question := question kind (.trigger form.text) <|
            if kind == .negc then s!"\"{para.quote first}\", before \"{para.quote second}\","
            else para.quote span }
    silent := quiet.map fun (form, span) =>
      { kind, para := para.block.id, span, trigger := form.text } }

/-- `CMP` obligations of a paragraph, and the silent places of the narrow forms of the kind.
The forms of the kind are comparatives and end forms. In a paragraph with a syntax annotation
in force, a word with the feature `Degree=Cmp` is also a comparative, unless a form of the
kind already matches it. Comparatives and end forms are taken in text order, and a
comparative raises an obligation unless the next of them is an end form in the same
sentence. -/
private def ofComparatives (triggers : List Trigger) (para : Para) : Raised :=
  let (found, quiet) := ((occurrences triggers [.cmp] para.words).map
    fun (form, _, span) => (form, span)).partition
      fun (form, span) => form.raises (para.rowOf span.start)
  let tagged := ((para.parse.map fun parse => Syntax.comparatives parse.rows).getD []).filter
    fun row => !found.any fun (_, span) => span.start ≤ row.word && row.word < span.stop
  let places : List (Origin × Span × Bool) :=
    sortBy (fun first second => first.2.1.start < second.2.1.start) <|
      (found.map fun (form, span) => (Origin.trigger form.text, span, form.closing)) ++
        tagged.map fun row => (Origin.comparative, ⟨row.word, row.word + 1⟩, false)
  let sentences := para.sentenceWords.map (·.span)
  let together (first second : Span) : Bool :=
    sentences.any fun sentence => sentence.start ≤ first.start && second.start < sentence.stop
  { obligations := (places.zip ((places.drop 1).map some ++ [none])).filterMap
      fun ((origin, span, closing), next) =>
        let hasStandard := next.any fun (_, other, closes) => closes && together span other
        if closing || hasStandard then none else some (raise para .cmp origin span)
    silent := quiet.map fun (form, span) =>
      { kind := .cmp, para := para.block.id, span, trigger := form.text } }

/-- `DEF` obligations of a paragraph with a syntax annotation in force: every singular noun
phrase with the determiner `the` whose noun has no earlier mention. `heard` holds the code of
every word in the earlier paragraphs. A word mentions the noun if its key is the key of the
noun's form or of its lemma. The obligation spans from the determiner to the noun. -/
private def ofDefinites (para : Para) (heard : List Nat) : List Obligation :=
  match para.parse with
  | none => []
  | some parse =>
    (Syntax.definites parse.rows).filterMap fun (determiner, noun) =>
      let names := [keyCode noun.form, keyCode noun.lemma]
      let before := heard ++
        (para.words.filter fun word => word.index < determiner.word).map (·.code)
      if before.any names.contains then none
      else some (raise para .definite .phrase ⟨determiner.word, noun.word + 1⟩)

/-- `QUOTE` obligations of a paragraph: one for every quotation that contains a word. -/
private def ofQuotations (para : Para) : List Obligation :=
  (para.quoted.filter fun span => span.start < span.stop).map (raise para .quote .quotation)

/-- Names citations for a question by their first keys, as in `the citation @smith2020` and
`the citations @smith2020, @lee2019 and @roe2021`. -/
def citationNames (keys : List String) : String :=
  match (keys.map ("@" ++ ·)).reverse with
  | [] => "no citation"
  | [only] => s!"the citation {only}"
  | last :: before => s!"the citations {", ".intercalate before.reverse} and {last}"

/-- `CITE` obligations of a paragraph: one for every sentence with at least one citation, at
the sentence's words. -/
private def ofCitations (para : Para) : List Obligation :=
  let placed := (citations para.block).filterMap fun cite =>
    (sentenceOf para cite).map fun index => (index, cite.key)
  para.sentences.zipIdx.filterMap fun (sentence, index) =>
    match (placed.filter (·.1 == index)).map (·.2) with
    | [] => none
    | keys =>
      some { kind := .cite, para := para.block.id, span := sentence, origin := .citation
             question := question .cite .citation (citationNames keys) }

/-- Key of the technical term that a word of a paragraph uses. The lemma in the word's row
takes precedence over the word's form. -/
private def termOf (lexicon : Lexicon) (terms : List Nat) (para : Para) (word : Word) :
    Option String :=
  match ((para.rowOf word.index).map (·.lemma)).filter lexicon.isTerm with
  | some lemma => some (formKey lemma)
  | none => if terms.contains word.code then some word.key else none

/-- Keys of the technical terms that the words of a place use, in word order. A term used
twice appears twice. -/
def termsOf (doc : Doc) (place : Place) : List String :=
  match doc.paras.find? (·.block.id == place.para) with
  | some para =>
    (para.words.filter fun word =>
      place.span.start ≤ word.index && word.index < place.span.stop).filterMap
      (termOf doc.lexicon doc.lexicon.termCodes para)
  | none => []

/-- `TERM` obligations of a paragraph: the first use of every technical term not in `known`
(the terms that earlier paragraphs use), and every use of a term that has senses in the
lexicon. Also returns the terms that the document uses up to the end of this paragraph. -/
private def ofTerms (lexicon : Lexicon) (para : Para) (known : List String) :
    List Obligation × List String :=
  let terms := lexicon.termCodes
  para.words.foldl (init := ([], known)) fun (found, seen) word =>
    match termOf lexicon terms para word with
    | some key =>
      let senses := lexicon.sensesOf key
      if seen.contains key && senses.isEmpty then (found, seen)
      else
        (found ++ [raise para .term (.term key senses) ⟨word.index, word.index + 1⟩],
         if seen.contains key then seen else seen ++ [key])
    | none => (found, seen)

/-- Obligations and silent places that the triggers of a kind raise in a paragraph. -/
private def ofTriggers (triggers : List Trigger) (kind : Kind) (para : Para) : Raised :=
  (occurrences triggers [kind] para.words).foldl (init := {}) fun raised (trigger, _, span) =>
    if trigger.raises (para.rowOf span.start) then
      { raised with obligations := raised.obligations ++
          [raise para kind (.trigger trigger.text) span] }
    else
      { raised with silent := raised.silent ++
          [{ kind, para := para.block.id, span, trigger := trigger.text }] }

/-- Obligations of a document, and the silent places of its narrow triggers. -/
def gen (doc : Doc) : Raised :=
  Prod.fst <| doc.paras.foldl (init := ({}, [], [])) fun (raised, known, heard) para =>
    let byTrigger := (Kind.all.filter (·.raisesAtTrigger)).map fun kind =>
      ofTriggers doc.lexicon.triggers kind para
    let scopes := ofScopes doc.lexicon.triggers para
    let denials := ofPairs .negc doc.lexicon.triggers para
    let ranges := ofPairs .range doc.lexicon.triggers para
    let comparisons := ofComparatives doc.lexicon.triggers para
    let triggered := byTrigger.flatMap (·.obligations)
    let quantified := (triggered.filter (·.kind == .quant)).map (·.span.start)
    let (terms, seen) := ofTerms doc.lexicon para known
    let found := ofSentences para ++ triggered ++ ofSubjects para quantified ++
      scopes.obligations ++ denials.obligations ++ terms ++ ranges.obligations ++
      comparisons.obligations ++ ofDefinites para heard ++ ofQuotations para ++
      ofCitations para
    let isBefore (start other : Nat) (kind otherKind : Kind) : Bool :=
      start < other || (start == other && kind.rank < otherKind.rank)
    ({ obligations := raised.obligations ++ sortBy
         (fun first second =>
           isBefore first.span.start second.span.start first.kind second.kind)
         found
       silent := raised.silent ++ sortBy
         (fun first second =>
           isBefore first.span.start second.span.start first.kind second.kind)
         (byTrigger.flatMap (·.silent) ++ scopes.silent ++ denials.silent ++
           ranges.silent ++ comparisons.silent) }, seen, heard ++ para.words.map (·.code))

/-- Obligations of a view: those it holds (`Doc.raised`), or those that `gen` computes if it
holds none. -/
def raisedOf (doc : Doc) : Raised := doc.raised.getD (gen doc)

/-- Obligations of kind `kind` in a view, in text order: those of `raisedOf` with that kind.
`NEGC`, `RANGE` and `QUOTE` do not depend on other kinds, so for a view that holds no
obligations only that kind is computed. A style rule that reads one of these kinds then does
not need every obligation of the document. -/
def obligationsOf (doc : Doc) (kind : Kind) : List Obligation :=
  match doc.raised, kind with
  | none, .negc | none, .range =>
    doc.paras.flatMap fun para => (ofPairs kind doc.lexicon.triggers para).obligations
  | none, .quote => doc.paras.flatMap ofQuotations
  | _, _ => ((raisedOf doc).obligations.filter (·.kind == kind))

/-- The view that holds the document's obligations. Functions that read obligations from such
a view (`raisedOf`) do not compute them again; this matters because a style check reads them
once for every rule and every reader. -/
def held (doc : Doc) : Doc := { doc with raised := some (gen doc) }

/-- Obligations of a document, for the checks of its readings and for a report. -/
structure Asked where
  /-- Obligations of the document, and the silent places of its narrow triggers. -/
  raised : Raised
  /-- Ids of the obligations that rest on a syntax annotation: the document without its
  annotations raises no obligation with these ids. -/
  bySyntax : List String
  deriving DecidableEq, Repr

/-- Every obligation of the document, in text order. -/
def Asked.obligations (found : Asked) : List Obligation := found.raised.obligations

/-- Obligations of a document, and the ids of those that rest on its syntax annotations.
These are clause units, quantities of bare plural subjects, comparatives that only the
annotation marks, definite noun phrases and obligations of narrow triggers. A sentence's unit
and question are among them too if the annotation moves the start of the sentence. A
document with no annotation in force has none of them. -/
def asked (doc : Doc) : Asked :=
  let raised := gen doc
  let before := if doc.readers.isEmpty then raised.obligations.map (·.id)
    else (gen doc.plain).obligations.map (·.id)
  { raised
    bySyntax := (raised.obligations.filter fun obligation =>
      !before.contains obligation.id).map (·.id) }

/-- Readers of the syntax annotations that some obligations rest on: for every obligation
whose id is in `bySyntax` (raised only by a syntax annotation), the reader whose annotation is
in force for its paragraph. A finding that reads such an obligation also rests on that
reader. -/
def annotators (doc : Doc) (bySyntax : List String) (obligations : List Obligation) :
    List String :=
  ((obligations.filter fun obligation => bySyntax.contains obligation.id).filterMap
    fun obligation => doc.readerOf obligation.para).eraseDups

/-- Obligations of paragraph `para` that its syntax annotation adds: the document without that
paragraph's annotation raises no obligation with their ids. -/
def addedBySyntax (doc : Doc) (para : ParaId) : List Obligation :=
  let before := (gen (doc.plainAt para)).obligations.map (·.id)
  (gen doc).obligations.filter fun obligation =>
    obligation.para == para && !before.contains obligation.id

/-- Obligations and silent places of the paragraphs `paras`, in the order of `paras`. The
first use of a technical term and the first mention of a noun are facts about the whole
document, so a caller computes the document's obligations first and then selects those of
some paragraphs. -/
def Raised.ofParas (raised : Raised) (paras : List ParaId) : Raised :=
  { obligations := paras.flatMap fun para => raised.obligations.filter (·.para == para)
    silent := paras.flatMap fun para => raised.silent.filter (·.para == para) }

/-- Obligations and silent places of the kinds `kinds`. -/
def Raised.ofKinds (raised : Raised) (kinds : List Kind) : Raised :=
  { obligations := raised.obligations.filter fun obligation => kinds.contains obligation.kind
    silent := raised.silent.filter fun place => kinds.contains place.kind }

/-- Number of silent places of every narrow trigger, as the kind, the trigger's text and the
count. Triggers are ordered by their first silent place. -/
def Raised.silentCounts (raised : Raised) : List (Kind × String × Nat) :=
  let keys := (raised.silent.map fun place => (place.kind, place.trigger)).eraseDups
  keys.map fun (kind, trigger) =>
    (kind, trigger,
     (raised.silent.filter fun place => place.kind == kind && place.trigger == trigger).length)

end Baroco.Oblig
