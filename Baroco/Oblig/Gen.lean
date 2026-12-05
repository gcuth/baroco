import Baroco.Citation

/-!
# The obligations of a document

`gen` computes the obligations of a document: a pure function of its words,
of the triggers of its lexicon and, where a paragraph has one, of its syntax
annotation (the specification, section 8.1).

A sentence raises an obligation of the kind `UNIT`, and a sentence that ends
in a question mark raises one of the kind `QUEST` too. The sentences of a
paragraph with a syntax annotation in force are those of the annotation. Each
other paragraph has its provisional sentences.

In a paragraph with a syntax annotation in force, the head of each clause
raises an obligation of the kind `UNIT` at its word. A reading answers it
with a unit that has the word: the unit of the clause, or the unit of a clause
that the clause is a part of. The unit of a sentence is at the first word of
the sentence. If this word is the head of a clause, the word has one unit,
that of the clause: a unit with the head is a unit of the sentence too.

A trigger of the lexicon raises an obligation of its kind at each place where
its forms match the words. At a word, the trigger with the most forms wins,
and no trigger of the kind starts inside the words of a match. The kinds do
not hide each other: the words of the connective `it follows that` also raise
a reference for `it`. The answer to such a question is short (`expletive`),
and a rule that left it out could hide a real question.

In a paragraph with a syntax annotation in force, a bare plural subject of a
clause in the present tense raises an obligation of the kind `QUANT` at its
word: `dogs bark` does not say how many dogs. A subject with a trigger of the
kind at its word, or at a word of its dependents, has the obligation of the
trigger only.

A sentence with two scope-bearing items or more raises an obligation of the
kind `SCOPE`. A scope-bearing item is a place where a form of the kinds
`SCOPE`, `MODAL` or `QUANT` matches the words. The forms of the three kinds
match as one list, so `a few` is one item, and `no one` is one item. An item
is weak if each form that matches its words is weak, as the form `a` is. A
weak item is an item too, but a sentence whose items are all weak raises
nothing. The obligation is at the words of the sentence, and it lists its
items: an answer names an item by its first word.

A negation with a correction form after it raises an obligation of the kind
`NEGC`: `not ..., but ...`. The forms of this kind in the lexicon are the
negations and the correction forms. The correction form is in the sentence
of the negation, or it is the first word of the next sentence, and no other
form of the kind is between the two. The obligation is at the words from the
negation to the correction form.

The start form of a range with an end form after it raises an obligation of
the kind `RANGE`: `from ... to ...`. The end form is in the sentence of the
start form, and no other form of the kind is between the two. The obligation
is at the words from the start form to the end form.

A comparative with no end form after it raises an obligation of the kind
`CMP`: `the new tool is faster` does not say what the tool is faster than.
The forms of this kind in the lexicon are the comparatives, such as `more`,
and the end forms, such as `than`. In a paragraph with a syntax annotation in
force, a word with the feature `Degree=Cmp` is a comparative too. A
comparative raises no obligation if the next form of the kind after it is an
end form in its sentence: the words after the end form give the standard.

In a paragraph with a syntax annotation in force, a singular noun phrase with
the determiner `the` raises an obligation of the kind `DEF`, if no earlier
word of the document mentions its noun: `the door` after no word `door` does
not say which door. A word mentions the noun if its key is the key of the
form of the noun, or the key of its lemma. The obligation is at the words
from the determiner to the noun. As the kind `TERM` does, this kind depends
on the paragraphs before the paragraph of the obligation.

A quotation raises an obligation of the kind `QUOTE` at its words: the words
between two double quotation marks, or the words of a block quotation. A
sentence with one citation or more raises an obligation of the kind `CITE` at
its words. A citation has no words, and `sentenceOf` gives its sentence. The
question names each citation of the sentence by its first key.

A word with the register `technical` in the lexicon is a use of a technical
term. The first use of each term in the document raises an obligation of the
kind `TERM`. The term of a word is its lemma, if the paragraph has a syntax
annotation in force and the lemma has the register, so two forms of one lemma
are one term. If not, it is the form of the word. The obligations of this
kind depend on the paragraphs before them. If the lexicon gives
senses to a term, the text uses the term in more than one sense: each use of
the term then raises an obligation, and its question names the senses.

A narrow trigger raises an obligation only where the row of its first word
has one of its parts of speech. Each other place of a narrow trigger is a
silent place: the result lists these places, so that a report can count them
(principle P2).

The obligations of a paragraph are in the order of their first words, and at
one word in the order of the kinds.
-/

namespace Baroco.Oblig

open Baroco.Source

/-- The question of an obligation of a kind, as text for a reader (the specification,
section 8.2). `quote` is the words of the text that raise the obligation. A sentence raises
the kinds `UNIT` and `QUEST`, and the question does not quote it. The head of a clause
raises the kind `UNIT` too, and a bare plural subject raises the kind `QUANT`. For the kind
`SCOPE`, `quote` is the list of the scope-bearing items of the sentence. For the kind `NEGC`,
`quote` names the negation and the correction form, and for the kind `RANGE` it has the words
of the obligation. A quotation raises the kind `QUOTE`, and the question does not quote it.
For the kind `CITE`, `quote` names the citations of the sentence. A trigger raises each other
obligation. -/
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

/-- The obligation of a kind at some words of a paragraph, with its question. -/
private def raise (para : Para) (kind : Kind) (origin : Origin) (span : Span) : Obligation :=
  { kind, para := para.block.id, span, origin, question := question kind origin (para.quote span) }

/-- The obligations that the sentences and the clauses of a paragraph raise. A sentence with
a word raises a unit, and a question if it ends in a question mark. In a paragraph with a
syntax annotation in force, the head of each clause raises a unit at its word. The sentence
then raises no unit if its first word is such a head. -/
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

/-- The obligations of the kind `QUANT` that the bare plural subjects of a paragraph raise,
in a paragraph with a syntax annotation in force. `taken` has the first words of the
obligations that the triggers of the kind raise. A subject raises nothing if such a word is
the subject or one of its dependents: `few dogs` has the question of the word `few`. -/
private def ofSubjects (para : Para) (taken : List Nat) : List Obligation :=
  match para.parse with
  | none => []
  | some parse =>
    (Syntax.barePluralSubjects parse.rows).filterMap fun row =>
      let isAsked := taken.contains row.word ||
        (Syntax.children parse.rows row.word).any (taken.contains ·.word)
      if isAsked then none else some (raise para .quant .subject ⟨row.word, row.word + 1⟩)

/-- The matches of the triggers of the kinds `kinds` in the words of a paragraph. Each match
has its words, the first trigger that matches these words, and the other triggers that match
them. No match starts inside the match before it.

The work at a word is small. The triggers of the kinds are found one time for the
paragraph. At a word, the key of the word is computed one time, and only a trigger that can
start there is compared with the words: its first form is this key or the form `*`. -/
private def occurrences (triggers : List Trigger) (kinds : List Kind) (words : List Word) :
    List (Trigger × List Trigger × Span) :=
  scan ((triggers.filter fun trigger => kinds.contains trigger.kind).map fun trigger =>
    (trigger, trigger.codes)) 0 words
where
  /-- The matches of the triggers `own` in some words, each trigger with the numbers of its
  forms. `skip` is the number of words at the start that are inside the match before
  them. -/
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

/-- The obligation of the kind `SCOPE` of a sentence with the scope-bearing items `items`.
The question names each item: its words, and the number of its first word. -/
private def raiseScope (para : Para) (sentence : Span) (items : List Span) : Obligation :=
  let named := items.map fun item =>
    s!"\"{para.quote item}\" ({item.start})"
  { kind := .scope, para := para.block.id, span := sentence, origin := .sentence, items
    question := question .scope .sentence (", ".intercalate named) }

/-- The obligations of the kind `SCOPE` of a paragraph, and the silent places of the narrow
forms of this kind. A match of the scope-bearing forms is an item if one of its forms raises
an obligation at the row of its first word. The item is weak if each such form is weak. An
item is in the sentence of its first word. A sentence with two items or more raises an
obligation, unless each of its items is weak. -/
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

/-- The obligations of a kind whose forms are of two sorts, and the silent places of the
narrow forms of this kind: a negation and a correction form for the kind `NEGC`, and a start
form and an end form for the kind `RANGE`. The matches of the forms of the kind are in text
order. A form of the first sort raises an obligation if the next match is a form of the
second sort in its sentence. For the kind `NEGC`, the second form can be the first word of
the next sentence too. The obligation has the words from the first form to the second
one. -/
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

/-- The obligations of the kind `CMP` of a paragraph, and the silent places of the narrow
forms of this kind. The forms of the kind are comparatives and end forms. In a paragraph with
a syntax annotation in force, a word with the feature `Degree=Cmp` is a comparative too, if
no form of the kind matches its word. The comparatives and the end forms are in text order.
A comparative raises an obligation unless the next of them is an end form in its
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

/-- The obligations of the kind `DEF` of a paragraph with a syntax annotation in force: each
singular noun phrase with the determiner `the` whose noun has no earlier mention. `heard` has
the number of each word of the paragraphs before this one. A word mentions the noun if its
key is the key of the form of the noun, or the key of its lemma. The obligation has the words
from the determiner to the noun. -/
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

/-- The obligations of the kind `QUOTE` of a paragraph: each quotation with a word. -/
private def ofQuotations (para : Para) : List Obligation :=
  (para.quoted.filter fun span => span.start < span.stop).map (raise para .quote .quotation)

/-- Some citations as text for a question: the first key of each one, as in `the citation
@smith2020` and `the citations @smith2020, @lee2019 and @roe2021`. -/
def citationNames (keys : List String) : String :=
  match (keys.map ("@" ++ ·)).reverse with
  | [] => "no citation"
  | [only] => s!"the citation {only}"
  | last :: before => s!"the citations {", ".intercalate before.reverse} and {last}"

/-- The obligations of the kind `CITE` of a paragraph: each sentence with one citation or
more, at the words of the sentence. -/
private def ofCitations (para : Para) : List Obligation :=
  let placed := (citations para.block).filterMap fun cite =>
    (sentenceOf para cite).map fun index => (index, cite.key)
  para.sentences.zipIdx.filterMap fun (sentence, index) =>
    match (placed.filter (·.1 == index)).map (·.2) with
    | [] => none
    | keys =>
      some { kind := .cite, para := para.block.id, span := sentence, origin := .citation
             question := question .cite .citation (citationNames keys) }

/-- The key of the technical term that a word of a paragraph is a use of. The lemma of the
row of the word comes first, and then the form of the word. -/
private def termOf (lexicon : Lexicon) (terms : List Nat) (para : Para) (word : Word) :
    Option String :=
  match ((para.rowOf word.index).map (·.lemma)).filter lexicon.isTerm with
  | some lemma => some (formKey lemma)
  | none => if terms.contains word.code then some word.key else none

/-- The keys of the technical terms that the words of a place use, in the order of the
words. A term that the words use two times is in the list two times. -/
def termsOf (doc : Doc) (place : Place) : List String :=
  match doc.paras.find? (·.block.id == place.para) with
  | some para =>
    (para.words.filter fun word =>
      place.span.start ≤ word.index && word.index < place.span.stop).filterMap
      (termOf doc.lexicon doc.lexicon.termCodes para)
  | none => []

/-- The obligations of the kind `TERM` of a paragraph: the first use of each technical term
that is not among the terms `known`, which the paragraphs before this one use, and each use
of a term that has senses in the lexicon. The result has the terms that the document uses to
the end of this paragraph. -/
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

/-- The obligations and the silent places that the triggers of a kind raise in a
paragraph. -/
private def ofTriggers (triggers : List Trigger) (kind : Kind) (para : Para) : Raised :=
  (occurrences triggers [kind] para.words).foldl (init := {}) fun raised (trigger, _, span) =>
    if trigger.raises (para.rowOf span.start) then
      { raised with obligations := raised.obligations ++
          [raise para kind (.trigger trigger.text) span] }
    else
      { raised with silent := raised.silent ++
          [{ kind, para := para.block.id, span, trigger := trigger.text }] }

/-- The obligations of a document, and the silent places of its narrow triggers. -/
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

/-- The obligations of a view: those that the view holds (`Doc.raised`), or those of `gen`
for a view that holds none. -/
def raisedOf (doc : Doc) : Raised := doc.raised.getD (gen doc)

/-- The obligations of the kind `kind` of a view, in text order: those of `raisedOf` with
this kind. The kinds `NEGC`, `RANGE` and `QUOTE` do not depend on the other kinds. For a view
that holds no obligations, the function computes the obligations of such a kind only: a
style rule that reads one of these kinds then does not need each obligation of the
document. -/
def obligationsOf (doc : Doc) (kind : Kind) : List Obligation :=
  match doc.raised, kind with
  | none, .negc | none, .range =>
    doc.paras.flatMap fun para => (ofPairs kind doc.lexicon.triggers para).obligations
  | none, .quote => doc.paras.flatMap ofQuotations
  | _, _ => ((raisedOf doc).obligations.filter (·.kind == kind))

/-- The view of a document that holds the obligations of the document. A function that reads
the obligations of such a view (`raisedOf`) does not compute them again: a style check reads
them one time for each rule and each reader. -/
def held (doc : Doc) : Doc := { doc with raised := some (gen doc) }

/-- The obligations of a document for the checks of its readings and for a report. -/
structure Asked where
  /-- The obligations of the document, and the silent places of its narrow triggers. -/
  raised : Raised
  /-- The ids of the obligations that rest on a syntax annotation: the document without its
  annotations raises no obligation with these ids. -/
  bySyntax : List String
  deriving DecidableEq, Repr

/-- Each obligation of the document, in text order. -/
def Asked.obligations (found : Asked) : List Obligation := found.raised.obligations

/-- The obligations of a document, and the ids of those that rest on its syntax annotations.
These are the units of the clauses, the quantities of the bare plural subjects, the
comparatives that only the annotation marks, the definite noun phrases and the obligations of
the narrow triggers. The unit of a
sentence and the question of a sentence are among them too if the annotation moves the start
of the sentence. A document with no annotation in force has none of them. -/
def asked (doc : Doc) : Asked :=
  let raised := gen doc
  let before := if doc.readers.isEmpty then raised.obligations.map (·.id)
    else (gen doc.plain).obligations.map (·.id)
  { raised
    bySyntax := (raised.obligations.filter fun obligation =>
      !before.contains obligation.id).map (·.id) }

/-- The readers of the syntax annotations that some obligations rest on: for each obligation
with an id of `bySyntax`, which only a syntax annotation raises, the reader of the annotation
in force for its paragraph. A finding that reads such an obligation rests on this reader
too. -/
def annotators (doc : Doc) (bySyntax : List String) (obligations : List Obligation) :
    List String :=
  ((obligations.filter fun obligation => bySyntax.contains obligation.id).filterMap
    fun obligation => doc.readerOf obligation.para).eraseDups

/-- The obligations of the paragraph `para` that its syntax annotation adds: the document
with no annotation of this paragraph raises no obligation with their ids. -/
def addedBySyntax (doc : Doc) (para : ParaId) : List Obligation :=
  let before := (gen (doc.plainAt para)).obligations.map (·.id)
  (gen doc).obligations.filter fun obligation =>
    obligation.para == para && !before.contains obligation.id

/-- The obligations and the silent places of the paragraphs `paras`, in the order of these
paragraphs. The first use of a technical term and the first mention of a noun are facts about
the document, so a caller
computes the obligations of the document and then takes those of some paragraphs. -/
def Raised.ofParas (raised : Raised) (paras : List ParaId) : Raised :=
  { obligations := paras.flatMap fun para => raised.obligations.filter (·.para == para)
    silent := paras.flatMap fun para => raised.silent.filter (·.para == para) }

/-- The obligations and the silent places of the kinds `kinds`. -/
def Raised.ofKinds (raised : Raised) (kinds : List Kind) : Raised :=
  { obligations := raised.obligations.filter fun obligation => kinds.contains obligation.kind
    silent := raised.silent.filter fun place => kinds.contains place.kind }

/-- The number of silent places of each narrow trigger: the kind, the text of the trigger and
the number of its places. The triggers are in the order of their first silent place. -/
def Raised.silentCounts (raised : Raised) : List (Kind × String × Nat) :=
  let keys := (raised.silent.map fun place => (place.kind, place.trigger)).eraseDups
  keys.map fun (kind, trigger) =>
    (kind, trigger,
     (raised.silent.filter fun place => place.kind == kind && place.trigger == trigger).length)

end Baroco.Oblig
