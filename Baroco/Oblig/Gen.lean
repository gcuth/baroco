import Baroco.Doc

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

A narrow trigger raises an obligation only where the row of its first word
has one of its parts of speech. Each other place of a narrow trigger is a
silent place: the result lists these places, so that a report can count them
(principle P2).

The obligations of a paragraph are in the order of their first words, and at
one word in the order of the kinds.
-/

namespace Baroco.Oblig

open Baroco.Source

/-- A place where a narrow trigger matches the words and raises no obligation. -/
structure Silent where
  /-- The kind of obligation of the trigger. -/
  kind : Kind
  /-- The paragraph. -/
  para : ParaId
  /-- The words that the trigger matches. -/
  span : Span
  /-- The text of the trigger. -/
  trigger : String
  deriving DecidableEq, Repr

/-- The obligations of a document, and the silent places of its narrow triggers. -/
structure Raised where
  /-- The obligations, in text order. -/
  obligations : List Obligation := []
  /-- The places where a narrow trigger raised no obligation, in text order. -/
  silent : List Silent := []
  deriving DecidableEq, Repr

/-- The question of an obligation of a kind, as text for a reader (the specification,
section 8.2). `quote` is the words of the text that raise the obligation. A sentence raises
the kinds `UNIT` and `QUEST`, and the question does not quote it. The head of a clause
raises the kind `UNIT` too, and a bare plural subject raises the kind `QUANT`. A trigger
raises each other obligation. -/
def question (kind : Kind) (origin : Origin) (quote : String) : String :=
  match kind with
  | .unit =>
    match origin with
    | .clause =>
      s!"What does the clause with the head \"{quote}\" say, with what force, and who says it?"
    | .sentence | .subject | .trigger _ =>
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
  | .modal => s!"Which kind of modality does \"{quote}\" have?"
  | .quant =>
    match origin with
    | .subject => s!"How many \"{quote}\" does the clause speak of?"
    | .sentence | .clause | .trigger _ => s!"How many does \"{quote}\" say, and of which things?"

/-- The obligation of a kind at some words of a paragraph, with its question. -/
private def raise (para : Para) (kind : Kind) (origin : Origin) (span : Span) : Obligation :=
  let quote := ((para.block.quote span).map String.ofList).getD ""
  { kind, para := para.block.id, span, origin, question := question kind origin quote }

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

/-- The matches of the triggers of the kind `kind` in some words of a paragraph: each match
has its trigger and its words. `skip` is the number of words at the start that are inside
the match before them. -/
private def occurrences (triggers : List Trigger) (kind : Kind) : Nat → List Word →
    List (Trigger × Span)
  | _, [] => []
  | skip + 1, _ :: rest => occurrences triggers kind skip rest
  | 0, word :: rest =>
    match triggerAt triggers kind (word :: rest) with
    | some trigger =>
      (trigger, ⟨word.index, word.index + trigger.forms.length⟩) ::
        occurrences triggers kind (trigger.forms.length - 1) rest
    | none => occurrences triggers kind 0 rest

/-- The obligations and the silent places that the triggers of a kind raise in a
paragraph. -/
private def ofTriggers (triggers : List Trigger) (kind : Kind) (para : Para) : Raised :=
  (occurrences triggers kind 0 para.words).foldl (init := {}) fun raised (trigger, span) =>
    if trigger.raises (para.rowOf span.start) then
      { raised with obligations := raised.obligations ++
          [raise para kind (.trigger trigger.text) span] }
    else
      { raised with silent := raised.silent ++
          [{ kind, para := para.block.id, span, trigger := trigger.text }] }

/-- The obligations of a document, and the silent places of its narrow triggers. -/
def gen (doc : Doc) : Raised :=
  doc.paras.foldl (init := {}) fun raised para =>
    let byTrigger := (Kind.all.filter (·.hasTriggers)).map fun kind =>
      ofTriggers doc.lexicon.triggers kind para
    let triggered := byTrigger.flatMap (·.obligations)
    let quantified := (triggered.filter (·.kind == .quant)).map (·.span.start)
    let found := ofSentences para ++ triggered ++ ofSubjects para quantified
    { obligations := raised.obligations ++ sortBy
        (fun first second =>
          first.span.start < second.span.start ||
          (first.span.start == second.span.start && first.kind.rank < second.kind.rank))
        found
      silent := raised.silent ++ sortBy (fun first second => first.span.start < second.span.start)
        (byTrigger.flatMap (·.silent)) }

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
These are the units of the clauses, the quantities of the bare plural subjects and the
obligations of the narrow triggers. The unit of a
sentence and the question of a sentence are among them too if the annotation moves the start
of the sentence. A document with no annotation in force has none of them. -/
def asked (doc : Doc) : Asked :=
  let raised := gen doc
  let before := if doc.readers.isEmpty then raised.obligations.map (·.id)
    else (gen doc.plain).obligations.map (·.id)
  { raised
    bySyntax := (raised.obligations.filter fun obligation =>
      !before.contains obligation.id).map (·.id) }

/-- The obligations that the syntax annotations of a document add: the document without its
annotations raises no obligation with their ids. -/
def addedBySyntax (doc : Doc) : List Obligation :=
  let found := asked doc
  found.obligations.filter fun obligation => found.bySyntax.contains obligation.id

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
