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

A trigger of the lexicon raises an obligation of its kind at each place where
its forms match the words. At a word, the trigger with the most forms wins,
and no trigger of the kind starts inside the words of a match. The kinds do
not hide each other: the words of the connective `it follows that` also raise
a reference for `it`. The answer to such a question is short (`expletive`),
and a rule that left it out could hide a real question.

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
section 8.2). A sentence raises the kinds `UNIT` and `QUEST`. A trigger raises each other
kind, and `quote` is the words of the text that the trigger matches. -/
def question (kind : Kind) (quote : String) : String :=
  match kind with
  | .unit => "What does this sentence say, with what force, and who says it?"
  | .quest => "Is this a real question, and where does the text answer it?"
  | .ref => s!"What does \"{quote}\" refer to?"
  | .conn => s!"Which relation does \"{quote}\" signal, and between which units?"
  | .attr =>
    s!"Whose view does \"{quote}\" introduce, how far does the view extend, and does the " ++
    "author endorse it?"
  | .stance => s!"What in the text supports the claim that \"{quote}\" marks?"
  | .prom => s!"What does \"{quote}\" promise, and where does the text deliver it?"
  | .back => s!"What does \"{quote}\" point at?"

/-- The obligations that the sentences of a paragraph raise: a unit for each sentence with a
word, and a question for each such sentence that ends in a question mark. -/
private def ofSentences (para : Para) : List Obligation :=
  para.sentenceWords.flatMap fun sentence =>
    if sentence.length == 0 then []
    else
      let raised (kind : Kind) : Obligation :=
        { kind, para := para.block.id, span := sentence.span, question := question kind ""
          origin := .sentence }
      raised .unit :: (if sentence.isQuestion then [raised .quest] else [])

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
      let quote := ((para.block.quote span).map String.ofList).getD trigger.text
      { raised with obligations := raised.obligations ++
          [{ kind, para := para.block.id, span, question := question kind quote
             origin := .trigger trigger.text }] }
    else
      { raised with silent := raised.silent ++
          [{ kind, para := para.block.id, span, trigger := trigger.text }] }

/-- The place of a kind in the order of the kinds. -/
private def rank (kind : Kind) : Nat := (Kind.all.takeWhile (· != kind)).length

/-- The obligations of a document, and the silent places of its narrow triggers. -/
def gen (doc : Doc) : Raised :=
  doc.paras.foldl (init := {}) fun raised para =>
    let byTrigger := (Kind.all.filter (·.hasTriggers)).map fun kind =>
      ofTriggers doc.lexicon.triggers kind para
    let found := ofSentences para ++ byTrigger.flatMap (·.obligations)
    { obligations := raised.obligations ++ sortBy
        (fun first second =>
          first.span.start < second.span.start ||
          (first.span.start == second.span.start && rank first.kind < rank second.kind))
        found
      silent := raised.silent ++ sortBy (fun first second => first.span.start < second.span.start)
        (byTrigger.flatMap (·.silent)) }

/-- The number of silent places of each narrow trigger: the kind, the text of the trigger and
the number of its places. The triggers are in the order of their first silent place. -/
def Raised.silentCounts (raised : Raised) : List (Kind × String × Nat) :=
  let keys := (raised.silent.map fun place => (place.kind, place.trigger)).eraseDups
  keys.map fun (kind, trigger) =>
    (kind, trigger,
     (raised.silent.filter fun place => place.kind == kind && place.trigger == trigger).length)

end Baroco.Oblig
