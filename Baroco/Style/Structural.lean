import Baroco.Counted
import Baroco.Style.Citation
import Baroco.Style.Lexical
import Baroco.Style.Pattern
import Baroco.Style.Sentences

/-!
# Detectors that read the tree of a syntax annotation

These detectors read the typed rows of the syntax annotation that is in force
for a paragraph (`Para.parse`). A paragraph with no annotation gives them
nothing: such a detector is the whole of a rule that needs the syntax layer,
or it refines a rule that runs on the words.

Some rules ask who does the action of a clause. The answer is the subject of
the clause (`Syntax.subjectOf`). A person is a proper noun, or a word of the
class `person` of the lexicon.
-/

namespace Baroco.Style

open Baroco.Source
open Baroco.Syntax

/-- The name of the class of the lexicon with the words for people: pronouns and nouns. -/
def personClass : String := "person"

/-- Is the word a person: a proper noun, or a word whose form or lemma is in the class
`person` of the lexicon? -/
def isPerson (lexicon : Lexicon) (row : Row) : Bool :=
  row.upos == .propn || lexicon.has personClass row.form || lexicon.has personClass row.lemma

/-- The relative pronouns: a relative clause can start with one of them. -/
def relativePronouns : List String := ["that", "which", "who", "whom"]

/-- The word that does the action of a clause: the subject of the clause. If the clause is a
relative clause and its subject is a relative pronoun, this word is the noun that the clause
is about: in `the premise that does the work`, the premise does the work. -/
def actorOf (rows : List Row) (clause : Row) : Option Row :=
  (subjectOf rows clause).map fun subject =>
    if clause.relation == .aclRelcl && subject.upos == .pron &&
        relativePronouns.contains (formKey subject.lemma) then
      (headOf rows clause).getD subject
    else subject

/-! ## Doing work -/

/--
The hits of the pattern "doing work", with the syntax layer.

In a paragraph with no annotation, each hit of the words is a hit
(`doingWork`). In a paragraph with an annotation, a hit of the words is a hit
only if the word `work` is below the form of `do` in the tree, and the clause
of that form has a subject that is no person. So `does the argument work?` is
no hit, because `work` is the verb, and `we do the hard work` is none, because
people do work.
-/
def doingWorkRefined (doc : Doc) : List Hit :=
  (doingWork doc).filter fun hit =>
    match doc.parseOf hit.para with
    | none => true
    | some parse =>
      match rowAt parse.rows hit.span.start, rowAt parse.rows (hit.span.stop - 1) with
      | some verb, some work =>
        isBelow parse.rows verb.word work.word &&
        (actorOf parse.rows verb).any fun actor => !isPerson doc.lexicon actor
      | _, _ => false

/-! ## Copula verbs -/

/-- The name of the class of the lexicon with the lemmas of the verbs that can stand for a
form of `be`, such as `mark` and `represent`. -/
def copulaVerbClass : String := "copula-verb"

/--
The hits of copula verbs: a verb whose lemma is in the class `copula-verb`,
with a noun as its object, as in `this result represents a major advance`.
The hit is the words from the verb to the end of the noun phrase of the
object.

A clause whose subject is a person is no hit: in `she represents the union`,
the verb does not stand for a form of `be`. A paragraph with no annotation
gives no hit.
-/
def copulaVerbs (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      parse.rows.filterMap fun row =>
        let object := (children parse.rows row.word).find? fun child =>
          child.relation == .obj && child.upos == .noun
        let byPerson := (actorOf parse.rows row).any (isPerson doc.lexicon)
        if row.upos == .verb && doc.lexicon.has copulaVerbClass row.lemma && !byPerson then
          (object.bind fun noun => spanOf (row :: nounPhrase parse.rows noun)).map fun span =>
            { para := para.block.id, span
              why := s!"\"{formKey row.lemma}\" with a noun phrase as its object" }
        else none

/-! ## Adverbs in -ly -/

/-- The name of the class of the lexicon with the adverbs in `-ly` that do not count for the
adverb load, such as `only` and `early`. -/
def plainLyClass : String := "plain-ly"

/-- Does the key of the form end in the characters `ending`, after one character or more? -/
private def hasEnding (ending : String) (form : String) : Bool :=
  let chars := (formKey form).toList
  chars.length > ending.length && chars.drop (chars.length - ending.length) == ending.toList

/-- The hits of the adverb load: each word with the part of speech `ADV` whose form ends in
`-ly`, if the form is not in the class `plain-ly`. A paragraph with no annotation gives no
hit. -/
def adverbLoad (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      parse.rows.filterMap fun row =>
        if row.upos == .adv && hasEnding "ly" row.form &&
            !doc.lexicon.has plainLyClass row.form then
          some { para := para.block.id, span := ⟨row.word, row.word + 1⟩
                 why := "an adverb in -ly" }
        else none

/-! ## Triads -/

/-- The hits of triads: a coordination of three like conjuncts. A word with two conjuncts is
a hit if the three words have one part of speech. The hit is the words from the first
conjunct to the end of the last one. A paragraph with no annotation gives no hit. -/
def triads (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      parse.rows.filterMap fun row =>
        match (children parse.rows row.word).filter (·.relation == .conj) with
        | [second, third] =>
          if second.upos == row.upos && third.upos == row.upos then
            (spanOf (row :: subtree parse.rows third.word)).map fun span =>
              { para := para.block.id, span
                why := "a coordination of three words with the part of speech " ++
                  row.upos.name }
          else none
        | _ => none

/-! ## A participle clause at the end of a sentence -/

/--
The hits of trailing participle clauses: an adverbial clause (`advcl`) whose
head is a verb in `-ing`, after a comma, at the end of its sentence. The
clause is a hit if its verb is in the class `significance-verb`, or if the
noun phrase of its object has a word of the class `vague` or `significance`,
as in `..., highlighting the key role of the rule.`

The hit is the words of the clause, without the comma before it and without
the punctuation mark at the end of the sentence. A paragraph with no
annotation gives no hit.
-/
def trailingParticiples (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      let rows := parse.rows
      rows.filterMap fun row =>
        let isWord (other : Row) : Bool := other.upos != .punct
        let last := (rows.filter fun other => other.sentence == row.sentence && isWord other).getLast?
        let object := (children rows row.word).find? (·.relation == .obj)
        let inflated := rowInClass doc.lexicon "significance-verb" row ||
          object.any fun noun => (nounPhrase rows noun).any fun word =>
            rowInClass doc.lexicon "vague" word || rowInClass doc.lexicon "significance" word
        match spanOf ((subtree rows row.word).filter isWord), last with
        | some span, some final =>
          let afterComma := span.start > 0 && (rowAt rows (span.start - 1)).any fun before =>
            before.form == "," && before.sentence == row.sentence
          if row.relation.base == .advcl && row.upos == .verb && hasEnding "ing" row.form &&
              span.stop == final.word + 1 && afterComma && inflated then
            some { para := para.block.id, span
                   why := "a participle clause after a comma at the end of the sentence" }
          else none
        | _, _ => none

/-! ## A fragment with an -ing form as its root -/

/--
The hits of gerund fragments: a sentence whose root is a verb in `-ing`, with
no finite verb, after a full sentence of the same paragraph. A full sentence
has a finite verb.

A verb or an auxiliary with no feature `VerbForm` can be finite, so a
sentence with such a word is no fragment for this detector. The hit is the
sentence. A paragraph with no annotation gives no hit.
-/
def gerundFragments (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      let sentences := sentenceRows parse.rows
      (sentences.zip (sentences.drop 1)).filterMap fun (before, fragment) =>
        let rootInIng := fragment.any fun row =>
          row.head.isNone && row.upos == .verb && hasEnding "ing" row.form
        let canBeFinite := fragment.any fun row =>
          row.isFinite || (row.isVerb && (row.features.get "VerbForm").isNone)
        if rootInIng && !canBeFinite && before.any (·.isFinite) then
          (spanOf fragment).map fun span =>
            { para := para.block.id, span
              why := "a sentence with a form in -ing as its root and no finite verb" }
        else none

/-! ## Passive clauses with no agent -/

/-- The passive clauses of a paragraph with no agent: the head of each such clause has no
dependent with the relation `obl:agent`. Each clause has the span of its passive auxiliaries
and its verb. -/
def agentless (rows : List Row) : List (Row × Span) :=
  (clauseHeads rows).filterMap fun clause =>
    if isPassive rows clause && (agentOf rows clause).isNone then
      let auxiliaries := (children rows clause.word).filter (·.relation == .auxPass)
      (spanOf (clause :: auxiliaries)).map (clause, ·)
    else none

/-- The hits of agentless passives: each passive clause with no agent (`agentless`). The hit
is the passive auxiliaries and the verb of the clause. A paragraph with no annotation gives
no hit. -/
def agentlessPassives (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      (agentless parse.rows).map fun (_, span) =>
        { para := para.block.id, span, why := "a passive clause with no agent" }

/-! ## An action that is the subject of a light verb or of a copula -/

/-- The name of the class of the lexicon with the nouns that name an action, such as
`investigation` and `decision`. -/
def nominalClass : String := "nominal"

/-- The name of the class of the lexicon with the verbs that say little themselves, such as
`make`, `take` and `give`. -/
def lightClass : String := "light"

/-- The name of the class of the lexicon with the forms of the verb `be`. -/
def beClass : String := "be"

/-- The copula of a clause: the head of the clause if it is a form of `be`, as in `the
decision is that we go`, or the dependent of the head with the relation `cop`, as in `the
decision was hard`. -/
def copulaOf (lexicon : Lexicon) (rows : List Row) (clause : Row) : Option Row :=
  if clause.isVerb && rowInClass lexicon beClass clause then some clause
  else (children rows clause.word).find? (·.relation == .cop)

/-- The verb of a clause that says little, with its kind: the head of the clause if it is a
verb of the class `light`, or the copula of the clause. -/
def weakVerb (lexicon : Lexicon) (rows : List Row) (clause : Row) : Option (Row × String) :=
  if clause.isVerb && rowInClass lexicon lightClass clause then some (clause, "light verb")
  else (copulaOf lexicon rows clause).map (·, "copula")

/--
The hits of hidden actions: a clause whose subject is a noun of the class
`nominal`, where the verb of the clause is in the class `light` or is a
copula, as in `an investigation of the fire took place`. The action is in the
noun, and the verb says little.

The hit is the words from the noun phrase of the subject to the verb or the
copula. A paragraph with no annotation gives no hit.
-/
def hiddenActions (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      let rows := parse.rows
      (clauseHeads rows).filterMap fun clause =>
        (ownSubject rows clause).bind fun subject =>
          if subject.upos == .noun && rowInClass doc.lexicon nominalClass subject then
            (weakVerb doc.lexicon rows clause).bind fun (verb, kind) =>
              (spanOf (verb :: nounPhrase rows subject)).map fun span =>
                { para := para.block.id, span
                  why := s!"the action noun \"{formKey subject.form}\" is the subject of " ++
                    s!"the {kind} \"{formKey verb.form}\"" }
          else none

/-! ## A thing that does what only a person does -/

/-- The name of the class of the lexicon with the verbs that only a person does, such as
`argue` and `believe`. -/
def animateClass : String := "animate"

/-- The kinds of a chain that is about no actor: a thing, a place and an abstract thing. -/
def inanimateKinds : List Read.ChainKind := [.object, .abstract, .place]

/--
The hits of inanimate actors, in the view of a reader: an active clause whose
verb is in the class `animate`, where the word that does the action is of a
chain of the kind `object`, `abstract` or `place`, as in `the method assumes
that the list is complete`. The reader says what the chain is about: its
kind.

The word that does the action is the subject of the clause. A clause with no
subject of its own can share one, and the actor of a relative clause is the
noun that the clause is about (`actorOf`). The subject of a passive clause
does not do the action, so such a clause is no hit.

The hit is the words from the actor to the verb. A paragraph with no
annotation gives no hit, and so does a view with no reading.
-/
def inanimateActors (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      let rows := parse.rows
      (clauseHeads rows).filterMap fun clause =>
        if !clause.isVerb || !rowInClass doc.lexicon animateClass clause ||
            isPassive rows clause then none
        else
          (actorOf rows clause).bind fun actor =>
            (doc.chainAt para.block.id actor.word).bind fun chain =>
              if !inanimateKinds.contains chain.kind then none else
                (spanOf [actor, clause]).map fun span =>
                  { para := para.block.id, span
                    why := s!"\"{chain.label}\", a chain of the kind {chain.kind.name}, is " ++
                      s!"the subject of the verb \"{formKey clause.form}\"" }

/-! ## A subject that starts late -/

/-- The smallest number of words before the subject of a sentence that makes the subject
late. -/
def lateSubjectLimit : Nat := 12

/--
The hits of late subjects: a sentence where 12 words or more come before the
subject of its root. The subject starts at the first word of its subtree. The
count is the word count of a text: a punctuation mark is no word.

The hit is the noun phrase of the subject. A sentence whose root has no
subject is no hit, and a paragraph with no annotation gives no hit.
-/
def lateSubjects (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      let rows := parse.rows
      (sentenceRows rows).filterMap fun sentence =>
        (sentence.find? (·.head.isNone)).bind fun root =>
          (ownSubject rows root).bind fun subject =>
            (spanOf sentence).bind fun whole =>
            (spanOf (subtree rows subject.word)).bind fun phrase =>
              let before := wordCount <|
                (para.words.drop whole.start).take (phrase.start - whole.start)
              if before ≥ lateSubjectLimit then
                (spanOf (nounPhrase rows subject)).map fun span =>
                  { para := para.block.id, span
                    why := s!"the subject starts after {before} words" }
              else none

/-! ## Stacked asides -/

/-- The smallest number of words of a sentence with stacked asides. -/
def stackedAsidesLimit : Nat := 35

/--
The hits of stacked asides: a sentence of 35 words or more with a
parenthetical and a relative clause. A parenthetical is a word with the
relation `parataxis` or `appos`, or with a subtype of one of them. A relative
clause is a word with the relation `acl:relcl`.

The hit is the sentence. A paragraph with no annotation gives no hit.
-/
def stackedAsides (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      para.sentenceWords.filterMap fun sentence =>
        let rows := parse.rows.filter fun row =>
          sentence.span.start ≤ row.word && row.word < sentence.span.stop
        let aside := rows.any fun row =>
          row.relation.base == .parataxis || row.relation.base == .appos
        if sentence.length ≥ stackedAsidesLimit && aside && rows.any (·.relation == .aclRelcl) then
          some { para := para.block.id, span := sentence.span
                 why := s!"a sentence of {sentence.length} words with a parenthetical and a " ++
                   "relative clause" }
        else none

/-! ## Noun stacks -/

/-- The smallest number of nouns in a row that is a noun stack. -/
def nounStackLimit : Nat := 3

/--
The hits of noun stacks: three nouns or more in a row in one sentence, as in
`the employee compensation level evaluation`. A noun is a word with the part
of speech `NOUN`.

A noun whose form or lemma has the register `technical` is a declared term:
it is in no stack, and it ends a row of nouns. The hit is the nouns. A
paragraph with no annotation gives no hit.
-/
def nounStacks (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      let inStack (row : Row) : Bool :=
        row.upos == .noun && !doc.lexicon.isTerm row.form && !doc.lexicon.isTerm row.lemma
      (sentenceRows parse.rows).flatMap fun sentence =>
        (sentence.splitBy fun first second => inStack first == inStack second).filterMap
          fun run =>
            if run.all inStack && run.length ≥ nounStackLimit then
              (spanOf run).map fun span =>
                { para := para.block.id, span, why := s!"{run.length} nouns in a row" }
            else none

/-! ## A label that the text coins -/

/-- The name of the class of the lexicon with the nouns that make a label for a problem,
such as `paradox` and `trap`. -/
def problemNounClass : String := "problem-noun"

/-- The relations of a dependent of a noun that says what a label is about: an adjective, a
part of a compound, and a nominal modifier. -/
def labelRelations : List Relation := [.amod, .compound, .nmod]

/-- The labels of a paragraph with the rows `rows`: each noun of the class `problem-noun`
with a dependent that says what the label is about, as in `the complexity trap`. Each label
has its head, the words of its noun phrase, and its name: the lemmas of the words of the
phrase with no determiner, so that `the complexity trap` and `these complexity traps` are
one label. A head whose form or lemma has the register `technical` is a declared term, and
it is no label. -/
def labelsOf (lexicon : Lexicon) (rows : List Row) : List (Row × Span × String) :=
  rows.filterMap fun head =>
    let isLabel := (head.upos == .noun || head.upos == .propn) &&
      rowInClass lexicon problemNounClass head &&
      !lexicon.isTerm head.form && !lexicon.isTerm head.lemma &&
      (children rows head.word).any fun row => labelRelations.contains row.relation.base
    let phrase := nounPhrase rows head
    let name := " ".intercalate <|
      (phrase.filter fun row => row.relation.base != .det).map (formKey ·.lemma)
    if isLabel then (spanOf phrase).map (head, ·, name) else none

/-- The reason of the hit of a label. -/
def labelReason (name : String) : String := s!"the label \"{name}\""

/-- The reason of the hit of a label that recurs, in the view of a reader who finds no unit
that defines it. -/
def undefinedLabelReason (name : String) : String :=
  s!"the label \"{name}\" recurs, and no unit defines it"

/--
The hits of coined labels: a noun phrase whose head is a noun of the class
`problem-noun` that is no declared term, with a word that says what the label
is about, as in `the complexity trap` and `the paradox of choice`. A noun of
the class alone is no label: the rule is for a name that the text coins.

In the view of a reader, the hit is a ban with a reason of its own if the
label recurs and no unit defines it: the label is two times or more in the
paragraphs with an annotation, and no unit of the reading with the force
`define` or `stipulate` has the head of one of them.

The hit is the noun phrase. A paragraph with no annotation gives no hit.
-/
def coinedLabels (doc : Doc) : List Hit :=
  let found := doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      (labelsOf doc.lexicon parse.rows).map fun (head, span, name) =>
        (para.block.id, head.word, span, name)
  let isDefined (name : String) : Bool :=
    doc.reading.any fun reading => reading.units.any fun unit =>
      (unit.force == .define || unit.force == .stipulate) &&
        found.any fun (para, word, _, other) =>
          other == name && unit.place.para == para && unit.place.span.start ≤ word &&
            word < unit.place.span.stop
  found.map fun (para, _, span, name) =>
    let recurs := (found.filter (·.2.2.2 == name)).length ≥ 2
    if doc.reading.isSome && recurs && !isDefined name then
      { para, span, why := undefinedLabelReason name, severity := some .ban }
    else { para, span, why := labelReason name }

/-! ## A dash or a colon between two clauses -/

/-- Is the form a dash: one or more of the characters `-`, `–` and `—`, and no other
character? -/
def isDash (form : String) : Bool :=
  !form.isEmpty && form.toList.all fun char => char == '-' || char == '–' || char == '—'

/--
The hits of dramatic dashes and colons: a dash or a colon between a complete
clause and a clause with its own subject, as in `It was clear — the plan had
failed.`

A clause is before the mark if its head, and the subject among the dependents
of its head, are before the mark in the sentence. A clause is after the mark
in the same way. The mark is a hit if its head in the tree is the head of a
clause on one side, and the sentence has a clause on the other side. So a
colon before a list is no hit, and the dash of `pages 3 – 5` is none.

The hit is the mark. The hit for a colon has the severity `warn`. A paragraph
with no annotation gives no hit.
-/
def dramaticMarks (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      let rows := parse.rows
      rows.filterMap fun mark =>
        let colon := mark.form == ":"
        if !(colon || isDash mark.form) then none else
          let clauseOn (isBefore : Bool) (row : Row) : Bool :=
            let onSide (word : Nat) : Bool :=
              if isBefore then word < mark.word else word > mark.word
            row.sentence == mark.sentence && onSide row.word && isClauseHead rows row &&
              (ownSubject rows row).any fun subject => onSide subject.word
          let between := (headOf rows mark).any fun head =>
            (clauseOn true head && rows.any (clauseOn false)) ||
            (clauseOn false head && rows.any (clauseOn true))
          if between then
            some { para := para.block.id, span := ⟨mark.word, mark.word + 1⟩
                   why := s!"a complete clause, then a {if colon then "colon" else "dash"}, " ++
                     "then a clause with its own subject"
                   severity := if colon then some .warn else none }
          else none

/-! ## Clefts -/

/-- The first word of the subtree of a word that is no punctuation mark. -/
private def firstWordBelow (rows : List Row) (row : Row) : Option Row :=
  (subtree rows row.word).find? (·.upos != .punct)

/--
The parts of a cleft with `it` at a predicate: the word `it`, the copula and
the clause, as in `it is the plan that failed`.

The predicate has a copula, a dependent `it`, and after it a dependent clause
that starts with `that`. With `it` as an expletive (`expl`), each such clause
counts, as in `it is clear that the plan failed`. With `it` as a subject
(`nsubj`), the clause must be a relative clause (`acl:relcl` or
`advcl:relcl`): in `it is so simple that we can go`, the word `it` names a
thing.
-/
def itCleft (lexicon : Lexicon) (rows : List Row) (predicate : Row) : Option (Row × Row × Row) :=
  let below := children rows predicate.word
  (copulaOf lexicon rows predicate).bind fun copula =>
    (below.find? fun child =>
      formKey child.form == "it" &&
        (child.relation.base == .expl || child.relation.base == .nsubj)).bind fun it =>
      (below.find? fun child =>
        child.word > predicate.word && isClauseHead rows child &&
        (firstWordBelow rows child).any (formKey ·.form == "that") &&
        (it.relation.base == .expl || child.relation == .aclRelcl ||
          child.relation == .advclRelcl)).map fun clause => (it, copula, clause)

/--
The hits of clefts for emphasis.

One kind is the cleft with `it` (`itCleft`): the hit is the words from `it`
to `that`. The other kind is a clause that starts with `what` as the subject
of a copula, as in `what we need is a plan`: the subject is a clause
(`csubj`), or it has a relative clause. The hit is the subject and the
copula. A paragraph with no annotation gives no hit.
-/
def clefts (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      let rows := parse.rows
      (clauseHeads rows).flatMap fun predicate =>
        let withIt := (itCleft doc.lexicon rows predicate).bind fun (it, copula, clause) =>
          (firstWordBelow rows clause).bind fun that =>
            (spanOf [it, copula, predicate, that]).map fun span =>
              ({ para := para.block.id, span
                 why := "\"it\", a copula and a clause with \"that\"" } : Hit)
        let withWhat := (copulaOf doc.lexicon rows predicate).bind fun copula =>
          (ownSubject rows predicate).bind fun subject =>
            let isClause := subject.relation.base == .csubj ||
              (children rows subject.word).any (·.relation == .aclRelcl)
            if isClause && (firstWordBelow rows subject).any (formKey ·.form == "what") then
              (spanOf (copula :: subtree rows subject.word)).map fun span =>
                ({ para := para.block.id, span
                   why := "a clause with \"what\" as the subject of a copula" } : Hit)
            else none
        withIt.toList ++ withWhat.toList

/-! ## A relative clause with a verb only -/

/-- The relations of the dependents that extend a relative clause past its subject and its
verb: an object, a complement, an oblique, an adverbial or a clause. -/
def extensionRelations : List Relation :=
  [.obj, .iobj, .ccomp, .xcomp, .obl, .advcl, .advmod, .nmod, .csubj, .dep]

/--
The hits of bare relative clauses: a restrictive relative clause whose verb
has nothing after its subject and the gap, as in `code that people write` and
`papers people cite`. The clause starts a description and does not give it.

The head of the clause is a verb with the relation `acl:relcl`. No dependent
of the verb has one of the relations `extensionRelations`; the relative
pronoun at the start of the clause does not count, because it is the gap. A
clause after a comma or after an opening bracket is not restrictive. The
clause of a cleft with `it` is no hit, and a sentence whose root has an
expletive, such as `there are things we know`, has none.

The hit is the clause. A paragraph with no annotation gives no hit.
-/
def bareRelatives (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      let rows := parse.rows
      rows.filterMap fun verb =>
        if verb.relation != .aclRelcl || verb.upos != .verb then none else
          let clause := subtree rows verb.word
          let words := clause.filter (·.upos != .punct)
          let isGap (child : Row) : Bool :=
            child.upos == .pron && relativePronouns.contains (formKey child.form) &&
              words.head?.any (·.word == child.word)
          let extended := (children rows verb.word).any fun child =>
            !isGap child && extensionRelations.contains child.relation.base
          let setOff := clause.head?.any fun start =>
            start.upos == .punct ||
            (start.word > 0 && (rowAt rows (start.word - 1)).any fun before =>
              before.sentence == verb.sentence && (before.form == "," || before.form == "("))
          let inCleft := (headOf rows verb).any fun predicate =>
            (itCleft doc.lexicon rows predicate).any fun (_, _, found) => found.word == verb.word
          let withExpletive := rows.any fun root =>
            root.sentence == verb.sentence && root.head.isNone &&
              (children rows root.word).any (·.relation.base == .expl)
          if extended || setOff || inCleft || withExpletive then none else
            (spanOf words).map fun span =>
              { para := para.block.id, span
                why := "a relative clause whose verb has no object, complement or adverbial" }

/-! ## A short sentence with a word of significance -/

/-- The largest number of words of a short claim. -/
def shortClaimLimit : Nat := 6

/--
The hits of short claims: a sentence of at most 6 words that ends in an end
mark and has a word of the class `significance`, as in `This is crucial.`

In the view of a reader, such a sentence with no word of the class is a hit
too if it has an abstract subject, as in `Trust is fragile.`: the subject of
the root of the sentence is of a chain of the kind `abstract`.

The hit is the sentence. A paragraph with no annotation gives no hit: the
sentences are those of an annotation.
-/
def shortClaims (doc : Doc) : List Hit :=
  let marked := lexical "significance" doc
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      para.sentenceWords.filterMap fun sentence =>
        let isIn (word : Nat) : Bool := sentence.span.start ≤ word && word < sentence.span.stop
        let hasMark := marked.any fun hit =>
          hit.para == para.block.id && sentence.span.start ≤ hit.span.start &&
            hit.span.stop ≤ sentence.span.stop
        let isAbstract := (parse.rows.filter fun row => row.head.isNone && isIn row.word).any
          fun root => (subjectOf parse.rows root).any fun subject =>
            (doc.chainAt para.block.id subject.word).any (·.kind == .abstract)
        let reason :=
          if hasMark then some "a word of the class significance"
          else if isAbstract then some "an abstract subject"
          else none
        if sentence.hasEnd && 0 < sentence.length && sentence.length ≤ shortClaimLimit then
          reason.map fun found =>
            { para := para.block.id, span := sentence.span
              why := s!"a sentence of {counted sentence.length "word"} with {found}" }
        else none

/-! ## A modifier of one class on a noun of another class -/

/-- The relations of a modifier before a noun: an adjective, or a part of a compound. -/
def modifierRelations : List Relation := [.amod, .compound]

/--
The hits of pairs of classes, with the syntax layer: a word of the first class
of a pair in a modifier of a noun of the second class, as in `a crucial and
lasting moment`.

In a paragraph with no annotation, the hits are those of the words
(`adjacent`): a word of the first class directly before a word of the second
class. In a paragraph with an annotation, the tree decides. A hit is a word of
the second class with a dependent `amod` or `compound` whose subtree has a
word of the first class. The hit is the words from the one to the other. If
the word of the first class is directly before the noun, the hit is the same
as the hit of the words.
-/
def modified (pairs : List (String × String)) (doc : Doc) : List Hit :=
  ((adjacent pairs doc).filter fun hit => (doc.parseOf hit.para).isNone) ++
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      let rows := parse.rows
      rows.flatMap fun noun =>
        let classes := pairs.filter fun (_, second) => rowInClass doc.lexicon second noun
        if classes.isEmpty then [] else
          let modifiers := ((children rows noun.word).filter fun child =>
            modifierRelations.contains child.relation.base).flatMap fun child =>
              subtree rows child.word
          modifiers.filterMap fun word =>
            (classes.find? fun (first, _) => rowInClass doc.lexicon first word).bind
              fun (first, second) =>
                (spanOf [word, noun]).map fun span =>
                  { para := para.block.id, span
                    why :=
                      if word.word + 1 == noun.word then s!"class {first} before class {second}"
                      else s!"class {first} in a modifier of class {second}" }

/-! ## Vague attribution -/

/--
The hits of vague attributions: words that give a claim to no source that a
reader can name, in a sentence with no citation.

One kind is a phrase of the class `weasel`, such as `experts say`. The other
kind is a passive clause with no agent whose verb is in the class
`attribution`, such as `is seen as`: the hit is the passive auxiliaries and
the verb. A passive that shares a word with a phrase of the first kind gives
no second hit. A citation in the sentence is an attribution, so the sentence
has no hit. A paragraph with no annotation gives no hit.
-/
def vagueAttributions (doc : Doc) : List Hit :=
  let phrases := lexical "weasel" doc
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      let cited := (citations para.block).filterMap (sentenceOf para)
      let isCited (word : Nat) : Bool := (sentenceWith para word).any cited.contains
      let said := phrases.filter fun hit =>
        hit.para == para.block.id && !isCited hit.span.start
      let passive : List Hit := (agentless parse.rows).filterMap fun (verb, span) =>
        let inPhrase := said.any fun hit =>
          hit.span.start < span.stop && span.start < hit.span.stop
        if rowInClass doc.lexicon "attribution" verb && !isCited verb.word && !inPhrase then
          some { para := para.block.id, span
                 why := s!"a passive of the attribution verb \"{formKey verb.form}\" with " ++
                   "no agent" }
        else none
      said ++ passive

end Baroco.Style
