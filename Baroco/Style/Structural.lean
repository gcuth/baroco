import Baroco.Counted
import Baroco.Style.Citation
import Baroco.Style.Lexical
import Baroco.Style.Pattern
import Baroco.Style.Sentences

/-!
# Syntax tree detectors

These detectors read the typed rows of the syntax annotation in force for a paragraph
(`Para.parse`). A paragraph without an annotation gives them nothing, so each detector either
makes up the whole of a rule that needs the syntax layer, or refines a rule that runs on the
words.

Some rules ask who performs the action of a clause. The answer is the subject of the clause
(`Syntax.subjectOf`). A person is a proper noun, or a word in the lexicon class `person`.
-/

namespace Baroco.Style

open Baroco.Source
open Baroco.Syntax

/-- Name of the lexicon class of words for people: pronouns and nouns. -/
def personClass : String := "person"

/-- Whether the word denotes a person: a proper noun, or a word whose form or lemma is in the
lexicon class `person`. -/
def isPerson (lexicon : Lexicon) (row : Row) : Bool :=
  row.upos == .propn || lexicon.has personClass row.form || lexicon.has personClass row.lemma

/-- Relative pronouns, which can open a relative clause. -/
def relativePronouns : List String := ["that", "which", "who", "whom"]

/-- The word that performs the action of a clause: its subject. If the clause is a relative
clause whose subject is a relative pronoun, the actor is the noun the clause modifies: in
`the premise that does the work`, the premise does the work. -/
def actorOf (rows : List Row) (clause : Row) : Option Row :=
  (subjectOf rows clause).map fun subject =>
    if clause.relation == .aclRelcl && subject.upos == .pron &&
        relativePronouns.contains (formKey subject.lemma) then
      (headOf rows clause).getD subject
    else subject

/-! ## Doing work -/

/--
Hits for the pattern "doing work", refined by the syntax layer.

In a paragraph without an annotation, every word-level hit stands (`doingWork`). In a
paragraph with one, a word-level hit stands only if `work` is below the form of `do` in the
tree and the clause of that form has an actor (`actorOf`) that is not a person. So `does the
argument work?` is not a hit, because `work` is the verb, and neither is `we do the hard
work`, because people do work.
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

/-- Name of the lexicon class of verb lemmas that can stand in for a form of `be`, such as
`mark` and `represent`. -/
def copulaVerbClass : String := "copula-verb"

/--
Hits for copula verbs: a verb whose lemma is in the class `copula-verb`, with a noun as its
object, as in `this result represents a major advance`. The hit spans from the verb to the
end of the object's noun phrase.

A clause whose subject is a person is not a hit: in `she represents the union`, the verb
does not stand in for a form of `be`. A paragraph without an annotation has no hits.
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

/-- Name of the lexicon class of `-ly` adverbs that do not count towards the adverb load, such
as `only` and `early`. -/
def plainLyClass : String := "plain-ly"

/-- Whether the key of the form ends in `ending`, preceded by at least one character. -/
private def hasEnding (ending : String) (form : String) : Bool :=
  let chars := (formKey form).toList
  chars.length > ending.length && chars.drop (chars.length - ending.length) == ending.toList

/-- Hits for the adverb load: every word tagged `ADV` whose form ends in `-ly` and is not in
the class `plain-ly`. A paragraph without an annotation has no hits. -/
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

/-- Hits for triads: a coordination of three like conjuncts. A word with exactly two conjuncts
is a hit if all three words share a part of speech. The hit spans from the first conjunct to
the end of the last. A paragraph without an annotation has no hits. -/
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
Hits for trailing participle clauses: an adverbial clause (`advcl`) headed by a verb in
`-ing` that follows a comma and ends its sentence. The clause is a hit if its verb is in the
class `significance-verb`, or if its object's noun phrase contains a word of the class
`vague` or `significance`, as in `..., highlighting the key role of the rule.`

The hit covers the words of the clause, without the comma before it or the punctuation mark
at the end of the sentence. A paragraph without an annotation has no hits.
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
Hits for gerund fragments: a sentence whose root is a verb in `-ing` and which has no finite
verb, following a full sentence (one with a finite verb) in the same paragraph.

A verb or auxiliary without a `VerbForm` feature might be finite, so a sentence that
contains one is not treated as a fragment. The hit is the sentence. A paragraph without an
annotation has no hits.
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

/-- The passive clauses of a paragraph that have no agent: their head has no dependent with
the relation `obl:agent`. Each clause comes with the span of its passive auxiliaries and its
verb. -/
def agentless (rows : List Row) : List (Row × Span) :=
  (clauseHeads rows).filterMap fun clause =>
    if isPassive rows clause && (agentOf rows clause).isNone then
      let auxiliaries := (children rows clause.word).filter (·.relation == .auxPass)
      (spanOf (clause :: auxiliaries)).map (clause, ·)
    else none

/-- Hits for agentless passives: every passive clause with no agent (`agentless`). The hit
spans the passive auxiliaries and the verb. A paragraph without an annotation has no
hits. -/
def agentlessPassives (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      (agentless parse.rows).map fun (_, span) =>
        { para := para.block.id, span, why := "a passive clause with no agent" }

/-! ## An action noun as the subject of a light verb or copula -/

/-- Name of the lexicon class of nouns that name an action, such as `investigation` and
`decision`. -/
def nominalClass : String := "nominal"

/-- Name of the lexicon class of verbs that say little by themselves, such as `make`, `take`
and `give`. -/
def lightClass : String := "light"

/-- Name of the lexicon class of the forms of `be`. -/
def beClass : String := "be"

/-- The copula of a clause: the head itself if it is a form of `be`, as in `the decision is
that we go`, or otherwise the head's dependent with the relation `cop`, as in `the decision
was hard`. -/
def copulaOf (lexicon : Lexicon) (rows : List Row) (clause : Row) : Option Row :=
  if clause.isVerb && rowInClass lexicon beClass clause then some clause
  else (children rows clause.word).find? (·.relation == .cop)

/-- The verb of a clause that says little, with its kind: the head if it is a verb in the
class `light`, or otherwise the copula of the clause. -/
def weakVerb (lexicon : Lexicon) (rows : List Row) (clause : Row) : Option (Row × String) :=
  if clause.isVerb && rowInClass lexicon lightClass clause then some (clause, "light verb")
  else (copulaOf lexicon rows clause).map (·, "copula")

/--
Hits for hidden actions: a clause whose subject is a noun in the class `nominal` and whose
verb is in the class `light` or is a copula, as in `an investigation of the fire took
place`. The action is in the noun, and the verb says little.

The hit spans from the subject's noun phrase to the verb or copula. A paragraph without an
annotation has no hits.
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

/-- Name of the lexicon class of verbs for what only a person does, such as `argue` and
`believe`. -/
def animateClass : String := "animate"

/-- Chain kinds whose referent is not an actor: a thing, an abstract thing and a place. -/
def inanimateKinds : List Read.ChainKind := [.object, .abstract, .place]

/--
Hits for inanimate actors, in a reader's view: an active clause whose verb is in the class
`animate` and whose actor belongs to a chain of the kind `object`, `abstract` or `place`, as
in `the method assumes that the list is complete`. The reader says what the chain is about
by giving its kind.

The actor is the subject of the clause. A clause without a subject of its own can share one,
and the actor of a relative clause is the noun the clause modifies (`actorOf`). The subject
of a passive clause does not perform the action, so a passive clause is not a hit.

The hit spans from the actor to the verb. A paragraph without an annotation has no hits,
and neither does a view without a reading.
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

/-- Minimum number of words before the subject of a sentence for the subject to count as
late. -/
def lateSubjectLimit : Nat := 12

/--
Hits for late subjects: a sentence in which at least 12 words come before the subject of its
root. The subject starts at the first word of its subtree. Words are counted as in the word
count of a text, so punctuation marks do not count.

The hit is the subject's noun phrase. A sentence whose root has no subject is not a hit,
and a paragraph without an annotation has no hits.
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

/-- Minimum length in words of a sentence with stacked asides. -/
def stackedAsidesLimit : Nat := 35

/--
Hits for stacked asides: a sentence of at least 35 words with both a parenthetical and a
relative clause. A parenthetical is a word with the relation `parataxis` or `appos`, or a
subtype of either. A relative clause is a word with the relation `acl:relcl`.

The hit is the sentence. A paragraph without an annotation has no hits.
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

/-- Minimum number of consecutive nouns that make a noun stack. -/
def nounStackLimit : Nat := 3

/--
Hits for noun stacks: three or more consecutive nouns in one sentence, as in `the employee
compensation level evaluation`. A noun is a word tagged `NOUN`.

A noun whose form or lemma has the register `technical` is a declared term: it belongs to no
stack and breaks a run of nouns. The hit spans the nouns. A paragraph without an annotation
has no hits.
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

/-- Name of the lexicon class of nouns that make a label for a problem, such as `paradox` and
`trap`. -/
def problemNounClass : String := "problem-noun"

/-- Relations by which a dependent of a noun says what a label is about: an adjective, part
of a compound, or a nominal modifier. -/
def labelRelations : List Relation := [.amod, .compound, .nmod]

/-- The labels in a paragraph with the rows `rows`: every noun in the class `problem-noun`
with a dependent that says what the label is about, as in `the complexity trap`. Each label
comes with its head, the span of its noun phrase, and its name: the lemmas of the phrase
without determiners, so that `the complexity trap` and `these complexity traps` are the same
label. A head whose form or lemma has the register `technical` is a declared term, not a
label. -/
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

/-- Reason for the hit on a label. -/
def labelReason (name : String) : String := s!"the label \"{name}\""

/-- Reason for the hit on a recurring label, in the view of a reader who finds no unit that
defines it. -/
def undefinedLabelReason (name : String) : String :=
  s!"the label \"{name}\" recurs, and no unit defines it"

/--
Hits for coined labels: a noun phrase headed by a noun in the class `problem-noun` that is
not a declared term, with a word that says what the label is about, as in `the complexity
trap` and `the paradox of choice`. A noun of the class on its own is not a label: the rule
targets names that the text coins.

In a reader's view, the hit becomes a ban with a reason of its own if the label recurs and
no unit defines it: the label occurs at least twice in the annotated paragraphs, and no unit
of the reading with the force `define` or `stipulate` contains the head of any occurrence.

The hit is the noun phrase. A paragraph without an annotation has no hits.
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

/-- Whether the form is a dash: one or more of the characters `-`, `–` and `—`, and nothing
else. -/
def isDash (form : String) : Bool :=
  !form.isEmpty && form.toList.all fun char => char == '-' || char == '–' || char == '—'

/--
Hits for dramatic dashes and colons: a dash or colon between a complete clause and a clause
with its own subject, as in `It was clear — the plan had failed.`

A clause is before the mark if both its head and the head's own subject are before the mark
in the sentence, and after the mark likewise. The mark is a hit if its head in the tree
heads a clause on one side and the sentence has a clause on the other. So a colon before a
list is not a hit, and neither is the dash in `pages 3 – 5`.

The hit is the mark. A hit on a colon has the severity `warn`. A paragraph without an
annotation has no hits.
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

/-- The first word in the subtree of a word that is not a punctuation mark. -/
private def firstWordBelow (rows : List Row) (row : Row) : Option Row :=
  (subtree rows row.word).find? (·.upos != .punct)

/--
The parts of an `it`-cleft at a predicate: the word `it`, the copula and the clause, as in
`it is the plan that failed`.

The predicate has a copula, a dependent `it`, and, after the predicate, a dependent clause
that starts with `that`. With `it` as an expletive (`expl`), any such clause counts, as in
`it is clear that the plan failed`. With `it` as a subject (`nsubj`), the clause must be a
relative clause (`acl:relcl` or `advcl:relcl`): in `it is so simple that we can go`, `it`
names a thing.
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
Hits for clefts used for emphasis.

One kind is the `it`-cleft (`itCleft`), whose hit spans from `it` to `that`. The other is a
clause starting with `what` as the subject of a copula, as in `what we need is a plan`: the
subject is a clause (`csubj`) or has a relative clause. Its hit spans the subject and the
copula. A paragraph without an annotation has no hits.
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

/-- Relations of the dependents that extend a relative clause beyond its subject and verb: an
object, a complement, an oblique, an adverbial or a clause. -/
def extensionRelations : List Relation :=
  [.obj, .iobj, .ccomp, .xcomp, .obl, .advcl, .advmod, .nmod, .csubj, .dep]

/--
Hits for bare relative clauses: a restrictive relative clause whose verb has nothing beyond
its subject and the gap, as in `code that people write` and `papers people cite`. The clause
starts a description without giving it.

The head of the clause is a verb with the relation `acl:relcl`, and no dependent of the verb
has a relation in `extensionRelations`. A relative pronoun at the start of the clause does
not count, because it is the gap. A clause after a comma or an opening bracket is not
restrictive. The clause of an `it`-cleft is not a hit, and neither is any clause in a
sentence whose root has an expletive, such as `there are things we know`.

The hit is the clause. A paragraph without an annotation has no hits.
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

/-- Maximum number of words in a short claim. -/
def shortClaimLimit : Nat := 6

/--
Hits for short claims: a sentence of at most 6 words that ends in an end mark and contains a
word of the class `significance`, as in `This is crucial.`

In a reader's view, such a sentence without a word of the class is also a hit if it has an
abstract subject, as in `Trust is fragile.`: the subject of the sentence's root belongs to a
chain of the kind `abstract`.

The hit is the sentence. A paragraph without an annotation has no hits, so the sentences
are always those of an annotation.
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

/-- Relations of a modifier before a noun: an adjective, or part of a compound. -/
def modifierRelations : List Relation := [.amod, .compound]

/--
Hits for pairs of classes, refined by the syntax layer: a word of the first class of a pair
inside a modifier of a noun of its second class, as in `a crucial and lasting moment`.

In a paragraph without an annotation, the hits are the word-level ones (`adjacent`): a word
of the first class directly before a word of the second. In a paragraph with an annotation,
the tree decides: a word of the second class is a hit if it has an `amod` or `compound`
dependent whose subtree contains a word of the first class. The hit spans from that word to
the noun. If the word of the first class is directly before the noun, the hit is the same as
the word-level hit.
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
Hits for vague attributions: words that attribute a claim to no source a reader can name, in
a sentence without a citation.

One kind is a phrase of the class `weasel`, such as `experts say`. The other is an agentless
passive clause whose verb is in the class `attribution`, such as `is seen as`; its hit spans
the passive auxiliaries and the verb. A passive that shares a word with a phrase of the
first kind yields no second hit. A citation in the sentence counts as an attribution, so such
a sentence has no hits. A paragraph without an annotation has no hits.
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
