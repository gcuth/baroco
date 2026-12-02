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

/-- The relative pronouns that can be the subject of a relative clause. -/
def relativePronouns : List String := ["that", "which", "who"]

/-- The word that does the action of a clause: the subject of the clause. If the clause is a
relative clause and its subject is a relative pronoun, this word is the noun that the clause
is about: in `the premise that does the work`, the premise does the work. -/
def actorOf (rows : List Row) (clause : Row) : Option Row :=
  (subjectOf rows clause).map fun subject =>
    if clause.relation == .aclRelcl && subject.upos == .pron &&
        relativePronouns.contains (formKey subject.lemma) then
      (headOf rows clause).getD subject
    else subject

/-- The syntax annotation in force for the paragraph `para`, if it has one. -/
def Doc.parseOf (doc : Doc) (para : ParaId) : Option Parse :=
  (doc.paras.find? (·.block.id == para)).bind (·.parse)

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

/-- Is the form or the lemma of the word a member of the class `name`? -/
private def inClass (lexicon : Lexicon) (name : String) (row : Row) : Bool :=
  lexicon.has name row.form || lexicon.has name row.lemma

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
        let inflated := inClass doc.lexicon "significance-verb" row ||
          object.any fun noun => (nounPhrase rows noun).any fun word =>
            inClass doc.lexicon "vague" word || inClass doc.lexicon "significance" word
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

/-- The hits of agentless passives: a passive clause whose head has no dependent with the
relation `obl:agent`. The hit is the passive auxiliaries and the verb of the clause. A
paragraph with no annotation gives no hit. -/
def agentlessPassives (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      (clauseHeads parse.rows).filterMap fun clause =>
        if isPassive parse.rows clause && (agentOf parse.rows clause).isNone then
          let auxiliaries := (children parse.rows clause.word).filter (·.relation == .auxPass)
          (spanOf (clause :: auxiliaries)).map fun span =>
            { para := para.block.id, span, why := "a passive clause with no agent" }
        else none

/-! ## An action that is the subject of a light verb or of a copula -/

/-- The name of the class of the lexicon with the nouns that name an action, such as
`investigation` and `decision`. -/
def nominalClass : String := "nominal"

/-- The name of the class of the lexicon with the verbs that say little themselves, such as
`make`, `take` and `give`. -/
def lightClass : String := "light"

/-- The name of the class of the lexicon with the forms of the verb `be`. -/
def beClass : String := "be"

/-- The verb of a clause that says little, with its kind: the head of the clause if it is a
verb of the class `light`, or a copula. The copula is the head of the clause if it is a form
of `be`, as in `the decision is that we go`, or the dependent of the head with the relation
`cop`, as in `the decision was hard`. -/
def weakVerb (lexicon : Lexicon) (rows : List Row) (clause : Row) : Option (Row × String) :=
  if clause.isVerb && inClass lexicon lightClass clause then some (clause, "light verb")
  else if clause.isVerb && inClass lexicon beClass clause then some (clause, "copula")
  else ((children rows clause.word).find? (·.relation == .cop)).map (·, "copula")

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
          if subject.upos == .noun && inClass doc.lexicon nominalClass subject then
            (weakVerb doc.lexicon rows clause).bind fun (verb, kind) =>
              (spanOf (verb :: nounPhrase rows subject)).map fun span =>
                { para := para.block.id, span
                  why := s!"the action noun \"{formKey subject.form}\" is the subject of " ++
                    s!"the {kind} \"{formKey verb.form}\"" }
          else none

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

end Baroco.Style
