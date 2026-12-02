import Baroco.Style.Lexical
import Baroco.Style.Pattern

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

end Baroco.Style
