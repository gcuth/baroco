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

/-- Does the key of the form end in `ly`, after one character or more? -/
private def endsInLy (form : String) : Bool :=
  match (formKey form).toList.reverse with
  | 'y' :: 'l' :: _ :: _ => true
  | _ => false

/-- The hits of the adverb load: each word with the part of speech `ADV` whose form ends in
`-ly`, if the form is not in the class `plain-ly`. A paragraph with no annotation gives no
hit. -/
def adverbLoad (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    match para.parse with
    | none => []
    | some parse =>
      parse.rows.filterMap fun row =>
        if row.upos == .adv && endsInLy row.form && !doc.lexicon.has plainLyClass row.form then
          some { para := para.block.id, span := ⟨row.word, row.word + 1⟩
                 why := "an adverb in -ly" }
        else none

end Baroco.Style
