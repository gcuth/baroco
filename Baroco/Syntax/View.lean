import Baroco.Source.Block
import Baroco.Syntax.Row

/-!
# Annotation queries

Rules do not read an annotation row by row. They ask for the dependents of a
word, the words below a word, the clause heads, the subject of a clause, the
words of a noun phrase, or whether a clause is passive. This module answers
these questions.

The typed rows of a paragraph form a list in word order: the row of word `n`
is item `n`. Annotation validation (`Baroco/Syntax/Wf.lean`) produces rows in
this form. The head of a row is the number of a word in the same sentence, and
the root of a sentence has no head.

Every recursive function here is total: it recurses on fuel that is at least
the number of rows, so the kernel can evaluate it.
-/

namespace Baroco.Syntax

open Baroco.Source

/-- The row of word number `word`. -/
def rowAt (rows : List Row) (word : Nat) : Option Row := rows[word]?

/-- The row of the head of a row. The root of a sentence has none. -/
def headOf (rows : List Row) (row : Row) : Option Row := row.head.bind (rowAt rows)

/-- The dependents of word number `word`, in word order. -/
def children (rows : List Row) (word : Nat) : List Row := rows.filter (·.head == some word)

/-- Whether word `above` lies on the path from word `word` to the root of its sentence. A
word is not below itself. -/
def isBelow (rows : List Row) (above word : Nat) : Bool := go rows.length word
where
  /-- The same test, taking at most `fuel` steps towards the root. -/
  go : Nat → Nat → Bool
    | 0, _ => false
    | fuel + 1, current =>
      match (rowAt rows current).bind (·.head) with
      | some head => head == above || go fuel head
      | none => false

/-- The subtree of word number `word`: its row and the rows of all words below it, in word
order. The forms of these rows are the yield of the word. -/
def subtree (rows : List Row) (word : Nat) : List Row :=
  rows.filter fun row => row.word == word || isBelow rows word row.word

/-- The span from the first to the last of some rows of one paragraph. If the words of the
rows are not contiguous, the span also covers the words between them. -/
def spanOf (rows : List Row) : Option Span :=
  match rows.map (·.word) with
  | [] => none
  | first :: rest => some ⟨rest.foldl min first, rest.foldl max first + 1⟩

/-- The span of every sentence of a paragraph, in order, built from the rows that share a
sentence number. -/
def sentenceSpans (rows : List Row) : List Span :=
  ((rows.map (·.sentence)).eraseDups).filterMap fun sentence =>
    spanOf (rows.filter (·.sentence == sentence))

/-- The rows of each sentence of a paragraph, in order. -/
def sentenceRows (rows : List Row) : List (List Row) :=
  ((rows.map (·.sentence)).eraseDups).map fun sentence => rows.filter (·.sentence == sentence)

/-- Whether the word is a finite verb, that is, has the feature `VerbForm=Fin`. -/
def Row.isFinite (row : Row) : Bool := row.features.get "VerbForm" == some "Fin"

/-! ## Clauses -/

/-- Whether the word is a verb, that is, has the tag `VERB` or `AUX`. -/
def Row.isVerb (row : Row) : Bool := row.upos == .verb || row.upos == .aux

/-- Whether the word is a predicate: a verb, or a word with a copula. -/
def isPredicate (rows : List Row) (row : Row) : Bool :=
  row.isVerb || (children rows row.word).any (·.relation == .cop)

/-- The relations that make a predicate the head of a clause, whatever its own head is.
Their subtypes do the same. -/
def clausalRelations : List Relation := [.ccomp, .xcomp, .advcl, .acl, .csubj, .parataxis]

/--
Whether the word is the head of a clause.

A clause head is a predicate (a verb, or a word with a copula) that is the root
of its sentence, has one of the relations `ccomp`, `xcomp`, `advcl`, `acl`,
`csubj` and `parataxis`, or is a conjunct of a clause head. So a conjunct of a
noun is not a clause head, and neither is an adjective complement without a
copula.
-/
def isClauseHead (rows : List Row) (row : Row) : Bool := go rows.length row
where
  /-- The same test, following a chain of at most `fuel` conjuncts. -/
  go : Nat → Row → Bool
    | 0, _ => false
    | fuel + 1, current =>
      isPredicate rows current &&
      (current.head.isNone || clausalRelations.contains current.relation.base ||
       (current.relation == .conj && (headOf rows current).any (go fuel)))

/-- The clause heads of a paragraph, in word order. -/
def clauseHeads (rows : List Row) : List Row := rows.filter (isClauseHead rows)

/-- The subject of a clause among the dependents of its head: a word with the relation
`nsubj` or `csubj`, or a subtype of these. A subject of an outer clause (`nsubj:outer`,
`csubj:outer`) is taken only when there is no other subject. -/
def ownSubject (rows : List Row) (clause : Row) : Option Row :=
  let subjects := (children rows clause.word).filter fun row =>
    row.relation.base == .nsubj || row.relation.base == .csubj
  (subjects.find? fun row => row.relation != .nsubjOuter && row.relation != .csubjOuter) <|>
    subjects.head?

/--
The subject of a clause, which can belong to another clause.

A clause without a subject among its dependents can share one. A conjunct
takes the subject of the clause before it. An open complement (`xcomp`) takes
the object of the clause that governs it, or the subject of that clause if it
has no object. Any other clause without a subject among its dependents has
none.
-/
def subjectOf (rows : List Row) (clause : Row) : Option Row := go rows.length clause
where
  /-- The same search, taking at most `fuel` steps to other clauses. -/
  go : Nat → Row → Option Row
    | 0, _ => none
    | fuel + 1, current =>
      match ownSubject rows current, headOf rows current with
      | some subject, _ => some subject
      | none, none => none
      | none, some governor =>
        if current.relation == .conj then go fuel governor
        else if current.relation == .xcomp then
          ((children rows governor.word).find? fun row =>
            row.relation == .obj || row.relation == .iobj) <|> go fuel governor
        else none

/-- Whether the clause is passive, that is, its head has a dependent with the relation
`nsubj:pass`, `csubj:pass` or `aux:pass`. -/
def isPassive (rows : List Row) (clause : Row) : Bool :=
  (children rows clause.word).any fun row =>
    row.relation == .nsubjPass || row.relation == .csubjPass || row.relation == .auxPass

/-- The agent of a passive clause: the dependent of its head with the relation
`obl:agent`. -/
def agentOf (rows : List Row) (clause : Row) : Option Row :=
  (children rows clause.word).find? (·.relation == .oblAgent)

/-- Whether the clause is in the present tense, that is, its head, or a copula or auxiliary
of its head, has the feature `Tense=Pres`. -/
def isPresent (rows : List Row) (clause : Row) : Bool :=
  let isTensed (row : Row) : Bool := row.features.get "Tense" == some "Pres"
  isTensed clause || (children rows clause.word).any fun row =>
    (row.relation.base == .cop || row.relation.base == .aux) && isTensed row

/-- Whether the word is a bare plural: a common noun with the feature `Number=Plur` and no
determiner, numeral or possessor among its dependents. An adjective does not make a plural
less bare. -/
def isBarePlural (rows : List Row) (row : Row) : Bool :=
  row.upos == .noun && row.features.get "Number" == some "Plur" &&
  !(children rows row.word).any fun child =>
    child.relation.base == .det || child.relation.base == .nummod || child.relation == .nmodPoss

/-- The bare plural subjects of the present-tense clauses of a paragraph, in word order:
`dogs` in `dogs bark`. Such a subject leaves open how many things of its kind the clause is
about. -/
def barePluralSubjects (rows : List Row) : List Row :=
  rows.filter fun row =>
    row.relation.base == .nsubj && isBarePlural rows row &&
    (headOf rows row).any (isPresent rows)

/-- The comparatives of a paragraph, in word order: every word with the feature
`Degree=Cmp`, such as `larger` and `more`. -/
def comparatives (rows : List Row) : List Row :=
  rows.filter fun row => row.features.get "Degree" == some "Cmp"

/-- The singular noun phrases with the determiner `the` in a paragraph, in the order of their
nouns: every common noun that is not plural and has an earlier dependent with the relation
`det` and the lemma `the`. Each phrase is returned as its determiner and its noun. -/
def definites (rows : List Row) : List (Row × Row) :=
  rows.filterMap fun noun =>
    if noun.upos == .noun && noun.features.get "Number" != some "Plur" then
      ((children rows noun.word).find? fun child =>
        child.relation.base == .det && child.word < noun.word &&
          formKey child.lemma == "the").map (·, noun)
    else none

/-! ## Noun phrases -/

/-- Whether the word is a nominal: a noun, a proper noun or a pronoun. -/
def Row.isNominal (row : Row) : Bool :=
  row.upos == .noun || row.upos == .propn || row.upos == .pron

/-- The relations that put a dependent of a noun inside its noun phrase: determiner,
adjective, numeral, classifier, part of a compound or a name, and nominal modifier. Their
subtypes, such as `nmod:poss`, count too. -/
def phraseRelations : List Relation := [.det, .amod, .nummod, .clf, .compound, .flat, .nmod]

/--
The rows of the noun phrase headed by `head`, in word order: the head, and the
subtree of every dependent whose relation is in `phraseRelations`.

Clauses on the noun, conjuncts, appositions, the case marker of the noun and
punctuation fall outside the phrase. The case marker of a nominal modifier
falls inside: the phrase of `cause` in `the cause of the event` is all five
words.
-/
def nounPhrase (rows : List Row) (head : Row) : List Row :=
  let inside := (children rows head.word).filter fun row =>
    phraseRelations.contains row.relation.base
  rows.filter fun row =>
    row.word == head.word ||
    inside.any fun dependent => dependent.word == row.word || isBelow rows dependent.word row.word

end Baroco.Syntax
