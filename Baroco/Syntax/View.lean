import Baroco.Source.Block
import Baroco.Syntax.Row

/-!
# Views of a syntax annotation

A rule does not read the rows of an annotation one by one. It asks for the
dependents of a word, for the words below a word, for the heads of the
clauses, for the subject of a clause, for the words of a noun phrase, or if a
clause is passive. The functions of this module answer these questions.

The typed rows of a paragraph are a list in the order of the words: the row
of the word with the number `n` is the item `n`. The validation of an
annotation gives rows of this form (`Baroco/Syntax/Wf.lean`). The head of a
row is the number of a word of the same sentence, and the root of a sentence
has no head.

Each function is total and recursive on a number that is not smaller than
the length of the rows, so the kernel evaluates it.
-/

namespace Baroco.Syntax

open Baroco.Source

/-- The row of the word with the number `word`. -/
def rowAt (rows : List Row) (word : Nat) : Option Row := rows[word]?

/-- The row of the head of a row. The root of a sentence has none. -/
def headOf (rows : List Row) (row : Row) : Option Row := row.head.bind (rowAt rows)

/-- The dependents of the word with the number `word`, in the order of the words. -/
def children (rows : List Row) (word : Nat) : List Row := rows.filter (·.head == some word)

/-- Is the word `above` on the way from the word `word` to the root of its sentence? A word
is not below itself. -/
def isBelow (rows : List Row) (above word : Nat) : Bool := go rows.length word
where
  /-- The same question, with at most `fuel` steps to the root. -/
  go : Nat → Nat → Bool
    | 0, _ => false
    | fuel + 1, current =>
      match (rowAt rows current).bind (·.head) with
      | some head => head == above || go fuel head
      | none => false

/-- The subtree of the word with the number `word`: its row and the row of each word below
it, in the order of the words. The forms of these rows are the yield of the word. -/
def subtree (rows : List Row) (word : Nat) : List Row :=
  rows.filter fun row => row.word == word || isBelow rows word row.word

/-- The span from the first to the last of some rows of one paragraph. If the words of the
rows are not next to each other, the span has the words between them too. -/
def spanOf (rows : List Row) : Option Span :=
  match rows.map (·.word) with
  | [] => none
  | first :: rest => some ⟨rest.foldl min first, rest.foldl max first + 1⟩

/-- The words of each sentence of a paragraph, in order: the spans of the rows with one
sentence number. -/
def sentenceSpans (rows : List Row) : List Span :=
  ((rows.map (·.sentence)).eraseDups).filterMap fun sentence =>
    spanOf (rows.filter (·.sentence == sentence))

/-- The rows of each sentence of a paragraph, in order. -/
def sentenceRows (rows : List Row) : List (List Row) :=
  ((rows.map (·.sentence)).eraseDups).map fun sentence => rows.filter (·.sentence == sentence)

/-- Is the word a finite verb: has it the feature `VerbForm=Fin`? -/
def Row.isFinite (row : Row) : Bool := row.features.get "VerbForm" == some "Fin"

/-! ## Clauses -/

/-- Is the word a verb: has it the tag `VERB` or `AUX`? -/
def Row.isVerb (row : Row) : Bool := row.upos == .verb || row.upos == .aux

/-- Is the word a predicate: a verb, or a word with a copula? -/
def isPredicate (rows : List Row) (row : Row) : Bool :=
  row.isVerb || (children rows row.word).any (·.relation == .cop)

/-- The relations that make a predicate the head of a clause, whatever its head is. A
subtype of one of them does the same. -/
def clausalRelations : List Relation := [.ccomp, .xcomp, .advcl, .acl, .csubj, .parataxis]

/--
Is the word the head of a clause?

The head of a clause is a predicate: a verb, or a word with a copula. It is
the root of its sentence, or it has one of the relations `ccomp`, `xcomp`,
`advcl`, `acl`, `csubj` and `parataxis`, or it is a conjunct of the head of a
clause. So a conjunct of a noun is no head of a clause, and a complement that
is an adjective with no copula is none.
-/
def isClauseHead (rows : List Row) (row : Row) : Bool := go rows.length row
where
  /-- The same question, with at most `fuel` conjuncts in a row. -/
  go : Nat → Row → Bool
    | 0, _ => false
    | fuel + 1, current =>
      isPredicate rows current &&
      (current.head.isNone || clausalRelations.contains current.relation.base ||
       (current.relation == .conj && (headOf rows current).any (go fuel)))

/-- The heads of the clauses of a paragraph, in the order of the words. -/
def clauseHeads (rows : List Row) : List Row := rows.filter (isClauseHead rows)

/-- The subject of a clause among the dependents of its head: a word with the relation
`nsubj` or `csubj`, or with a subtype of these. A subject of an outer clause (`nsubj:outer`,
`csubj:outer`) comes after each other subject. -/
def ownSubject (rows : List Row) (clause : Row) : Option Row :=
  let subjects := (children rows clause.word).filter fun row =>
    row.relation.base == .nsubj || row.relation.base == .csubj
  (subjects.find? fun row => row.relation != .nsubjOuter && row.relation != .csubjOuter) <|>
    subjects.head?

/--
The subject of a clause, which can be the subject of another clause.

A clause with no subject among its dependents can share one. A conjunct has
the subject of the clause before it. An open complement (`xcomp`) has the
object of the clause that governs it, or the subject of that clause if it has
no object. Each other clause with no subject among its dependents has none.
-/
def subjectOf (rows : List Row) (clause : Row) : Option Row := go rows.length clause
where
  /-- The same question, with at most `fuel` steps to other clauses. -/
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

/-- Is the clause passive: has its head a dependent with the relation `nsubj:pass`,
`csubj:pass` or `aux:pass`? -/
def isPassive (rows : List Row) (clause : Row) : Bool :=
  (children rows clause.word).any fun row =>
    row.relation == .nsubjPass || row.relation == .csubjPass || row.relation == .auxPass

/-- The agent of a passive clause: the dependent of its head with the relation
`obl:agent`. -/
def agentOf (rows : List Row) (clause : Row) : Option Row :=
  (children rows clause.word).find? (·.relation == .oblAgent)

/-- Is the clause in the present tense: has its head, or a copula or an auxiliary of its
head, the feature `Tense=Pres`? -/
def isPresent (rows : List Row) (clause : Row) : Bool :=
  let isTensed (row : Row) : Bool := row.features.get "Tense" == some "Pres"
  isTensed clause || (children rows clause.word).any fun row =>
    (row.relation.base == .cop || row.relation.base == .aux) && isTensed row

/-- Is the word a bare plural: a common noun with the feature `Number=Plur`, and with no
determiner, no numeral and no possessor among its dependents? An adjective does not make a
plural less bare. -/
def isBarePlural (rows : List Row) (row : Row) : Bool :=
  row.upos == .noun && row.features.get "Number" == some "Plur" &&
  !(children rows row.word).any fun child =>
    child.relation.base == .det || child.relation.base == .nummod || child.relation == .nmodPoss

/-- The bare plural subjects of the present-tense clauses of a paragraph, in the order of
the words: `dogs` in `dogs bark`. Such a subject does not say how many things of its kind
the clause is about. -/
def barePluralSubjects (rows : List Row) : List Row :=
  rows.filter fun row =>
    row.relation.base == .nsubj && isBarePlural rows row &&
    (headOf rows row).any (isPresent rows)

/-- The comparatives of a paragraph, in the order of the words: each word with the feature
`Degree=Cmp`, such as `larger` and `more`. -/
def comparatives (rows : List Row) : List Row :=
  rows.filter fun row => row.features.get "Degree" == some "Cmp"

/-- The singular noun phrases with the determiner `the` of a paragraph, in the order of
their nouns: each common noun that is not plural, with a dependent before it that has the
relation `det` and the lemma `the`. Each phrase is its determiner and its noun. -/
def definites (rows : List Row) : List (Row × Row) :=
  rows.filterMap fun noun =>
    if noun.upos == .noun && noun.features.get "Number" != some "Plur" then
      ((children rows noun.word).find? fun child =>
        child.relation.base == .det && child.word < noun.word &&
          formKey child.lemma == "the").map (·, noun)
    else none

/-! ## Noun phrases -/

/-- Is the word a nominal: a noun, a proper noun or a pronoun? -/
def Row.isNominal (row : Row) : Bool :=
  row.upos == .noun || row.upos == .propn || row.upos == .pron

/-- The relations of the dependents of a noun that are in its noun phrase: a determiner, an
adjective, a numeral, a classifier, a part of a compound or of a name, and a nominal
modifier. A subtype of one of them, such as `nmod:poss`, is in the phrase too. -/
def phraseRelations : List Relation := [.det, .amod, .nummod, .clf, .compound, .flat, .nmod]

/--
The rows of the noun phrase with the head `head`, in the order of the words:
the head, and the subtree of each of its dependents with one of the relations
`phraseRelations`.

A clause on the noun, a conjunct, an apposition, the case marker of the noun
and a punctuation mark are outside the phrase. The case marker of a nominal
modifier is inside: the phrase of `cause` in `the cause of the event` is the
four words.
-/
def nounPhrase (rows : List Row) (head : Row) : List Row :=
  let inside := (children rows head.word).filter fun row =>
    phraseRelations.contains row.relation.base
  rows.filter fun row =>
    row.word == head.word ||
    inside.any fun dependent => dependent.word == row.word || isBelow rows dependent.word row.word

end Baroco.Syntax
