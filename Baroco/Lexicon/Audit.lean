import Baroco.Lexicon.Lex
import Baroco.Source.Block
import Baroco.Syntax.Row

/-!
# The audit of the words of a document

A rule cannot flag a word that nobody classified. The audit lists the words
of a document that need a decision. It has three lists.

The first list has the words that are not in the list of common words, have
no register in the lexicon and are in no class of the lexicon. The owner or a
reader gives such a word a register: `technical`, `proper`, `rare` or `plain`.

A word is compared by the key of its form. These need no decision:

* a word with a digit, and a word of one character: they are no words of the
  vocabulary;
* the second word of a token, such as `n't`: it is a part of a contraction;
* a compound with hyphens, if each of its parts needs no decision.

With no syntax annotation, the audit reads forms. The list of common words
has the forms of each word. In a paragraph with a syntax annotation in force,
the audit also reads the lemma of a word: a decision about the lemma is a
decision about each of its forms, and a word with no decision is in the list
under its lemma.

The two other lists need the annotation, because they ask for the part of
speech of a word:

* the verbs with no decision on the class `animate`, which holds the verbs
  that only a person does;
* the nouns that look like nominalisations, with no decision on the class
  `nominal`, which holds the nouns that name an action.

A word has such a decision if its form or its lemma has an entry in the
lexicon: it is a member of a class, or it has a register. A member of the
class is a decision for the class, and each other entry is a decision against
it. The list of common words is no decision here: a common verb can be a verb
that only a person does.
-/

namespace Baroco

open Baroco.Source

/-- A word of a document that needs a decision. -/
structure Undecided where
  /-- The key of the word: of its lemma in a paragraph with a syntax annotation, and of its
  form in each other paragraph. -/
  word : String
  /-- The number of places of the word in the document. -/
  count : Nat
  /-- The paragraph of the first place. -/
  para : ParaId
  /-- The span of the first place: one word. -/
  span : Span
  deriving DecidableEq, Repr

/-- The lists of an audit, each in the order of the first places of its words. -/
structure Audit where
  /-- The words that are not in the list of common words, have no register and are in no
  class. -/
  words : List Undecided := []
  /-- The verbs with no decision on the class `animate`. -/
  verbs : List Undecided := []
  /-- The nouns that look like nominalisations, with no decision on the class `nominal`. -/
  nouns : List Undecided := []
  deriving DecidableEq, Repr

/-- Is the key `key` a word of the vocabulary: two characters or more, with a letter and
with no digit? -/
private def isVocabulary (key : String) : Bool :=
  let chars := key.toList
  chars.length ≥ 2 && chars.any isWordChar && !chars.any Char.isDigit

/-- Has the key `key` an entry in the lexicon: is it a member of a class as a form, or has it
a register? -/
private def hasEntry (lexicon : Lexicon) (key : String) : Bool :=
  (lexicon.register.lookup key).isSome ||
  lexicon.classes.any fun (_, members) => members.contains (.form key)

/-- Did somebody classify the word with the key `key`? The word is common, or it has an
entry in the lexicon. A compound with hyphens is also classified if each of its parts is. -/
private def isDecided (isCommon : String → Bool) (lexicon : Lexicon) (key : String) : Bool :=
  let known (part : String) : Bool := isCommon part || hasEntry lexicon part
  known key ||
    (key.toList.contains '-' && (splitAt '-' key.toList).all fun part => known (String.ofList part))

/-- The key of the lemma of a row, if it is a word of the vocabulary. A reader can leave a
lemma out with `_`. -/
private def lemmaKey (row : Syntax.Row) : Option String :=
  let key := formKey row.lemma
  if isVocabulary key then some key else none

/-- Has the word of a row a decision on a class? The key `key` of its form or its lemma has
an entry in the lexicon, or its lemma with its part of speech is a member of a class. -/
private def isClassified (lexicon : Lexicon) (key : String) (row : Syntax.Row) : Bool :=
  let lemma := formKey row.lemma
  hasEntry lexicon key || hasEntry lexicon lemma ||
  lexicon.classes.any fun (_, members) => members.contains (.tagged lemma row.upos.name)

/-- The endings of a noun that looks like a nominalisation. -/
def nominalEndings : List String :=
  ["tion", "sion", "ment", "ance", "ence", "ancy", "ency", "ity", "ure", "al", "ing", "sis", "age"]

/-- The smallest number of characters before the ending of a noun that looks like a
nominalisation. So `thing`, `page` and `city` do not look like one. -/
def nominalStem : Nat := 3

/-- Does the key look like a nominalisation: has it one of the endings `nominalEndings`
after `nominalStem` characters or more? A final `s` is not read, so a plural form looks like
its singular. -/
def looksNominal (key : String) : Bool :=
  let ends (chars : List Char) : Bool := nominalEndings.any fun ending =>
    chars.length ≥ ending.length + nominalStem &&
      chars.drop (chars.length - ending.length) == ending.toList
  let chars := key.toList
  ends chars || (chars.getLast? == some 's' && ends chars.dropLast)

/-- The keys of the words of a block that the audit reads, each with the number of the word.
The second word of a token is a part of a contraction, so the audit does not read it. -/
private def auditedKeys (block : Block) : List (Nat × String) :=
  let words := block.words
  (words.zip (none :: words.map fun word => some word.token)).filterMap fun (word, before) =>
    let key := word.key
    if before != some word.token && isVocabulary key then some (word.index, key) else none

/-- The words of a list with one more place: the word with the key `key` at the word `index`
of the paragraph `para`. A word that is in the list has one more place. -/
private def note (found : List Undecided) (para : ParaId) (index : Nat) (key : String) :
    List Undecided :=
  if found.any (·.word == key) then
    found.map fun word => if word.word == key then { word with count := word.count + 1 } else word
  else found ++ [{ word := key, count := 1, para, span := ⟨index, index + 1⟩ }]

/--
The words of some blocks that need a decision, in the order of their first
places. `rowsOf` gives the rows of the syntax annotation in force for a
paragraph, if the paragraph has one: the row with the number of a word is the
row of this word.

`needed` says whether a word needs a decision. It gets the key of the form of
the word, the row of the word if its paragraph has rows, and the key under
which the word is in the list: the key of its lemma, or of its form if it has
no lemma.
-/
private def collect (blocks : List Block) (rowsOf : ParaId → Option (List Syntax.Row))
    (needed : String → Option Syntax.Row → String → Bool) : List Undecided :=
  blocks.foldl (init := []) fun found block =>
    let rows := rowsOf block.id
    (auditedKeys block).foldl (init := found) fun found (index, key) =>
      let row := rows.bind (·[index]?)
      let entry := (row.bind lemmaKey).getD key
      if needed key row entry then note found block.id index entry else found

/-- The blocks that have rows: only a word of such a block can be in a list that needs the
part of speech of the word. -/
private def withRows (blocks : List Block) (rowsOf : ParaId → Option (List Syntax.Row)) :
    List Block :=
  blocks.filter fun block => (rowsOf block.id).isSome

/-- The verbs of some blocks with no decision on the class `animate`: each word with the part
of speech `VERB` in a paragraph with rows whose form and lemma have no entry in the
lexicon. -/
def undecidedVerbs (lexicon : Lexicon) (blocks : List Block)
    (rowsOf : ParaId → Option (List Syntax.Row)) : List Undecided :=
  collect (withRows blocks rowsOf) rowsOf fun key row _ =>
    row.any fun found => found.upos == .verb && !isClassified lexicon key found

/-- The nouns of some blocks that look like nominalisations, with no decision on the class
`nominal`: each word with the part of speech `NOUN` in a paragraph with rows that looks like
a nominalisation, and whose form and lemma have no entry in the lexicon. -/
def undecidedNouns (lexicon : Lexicon) (blocks : List Block)
    (rowsOf : ParaId → Option (List Syntax.Row)) : List Undecided :=
  collect (withRows blocks rowsOf) rowsOf fun key row entry =>
    row.any fun found =>
      found.upos == .noun && looksNominal entry && !isClassified lexicon key found

/--
The audit of some blocks. `isCommon` says whether a key is in the list of
common words. `rowsOf` gives the rows of the syntax annotation in force for a
paragraph, if the paragraph has one.
-/
def audit (isCommon : String → Bool) (lexicon : Lexicon) (blocks : List Block)
    (rowsOf : ParaId → Option (List Syntax.Row)) : Audit :=
  { words := collect blocks rowsOf fun key row _ =>
      !isDecided isCommon lexicon key && !(row.bind lemmaKey).any (isDecided isCommon lexicon)
    verbs := undecidedVerbs lexicon blocks rowsOf
    nouns := undecidedNouns lexicon blocks rowsOf }

end Baroco
