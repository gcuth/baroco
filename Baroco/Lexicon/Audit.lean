import Baroco.Lexicon.Lex
import Baroco.Source.Block
import Baroco.Syntax.Row

/-!
# Vocabulary audit

A rule cannot flag a word that nobody has classified. The audit lists the
words of a document that need a decision, in three lists.

The first list holds words that are not in the list of common words, have no
register in the lexicon and belong to no lexicon class. The owner or a reader
gives each such word a register: `technical`, `proper`, `rare` or `plain`.

Words are compared by the key of their form. These need no decision:

* a word with a digit, or a word of one character: neither is vocabulary;
* the second word of a token, such as `n't`, which is part of a contraction;
* a hyphenated compound whose parts all need no decision.

Without a syntax annotation, the audit reads forms, and the list of common
words contains every form of each word. In a paragraph with a syntax
annotation in force, the audit also reads each word's lemma: a decision about
the lemma covers all its forms, and an undecided word is listed under its
lemma.

The other two lists need the annotation, because they depend on a word's part
of speech:

* verbs with no decision on the class `animate`, which holds verbs that only
  a person does;
* nouns that look like nominalisations, with no decision on the class
  `nominal`, which holds nouns that name an action.

A word has such a decision if its form or lemma has a lexicon entry: it is a
member of some class, or it has a register. Membership of the class itself is
a decision for it, and every other entry is a decision against it. The list
of common words does not count here: a common verb can still be one that only
a person does.
-/

namespace Baroco

open Baroco.Source

/-- A word of a document that needs a decision. -/
structure Undecided where
  /-- Key the word is listed under: the key of its lemma in a paragraph with a syntax
  annotation, and of its form elsewhere. -/
  word : String
  /-- Number of occurrences of the word in the document. -/
  count : Nat
  /-- Paragraph of the first occurrence. -/
  para : ParaId
  /-- Span of the first occurrence: one word. -/
  span : Span
  deriving DecidableEq, Repr

/-- The three audit lists, each ordered by the first occurrence of its words. -/
structure Audit where
  /-- Words that are not in the list of common words, have no register and belong to no
  class. -/
  words : List Undecided := []
  /-- Verbs with no decision on the class `animate`. -/
  verbs : List Undecided := []
  /-- Nouns that look like nominalisations, with no decision on the class `nominal`. -/
  nouns : List Undecided := []
  deriving DecidableEq, Repr

/-- Whether `key` is vocabulary: at least two characters, with a letter and no digit. -/
private def isVocabulary (key : String) : Bool :=
  let chars := key.toList
  chars.length ≥ 2 && chars.any isWordChar && !chars.any Char.isDigit

/-- Whether `key` has a lexicon entry: it is a member of a class as a form, or it has a
register. -/
private def hasEntry (lexicon : Lexicon) (key : String) : Bool :=
  (lexicon.register.lookup key).isSome ||
  lexicon.classes.any fun (_, members) => members.contains (.form key)

/-- Whether somebody has classified the word with key `key`: it is common, or it has a
lexicon entry. A hyphenated compound also counts as classified if all its parts are. -/
private def isDecided (isCommon : String → Bool) (lexicon : Lexicon) (key : String) : Bool :=
  let known (part : String) : Bool := isCommon part || hasEntry lexicon part
  known key ||
    (key.toList.contains '-' && (splitAt '-' key.toList).all fun part => known (String.ofList part))

/-- Key of a row's lemma, if it is vocabulary. A reader can omit a lemma with `_`. -/
private def lemmaKey (row : Syntax.Row) : Option String :=
  let key := formKey row.lemma
  if isVocabulary key then some key else none

/-- Whether the word of a row has a decision on a class: the key of its form (`key`) or of its
lemma has a lexicon entry, or its lemma with its part of speech is a member of a class. -/
private def isClassified (lexicon : Lexicon) (key : String) (row : Syntax.Row) : Bool :=
  let lemma := formKey row.lemma
  hasEntry lexicon key || hasEntry lexicon lemma ||
  lexicon.classes.any fun (_, members) => members.contains (.tagged lemma row.upos.name)

/-- Endings of a noun that looks like a nominalisation. -/
def nominalEndings : List String :=
  ["tion", "sion", "ment", "ance", "ence", "ancy", "ency", "ity", "ure", "al", "ing", "sis", "age"]

/-- Minimum number of characters before the ending of a noun that looks like a
nominalisation, so that `thing`, `page` and `city` do not look like one. -/
def nominalStem : Nat := 3

/-- Whether the key looks like a nominalisation: it ends in one of `nominalEndings` after at
least `nominalStem` characters. A final `s` is ignored, so a plural looks like its singular. -/
def looksNominal (key : String) : Bool :=
  let ends (chars : List Char) : Bool := nominalEndings.any fun ending =>
    chars.length ≥ ending.length + nominalStem &&
      chars.drop (chars.length - ending.length) == ending.toList
  let chars := key.toList
  ends chars || (chars.getLast? == some 's' && ends chars.dropLast)

/-- Keys of the words of a block that the audit reads, each with its word number. The second
word of a token is part of a contraction, so the audit skips it. -/
private def auditedKeys (block : Block) : List (Nat × String) :=
  let words := block.words
  (words.zip (none :: words.map fun word => some word.token)).filterMap fun (word, before) =>
    let key := word.key
    if before != some word.token && isVocabulary key then some (word.index, key) else none

/-- Records an occurrence of the word with key `key` at word `index` of paragraph `para`. A
word already in the list has its count raised; a new word is appended. -/
private def note (found : List Undecided) (para : ParaId) (index : Nat) (key : String) :
    List Undecided :=
  if found.any (·.word == key) then
    found.map fun word => if word.word == key then { word with count := word.count + 1 } else word
  else found ++ [{ word := key, count := 1, para, span := ⟨index, index + 1⟩ }]

/--
Words of some blocks that need a decision, in order of first occurrence.
`rowsOf` returns the rows of the syntax annotation in force for a paragraph,
if there is one; row `n` belongs to word `n`.

`needed` decides whether a word needs a decision. It receives the key of the
word's form, the word's row if its paragraph has rows, and the key the word is
listed under: the key of its lemma, or of its form if it has no lemma.
-/
private def collect (blocks : List Block) (rowsOf : ParaId → Option (List Syntax.Row))
    (needed : String → Option Syntax.Row → String → Bool) : List Undecided :=
  blocks.foldl (init := []) fun found block =>
    let rows := rowsOf block.id
    (auditedKeys block).foldl (init := found) fun found (index, key) =>
      let row := rows.bind (·[index]?)
      let entry := (row.bind lemmaKey).getD key
      if needed key row entry then note found block.id index entry else found

/-- Blocks that have rows. Only words of such blocks can appear in a list that depends on
part of speech. -/
private def withRows (blocks : List Block) (rowsOf : ParaId → Option (List Syntax.Row)) :
    List Block :=
  blocks.filter fun block => (rowsOf block.id).isSome

/-- Verbs of some blocks with no decision on the class `animate`: every word tagged `VERB`, in
a paragraph with rows, whose form and lemma have no lexicon entry. -/
def undecidedVerbs (lexicon : Lexicon) (blocks : List Block)
    (rowsOf : ParaId → Option (List Syntax.Row)) : List Undecided :=
  collect (withRows blocks rowsOf) rowsOf fun key row _ =>
    row.any fun found => found.upos == .verb && !isClassified lexicon key found

/-- Nouns of some blocks that look like nominalisations and have no decision on the class
`nominal`: every word tagged `NOUN`, in a paragraph with rows, that looks like a
nominalisation and whose form and lemma have no lexicon entry. -/
def undecidedNouns (lexicon : Lexicon) (blocks : List Block)
    (rowsOf : ParaId → Option (List Syntax.Row)) : List Undecided :=
  collect (withRows blocks rowsOf) rowsOf fun key row entry =>
    row.any fun found =>
      found.upos == .noun && looksNominal entry && !isClassified lexicon key found

/--
Audits some blocks. `isCommon` says whether a key is in the list of common
words; `rowsOf` returns the rows of the syntax annotation in force for a
paragraph, if there is one.
-/
def audit (isCommon : String → Bool) (lexicon : Lexicon) (blocks : List Block)
    (rowsOf : ParaId → Option (List Syntax.Row)) : Audit :=
  { words := collect blocks rowsOf fun key row _ =>
      !isDecided isCommon lexicon key && !(row.bind lemmaKey).any (isDecided isCommon lexicon)
    verbs := undecidedVerbs lexicon blocks rowsOf
    nouns := undecidedNouns lexicon blocks rowsOf }

end Baroco
