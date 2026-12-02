import Baroco.Lexicon.Audit

/-!
# Tests for `Baroco.Lexicon.Audit`
-/

namespace BarocoTest.Lexicon.Audit

open Baroco
open Baroco.Source
open Baroco.Syntax

/-- The common words of the tests. -/
def common : List String :=
  ["the", "a", "of", "is", "it", "does", "do", "not", "in", "and", "we", "read", "book", "well",
   "known", "truth", "term", "here", "o'clock", "at", "caf\u00e9"]

/-- A lexicon with a register for two words, and three classes. -/
def lexicon : Lexicon :=
  { classes := [("stock", [.form "delve", .phrase ["it", "is", "worth", "noting"],
                           .tagged "leverage" "VERB"]),
                ("animate", [.form "argue"]), ("nominal", [.form "investigation"])]
    register := [("supervenience", .technical), ("rise", .plain)] }

/-- The key, the number of places, the paragraph and the first word of the first place of
each word of a list of an audit. -/
def shown (words : List Undecided) : List (String × Nat × String × Nat) :=
  words.map fun word => (word.word, word.count, word.para.toString, word.span.start)

/-- The words of a text that nobody classified, with no syntax annotation. -/
def undecided (text : String) : List (String × Nat × String × Nat) :=
  shown (audit (common.contains ·) lexicon (segment text.toList) fun _ => none).words

/-- The rows of a paragraph for the audit: for each word, its form, its lemma and its part of
speech. The audit does not read the heads and the relations. -/
def rows (words : List (String × String × Upos)) : List Row :=
  words.zipIdx.map fun ((form, lemma, upos), word) =>
    { word, sentence := 0, form, lemma, upos, features := [], head := none, relation := .dep }

/-- The audit of a text whose first paragraph has the rows `first`, and whose second
paragraph has the rows `second` if the list is not empty. -/
def audited (text : String) (first : List (String × String × Upos))
    (second : List (String × String × Upos) := []) : Audit :=
  audit (common.contains ·) lexicon (segment text.toList) fun id =>
    if id == ⟨1⟩ then some (rows first)
    else if id == ⟨2⟩ && !second.isEmpty then some (rows second)
    else none

/-! ## Words that need a decision -/

-- A word that is not common and has no register, with its first place and its count.
#guard undecided "We read the book of Kant. Kant is known." = [("kant", 2, "p01", 5)]
#guard undecided "We read Hume.\n\nHume and Kant read Hume." =
  [("hume", 3, "p01", 2), ("kant", 1, "p02", 2)]
-- The words are in the order of their first places.
#guard (undecided "Zeno read Anselm and Zeno.").map (·.1) = ["zeno", "anselm"]
-- The span of a word is one word.
#guard ((audit (common.contains ·) lexicon (segment "We read Kant.".toList) fun _ =>
    none).words.map (·.span)) = [⟨2, 3⟩]

/-! ## Words that need no decision -/

-- A common word, in each case of its letters.
#guard undecided "The Book IS known." = []
-- A word with a register, and a member of a class of the lexicon.
#guard undecided "The supervenience of it." = [] && undecided "We delve here." = []
-- A word of a multiword member is not a member by itself.
#guard undecided "It is worth noting." = [("worth", 1, "p01", 2), ("noting", 1, "p01", 3)]
-- A compound with hyphens is known if each of its parts is known.
#guard undecided "The well-known truth-term is here." = []
#guard undecided "A well-formed book." = [("well-formed", 1, "p01", 1)]
#guard undecided "The supervenience-term and the delve-book." = []
-- The second word of a token is a part of a contraction: it needs no decision.
#guard undecided "It doesn't. Kant's book." = [("kant", 1, "p01", 4)]
-- A word with a digit, a number and a single letter are no words of the vocabulary.
#guard undecided "We read p53 in 1984 and x is here." = []
-- A punctuation mark is no word, and a word with an apostrophe can be common.
#guard undecided "It is here at 5 o'clock \u2014 in the caf\u00e9!" = []
-- A word in a quotation and a word in a heading need a decision too.
#guard undecided "# Hume\n\nWe read \"Kant\" here." = [("hume", 1, "p01", 0), ("kant", 1, "p02", 3)]
-- Code and mathematics have no words.
#guard undecided "We read `Kant` and $Hume$ here." = []
#guard undecided "" = []

/-! ## Words with a lemma -/

-- With no annotation, the audit reads forms: an inflected form needs its own decision.
#guard undecided "The superveniences delved." =
  [("superveniences", 1, "p01", 1), ("delved", 1, "p01", 2)]
-- With an annotation, a decision about the lemma is a decision about each of its forms.
#guard shown (audited "The superveniences delved."
    [("The", "the", .det), ("superveniences", "supervenience", .noun), ("delved", "delve", .verb),
     (".", ".", .punct)]).words = []
-- A word with no decision is in the list under its lemma, once for all of its forms.
#guard shown (audited "Zenos read. Zeno read."
    [("Zenos", "Zeno", .propn), ("read", "read", .verb), (".", ".", .punct),
     ("Zeno", "Zeno", .propn), ("read", "read", .verb), (".", ".", .punct)]).words =
  [("zeno", 2, "p01", 0)]
-- A reader can leave a lemma out with `_`: the audit then reads the form.
#guard shown (audited "The superveniences." [("The", "the", .det),
    ("superveniences", "_", .noun), (".", ".", .punct)]).words = [("superveniences", 1, "p01", 1)]

/-! ## Verbs with no decision on the class `animate` -/

-- A verb is a word with the part of speech `VERB`. A common verb needs a decision too.
#guard shown (audited "We read the book." [("We", "we", .pron), ("read", "read", .verb),
    ("the", "the", .det), ("book", "book", .noun), (".", ".", .punct)]).verbs =
  [("read", 1, "p01", 1)]
-- A member of the class, a member of another class, a member with the part of speech `VERB`
-- and a verb with a register have a decision. An auxiliary is no verb for the audit.
#guard shown (audited "We argue and delved. It rises and is leveraged."
    [("We", "we", .pron), ("argue", "argue", .verb), ("and", "and", .cconj),
     ("delved", "delve", .verb), (".", ".", .punct), ("It", "it", .pron), ("rises", "rise", .verb),
     ("and", "and", .cconj), ("is", "be", .aux), ("leveraged", "leverage", .verb),
     (".", ".", .punct)]).verbs = []
-- A verb is in the list under its lemma, with each of its places.
#guard shown (audited "We read.

It reads and we wrote."
    [("We", "we", .pron), ("read", "read", .verb), (".", ".", .punct)]
    [("It", "it", .pron), ("reads", "read", .verb), ("and", "and", .cconj), ("we", "we", .pron),
     ("wrote", "write", .verb), (".", ".", .punct)]).verbs =
  [("read", 2, "p01", 1), ("write", 1, "p02", 4)]
-- A paragraph with no annotation gives no verb: the audit cannot tell its verbs.
#guard shown (audited "We read.

It reads and we wrote."
    [("We", "we", .pron), ("read", "read", .verb), (".", ".", .punct)]).verbs =
  [("read", 1, "p01", 1)]

/-! ## Nouns that look like nominalisations -/

-- A noun looks like a nominalisation if its lemma has one of the endings after three
-- characters or more. A final `s` is not read.
#guard ["payment", "decision", "relation", "resistance", "existence", "tendency", "ability",
        "failure", "removal", "meaning", "analysis", "usage2", "payments"].map looksNominal =
  [true, true, true, true, true, true, true, true, true, true, true, false, true]
#guard ["book", "thing", "king", "page", "city", "goal", "basis", "image", "business", "class",
        "news", "ment"].all (!looksNominal ·)
-- A noun of the class `nominal` has a decision. A noun that looks like a nominalisation and
-- has no entry in the lexicon needs one.
#guard shown (audited "The investigation of the government."
    [("The", "the", .det), ("investigation", "investigation", .noun), ("of", "of", .adp),
     ("the", "the", .det), ("government", "government", .noun), (".", ".", .punct)]).nouns =
  [("government", 1, "p01", 4)]
-- The noun `leverage` has no decision: the member of the class is the verb.
#guard shown (audited "The leverage and the payments of the supervenience."
    [("The", "the", .det), ("leverage", "leverage", .noun), ("and", "and", .cconj),
     ("the", "the", .det), ("payments", "payment", .noun), ("of", "of", .adp),
     ("the", "the", .det), ("supervenience", "supervenience", .noun), (".", ".", .punct)]).nouns =
  [("leverage", 1, "p01", 1), ("payment", 1, "p01", 4)]
-- A word that is no noun, and a noun with no such ending.
#guard shown (audited "We read the meaning book."
    [("We", "we", .pron), ("read", "read", .verb), ("the", "the", .det),
     ("meaning", "mean", .verb), ("book", "book", .noun), (".", ".", .punct)]).nouns = []
-- With no annotation, the audit gives no verb and no noun.
#guard (fun result : Audit => result.verbs.isEmpty && result.nouns.isEmpty)
    (audit (common.contains ·) lexicon (segment "We read the government.".toList) fun _ => none)

/-! ## The kernel evaluates the audit -/

example : ((audit (["we", "read"].contains ·) Lexicon.empty (segment "We read Kant.".toList)
    fun _ => none).words.map (·.word)) = ["kant"] := by
  decide +kernel

example : (fun result : Audit => (result.words.map (·.word), result.verbs.map (·.word),
      result.nouns.map (·.word)))
    (audit (["we"].contains ·) Lexicon.empty (segment "We read payments.".toList) fun _ =>
      some (rows [("We", "we", .pron), ("read", "read", .verb), ("payments", "payment", .noun),
                  (".", ".", .punct)])) = (["read", "payment"], ["read"], ["payment"]) := by
  decide +kernel

end BarocoTest.Lexicon.Audit
