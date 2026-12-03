import Baroco.Syntax.View
import Baroco.Syntax.Wf
import Baroco.Wire.Conllu

/-!
# Tests for `Baroco.Syntax.View`
-/

namespace BarocoTest.Syntax.View

open Baroco.Source
open Baroco.Syntax
open Baroco.Wire

/-- The typed rows of an annotation of a paragraph. A sentence is a list of rows, and a row
has the form, the part of speech, the id of the head and the relation of a word, with a
space between each two of them. The words of the paragraph are the forms. An annotation with
an error has no rows. -/
def rows (sentences : List (List String)) : List Row :=
  let line (id : Nat) (columns : String) : String :=
    match columns.splitOn " " with
    | [form, upos, head, deprel] =>
      "\t".intercalate [toString (id + 1), form, form, upos, "_", "_", head, deprel, "_", "_"]
    | _ => ""
  let text := " ".intercalate (sentences.flatten.map fun columns => (columns.splitOn " ").headD "")
  let annotation := "\n\n".intercalate (sentences.map fun sentence =>
    "\n".intercalate (sentence.zipIdx.map fun (columns, id) => line id columns))
  match (segment text.toList).head?, readConllu annotation with
  | some block, .ok raw => ((validate block "s1" raw).rows).getD []
  | _, _ => []

/-- The forms of some rows. -/
def forms (found : List Row) : List String := found.map (·.form)

/-- The rows of the view `view` for the word with the form `form`. -/
def at_ (all : List Row) (form : String) (view : List Row → Row → List Row) : List String :=
  match all.find? (·.form == form) with
  | some row => forms (view all row)
  | none => ["?"]

/-- `Every event has a cause. So there is something that caused every event.` -/
def cause : List Row :=
  rows [["Every DET 2 det", "event NOUN 3 nsubj", "has VERB 0 root", "a DET 5 det",
         "cause NOUN 3 obj", ". PUNCT 3 punct"],
        ["So ADV 3 advmod", "there PRON 3 expl", "is VERB 0 root", "something PRON 3 nsubj",
         "that PRON 6 nsubj", "caused VERB 4 acl:relcl", "all DET 8 det", "events NOUN 6 obj",
         "? PUNCT 3 punct"]]

/-- `The man who came left and saw the first cause of the events of May.` -/
def man : List Row :=
  rows [["The DET 2 det", "man NOUN 5 nsubj", "who PRON 4 nsubj", "came VERB 2 acl:relcl",
         "left VERB 0 root", "and CCONJ 7 cc", "saw VERB 5 conj", "the DET 10 det",
         "first ADJ 10 amod", "cause NOUN 7 obj", "of ADP 13 case", "those DET 13 det",
         "events NOUN 10 nmod", "in ADP 15 case", "May PROPN 13 nmod", ". PUNCT 5 punct"]]

#guard cause.length = 15 && man.length = 16

/-! ## The dependents and the subtree of a word -/

#guard forms (children cause 2) = ["event", "cause", "."]
#guard forms (children cause 0) = []
#guard at_ cause "caused" (fun all row => subtree all row.word) = ["that", "caused", "all", "events"]
#guard at_ cause "something" (fun all row => subtree all row.word) =
  ["something", "that", "caused", "all", "events"]
-- The subtree of a root is its sentence.
#guard at_ cause "has" (fun all row => subtree all row.word) =
  ["Every", "event", "has", "a", "cause", "."]
#guard at_ cause "Every" (fun all row => subtree all row.word) = ["Every"]

-- A word is below each word on its way to the root, and not below itself.
#guard isBelow cause 2 0 && isBelow cause 1 0 && !isBelow cause 0 1 && !isBelow cause 2 2
-- A word of one sentence is not below a word of another sentence.
#guard !isBelow cause 2 9 && !isBelow cause 8 2

#guard spanOf (subtree cause 9) = some ⟨9, 14⟩
#guard spanOf [] = none
-- The span of rows that are not next to each other has the words between them.
#guard spanOf (children cause 2) = some ⟨1, 6⟩

-- The sentences of a paragraph are the spans of its rows by sentence.
#guard sentenceSpans cause = [⟨0, 6⟩, ⟨6, 15⟩] && sentenceSpans man = [⟨0, 16⟩]
#guard sentenceSpans [] = []
#guard (sentenceRows cause).map (·.length) = [6, 9] && sentenceRows [] = []

/-! ## The heads of clauses -/

-- A verb that is a root, and a verb with the relation of a clause.
#guard forms (clauseHeads cause) = ["has", "is", "caused"]
-- A clause on a noun is a clause, also when the noun is not a predicate. A conjunct of a
-- clause head is a clause head.
#guard forms (clauseHeads man) = ["came", "left", "saw"]

/-- `Cats and dogs are mammals. To err is human.` -/
def copular : List Row :=
  rows [["Cats NOUN 5 nsubj", "and CCONJ 3 cc", "dogs NOUN 1 conj", "are AUX 5 cop",
         "mammals NOUN 0 root", ". PUNCT 5 punct"],
        ["To PART 2 mark", "err VERB 4 csubj", "is AUX 4 cop", "human ADJ 0 root",
         "! PUNCT 4 punct"]]

-- A word with a copula is a predicate. A conjunct of a word that is no clause head is no
-- clause head, and a copula is no head.
#guard forms (clauseHeads copular) = ["mammals", "err", "human"]

/-- `A question. She seems happy, and wants to go, I think.` -/
def mixed : List Row :=
  rows [["A DET 2 det", "question NOUN 0 root", ". PUNCT 2 punct"],
        ["She PRON 2 nsubj", "seems VERB 0 root", "happy ADJ 2 xcomp", ", PUNCT 6 punct",
         "and CCONJ 6 cc", "wants VERB 2 conj", "to PART 8 mark", "go VERB 6 xcomp",
         ", PUNCT 11 punct", "I PRON 11 nsubj", "think VERB 2 parataxis", "! PUNCT 2 punct"]]

-- A root that is no verb and no copular predicate is no clause head, and a complement that
-- is no verb and has no copula is none.
#guard forms (clauseHeads mixed) = ["seems", "wants", "go", "think"]

/-! ## The subject of a clause -/

/-- The form of the subject of the clause whose head has the form `form`. -/
def subject (all : List Row) (form : String) (own : Bool := false) : Option String :=
  (all.find? (·.form == form)).bind fun row =>
    ((if own then ownSubject all row else subjectOf all row)).map (·.form)

#guard subject cause "has" = some "event" && subject cause "caused" = some "that"
#guard subject cause "is" = some "something"
#guard subject copular "mammals" = some "Cats" && subject copular "human" = some "err"
-- A conjunct with no subject has the subject of the clause before it.
#guard subject man "saw" (own := true) = none && subject man "saw" = some "man"
-- An open complement has the subject of its governor, or the object if the governor has one.
#guard subject mixed "go" (own := true) = none && subject mixed "go" = some "She"

/-- `This lets the concept do work. Go!` -/
def control : List Row :=
  rows [["This PRON 2 nsubj", "lets VERB 0 root", "the DET 4 det", "concept NOUN 2 obj",
         "do VERB 2 xcomp", "work NOUN 5 obj", ". PUNCT 2 punct"],
        ["Go VERB 0 root", "! PUNCT 1 punct"]]

#guard subject control "do" = some "concept" && subject control "lets" = some "This"
-- A clause can have no subject.
#guard subject control "Go" = none

/-- `The problem is that he left.`, with the clause as the predicate. -/
def outer : List Row :=
  rows [["The DET 2 det", "problem NOUN 6 nsubj:outer", "is AUX 6 cop", "that SCONJ 6 mark",
         "he PRON 6 nsubj", "left VERB 0 root", ". PUNCT 6 punct"]]

-- The subject of the clause comes before the subject of the outer clause.
#guard subject outer "left" = some "he"
#guard subject (rows [["Problem NOUN 2 nsubj:outer", "left VERB 0 root"]]) "left" = some "Problem"

/-! ## Passive clauses -/

/-- `The event was caused by something. It was seen. It caused that.` -/
def passive : List Row :=
  rows [["The DET 2 det", "event NOUN 4 nsubj:pass", "was AUX 4 aux:pass", "caused VERB 0 root",
         "by ADP 6 case", "something PRON 4 obl:agent", ". PUNCT 4 punct"],
        ["It PRON 3 nsubj:pass", "was AUX 3 aux:pass", "seen VERB 0 root", ". PUNCT 3 punct"],
        ["It PRON 2 nsubj", "made VERB 0 root", "that PRON 2 obj", "! PUNCT 2 punct"]]

#guard (clauseHeads passive).map (fun row => (row.form, isPassive passive row)) =
  [("caused", true), ("seen", true), ("made", false)]
#guard (clauseHeads passive).map (fun row => (agentOf passive row).map (·.form)) =
  [some "something", none, none]
-- A clause with a passive auxiliary and no passive subject is passive too.
#guard ((rows [["Was AUX 2 aux:pass", "seen VERB 0 root"]]).map fun row =>
    isPassive (rows [["Was AUX 2 aux:pass", "seen VERB 0 root"]]) row) = [false, true]

/-! ## Noun phrases -/

/-- The words of the noun phrase whose head has the form `form`. -/
def phrase (all : List Row) (form : String) : List String := at_ all form nounPhrase

-- A determiner, an adjective and a nominal modifier with its own words are in the phrase.
#guard phrase man "cause" = ["the", "first", "cause", "of", "those", "events", "in", "May"]
#guard phrase man "events" = ["those", "events", "in", "May"]
-- A clause on the noun is outside the phrase, and so is the case marker of the noun.
#guard phrase man "man" = ["The", "man"]
#guard phrase man "May" = ["May"]
-- A conjunct is outside the phrase.
#guard phrase copular "Cats" = ["Cats"]
#guard ((man.find? (·.form == "cause")).bind fun row => spanOf (nounPhrase man row)) =
  some ⟨7, 15⟩

/-- `its first two stone walls`. -/
def walls : List Row :=
  rows [["its PRON 5 nmod:poss", "first ADJ 5 amod", "two NUM 5 nummod", "stone NOUN 5 compound",
         "walls NOUN 0 root"]]

-- A possessive, a numeral and a part of a compound are in the phrase.
#guard phrase walls "walls" = ["its", "first", "two", "stone", "walls"]

-- A noun, a proper noun and a pronoun are nominals.
#guard (man.filter (·.isNominal)).map (·.form) = ["man", "who", "cause", "events", "May"]

/-! ## Bare plural subjects -/

/-- The rows of one sentence: for each word its form, its part of speech, its features, its
head and its relation. -/
def featured (words : List (String × Upos × Features × Option Nat × Relation)) : List Row :=
  words.zipIdx.map fun ((form, upos, features, head, relation), word) =>
    { word, sentence := 0, form, lemma := form, upos, features, head, relation }

/-- The features of a plural noun and of a verb in the present tense. -/
def plural : Features := [("Number", "Plur")]
@[inherit_doc plural] def present : Features := [("Tense", "Pres"), ("VerbForm", "Fin")]

/-- The words of the bare plural subjects of the present-tense clauses of some rows. -/
def bare (rows : List Row) : List Nat := (barePluralSubjects rows).map (·.word)

-- `Dogs bark.` and `Big dogs bark.`: a plural noun with no determiner is the subject of a
-- verb in the present tense. An adjective does not change this.
#guard bare (featured [("Dogs", .noun, plural, some 1, .nsubj), ("bark", .verb, present, none, .root)])
  = [0]
#guard bare (featured [("Big", .adj, [], some 1, .amod), ("dogs", .noun, plural, some 2, .nsubj),
    ("bark", .verb, present, none, .root)]) = [1]
-- `Dogs are loyal.`, `Dogs have barked.` and `Dogs are trained.`: the copula or the auxiliary
-- has the tense of the clause, and the subject of a passive clause is a subject.
#guard bare (featured [("Dogs", .noun, plural, some 2, .nsubj), ("are", .aux, present, some 2, .cop),
    ("loyal", .adj, [], none, .root)]) = [0]
#guard bare (featured [("Dogs", .noun, plural, some 2, .nsubj), ("have", .aux, present, some 2, .aux),
    ("barked", .verb, [("VerbForm", "Part")], none, .root)]) = [0]
#guard bare (featured [("Dogs", .noun, plural, some 2, .nsubjPass),
    ("are", .aux, present, some 2, .auxPass), ("trained", .verb, [("VerbForm", "Part")], none, .root)])
  = [0]
-- No bare plural: a determiner, a numeral or a possessor.
#guard bare (featured [("The", .det, [], some 1, .det), ("dogs", .noun, plural, some 2, .nsubj),
    ("bark", .verb, present, none, .root)]) = []
#guard bare (featured [("Two", .num, [], some 1, .nummod), ("dogs", .noun, plural, some 2, .nsubj),
    ("bark", .verb, present, none, .root)]) = []
#guard bare (featured [("Our", .pron, [], some 1, .nmodPoss), ("dogs", .noun, plural, some 2, .nsubj),
    ("bark", .verb, present, none, .root)]) = []
-- No bare plural: a noun with no feature `Number=Plur`, a pronoun and a proper noun.
#guard bare (featured [("Dogs", .noun, [], some 1, .nsubj), ("bark", .verb, present, none, .root)])
  = []
#guard bare (featured [("They", .pron, plural, some 1, .nsubj), ("bark", .verb, present, none, .root)])
  = []
#guard bare (featured [("Smiths", .propn, plural, some 1, .nsubj),
    ("bark", .verb, present, none, .root)]) = []
-- No subject of a clause in the present tense: a clause in the past tense, and an object.
#guard bare (featured [("Dogs", .noun, plural, some 1, .nsubj),
    ("barked", .verb, [("Tense", "Past"), ("VerbForm", "Fin")], none, .root)]) = []
#guard bare (featured [("We", .pron, [], some 1, .nsubj), ("like", .verb, present, none, .root),
    ("dogs", .noun, plural, some 1, .obj)]) = []
-- A verb with no feature `Tense` is in no tense for this question.
#guard bare (featured [("Dogs", .noun, plural, some 1, .nsubj), ("bark", .verb, [], none, .root)])
  = []

/-! ## The kernel evaluates the views -/

/-- `It follows.` -/
def small : List Row :=
  [{ word := 0, sentence := 0, form := "It", lemma := "it", upos := .pron, features := [],
     head := some 1, relation := .nsubj },
   { word := 1, sentence := 0, form := "follows", lemma := "follow", upos := .verb,
     features := [], head := none, relation := .root },
   { word := 2, sentence := 0, form := ".", lemma := ".", upos := .punct, features := [],
     head := some 1, relation := .punct }]

example : bare (featured [("Dogs", .noun, plural, some 2, .nsubj),
    ("are", .aux, present, some 2, .cop), ("loyal", .adj, [], none, .root)]) = [0] := by
  decide +kernel

example : ((clauseHeads small).map (·.word), (clauseHeads small).map fun row =>
    ((subjectOf small row).map (·.word), isPassive small row, spanOf (subtree small row.word))) =
    ([1], [(some 0, false, some ⟨0, 3⟩)]) := by
  decide +kernel

end BarocoTest.Syntax.View
