import Baroco.Style.Pack
import Baroco.Syntax.Wf
import Baroco.Wire.Conllu

/-!
# Tests for the detectors that read the tree of a syntax annotation
-/

namespace BarocoTest.Style.Structural

open Baroco
open Baroco.Source
open Baroco.Style
open Baroco.Syntax
open Baroco.Wire

/-- The lexicon of the tests. -/
def lexicon : Lexicon :=
  { classes := [("do", ["do", "does", "did", "doing", "done"]), ("not", ["not", "n't"]),
                ("significance-verb", ["highlighting", "underscoring"]),
                ("nominal", ["investigation", "decision"]), ("light", ["take", "make", "took"]),
                ("be", ["is", "was", "were"]),
                ("significance", ["crucial", "key"]), ("vague", ["role", "moment"]),
                ("person", ["we", "she", "who", "author"]),
                ("copula-verb", ["mark", "represent"]),
                ("copula-substitute", [.phrase ["serves", "as"]]),
                ("plain-ly", ["only", "early"])] }

/-- The document of one paragraph for each list of sentences. A sentence is a list of rows,
and a row has the form, the lemma, the part of speech, the id of the head and the relation
of a word, with a space between each two of them, and then its features if it has them. The
words of a paragraph are the forms. An annotation with an error gives a paragraph with no
parse. The reader of each parse is `s1`. -/
def doc (paragraphs : List (List (List String))) : Doc :=
  let line (id : Nat) (columns : String) : String :=
    match columns.splitOn " " with
    | [form, lemma, upos, head, deprel] =>
      "\t".intercalate [toString (id + 1), form, lemma, upos, "_", "_", head, deprel, "_", "_"]
    | [form, lemma, upos, head, deprel, feats] =>
      "\t".intercalate [toString (id + 1), form, lemma, upos, "_", feats, head, deprel, "_", "_"]
    | _ => ""
  let texts := paragraphs.map fun sentences =>
    " ".intercalate (sentences.flatten.map fun columns => (columns.splitOn " ").headD "")
  let blocks := segment ("\n\n".intercalate texts).toList
  let parses := (blocks.zip paragraphs).filterMap fun (block, sentences) =>
    let annotation := "\n\n".intercalate (sentences.map fun sentence =>
      "\n".intercalate (sentence.zipIdx.map fun (columns, id) => line id columns))
    match readConllu annotation with
    | .ok raw => ((validate block "s1" raw).rows).map fun rows =>
        (block.id, ({ reader := "s1", rows } : Parse))
    | .error _ => none
  Doc.of blocks lexicon parses

/-- The paragraph, the first word and the word after the last word of each hit of a
detector. -/
def spans (detect : Doc → List Hit) (document : Doc) : List (String × Nat × Nat) :=
  (detect document).map fun hit => (hit.para.toString, hit.span.start, hit.span.stop)

/-- A paragraph with no parse: the words of a text. -/
def bare (text : String) : List (List String) := [(text.splitOn " ").map (· ++ " x X 0 dep")]

/-! ## Doing work, with the subject of the clause -/

/-- `The distinction does a lot of work here.` -/
def distinction : List (List String) :=
  [["The the DET 2 det", "distinction distinction NOUN 3 nsubj", "does do VERB 0 root",
    "a a DET 5 det", "lot lot NOUN 3 obj", "of of ADP 7 case", "work work NOUN 5 nmod",
    "here here ADV 3 advmod", ". . PUNCT 3 punct"]]

-- The subject is no person, and `work` is below the form of `do`.
#guard spans doingWorkRefined (doc [distinction]) = [("p01", 2, 7)]
#guard (doc [distinction]).readers = ["s1"]
-- A conjunct has the subject of the clause before it.
#guard spans doingWorkRefined (doc [[["The the DET 2 det", "idea idea NOUN 3 nsubj",
    "emerged emerge VERB 0 root", "and and CCONJ 5 cc", "does do VERB 3 conj",
    "real real ADJ 7 amod", "work work NOUN 5 obj", ". . PUNCT 3 punct"]]]) = [("p01", 4, 7)]
-- The subject of a relative clause stands for the noun of the clause.
#guard spans doingWorkRefined (doc [[["The the DET 2 det", "premise premise NOUN 7 nsubj",
    "that that PRON 4 nsubj", "does do VERB 2 acl:relcl", "the the DET 6 det",
    "work work NOUN 4 obj", "holds hold VERB 0 root", ". . PUNCT 7 punct"]]]) = [("p01", 3, 6)]

-- A subject that is a person: a pronoun or a noun of the class `person`, a proper noun, and
-- the noun of a relative clause.
#guard spans doingWorkRefined (doc [[["We we PRON 2 nsubj", "do do VERB 0 root",
    "the the DET 5 det", "hard hard ADJ 5 amod", "work work NOUN 2 obj", ". . PUNCT 2 punct"]]]) = []
#guard spans doingWorkRefined (doc [[["Kant Kant PROPN 2 nsubj", "does do VERB 0 root",
    "the the DET 4 det", "work work NOUN 2 obj", ". . PUNCT 2 punct"]]]) = []
#guard spans doingWorkRefined (doc [[["The the DET 2 det", "author author NOUN 7 nsubj",
    "that that PRON 4 nsubj", "does do VERB 2 acl:relcl", "the the DET 6 det",
    "work work NOUN 4 obj", "holds hold VERB 0 root", ". . PUNCT 7 punct"]]]) = []
-- The word `work` is the verb, and the form of `do` is its auxiliary.
#guard spans doingWorkRefined (doc [[["Does do AUX 4 aux", "the the DET 3 det",
    "argument argument NOUN 4 nsubj", "work work VERB 0 root", "? ? PUNCT 4 punct"]]]) = []
-- A clause with no subject.
#guard spans doingWorkRefined (doc [[["Do do VERB 0 root", "the the DET 3 det",
    "work work NOUN 1 obj", "! ! PUNCT 1 punct"]]]) = []

-- In a paragraph with no parse, each hit of the words is a hit.
#guard spans doingWork (doc [bare "We do the hard work"]) = [("p01", 1, 5)]
#guard spans doingWorkRefined (doc [bare "We do the hard work"]) = [("p01", 1, 5)]
#guard (doc [bare "We do the hard work"]).readers = []

/-! ## A copula verb with a noun phrase as its object -/

/-- `This result represents a major advance.` -/
def advance : List (List String) :=
  [["This this DET 2 det", "result result NOUN 3 nsubj", "represents represent VERB 0 root",
    "a a DET 6 det", "major major ADJ 6 amod", "advance advance NOUN 3 obj",
    ". . PUNCT 3 punct"]]

-- The hit is the verb and the noun phrase of its object.
#guard (copulaVerbs (doc [advance])).map (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(2, 6, "\"represent\" with a noun phrase as its object")]
#guard spans copulaVerbs (doc [[["The the DET 2 det", "treaty treaty NOUN 3 nsubj",
    "marks mark VERB 0 root", "the the DET 5 det", "end end NOUN 3 obj", "of of ADP 8 case",
    "the the DET 8 det", "war war NOUN 5 nmod", ". . PUNCT 3 punct"]]]) = [("p01", 2, 8)]
-- A clause with no subject among its words.
#guard spans copulaVerbs (doc [[["Representing represent VERB 6 advcl", "an an DET 3 det",
    "advance advance NOUN 1 obj", ", , PUNCT 1 punct", "it it PRON 6 nsubj",
    "won win VERB 0 root", ". . PUNCT 6 punct"]]]) = [("p01", 0, 3)]

-- A subject that is a person, an object that is no noun, and a passive clause.
#guard spans copulaVerbs (doc [[["She she PRON 2 nsubj", "represents represent VERB 0 root",
    "the the DET 4 det", "union union NOUN 2 obj", ". . PUNCT 2 punct"]]]) = []
#guard spans copulaVerbs (doc [[["It it PRON 2 nsubj", "represents represent VERB 0 root",
    "them they PRON 2 obj", ". . PUNCT 2 punct"]]]) = []
#guard spans copulaVerbs (doc [[["The the DET 2 det", "idea idea NOUN 4 nsubj:pass",
    "is be AUX 4 aux:pass", "represented represent VERB 0 root", "by by ADP 7 case",
    "a a DET 7 det", "symbol symbol NOUN 4 obl:agent", ". . PUNCT 4 punct"]]]) = []
-- A verb that is not in the class, and a paragraph with no parse.
#guard spans copulaVerbs (doc [[["This this DET 2 det", "result result NOUN 3 nsubj",
    "shows show VERB 0 root", "an an DET 5 det", "advance advance NOUN 3 obj",
    ". . PUNCT 3 punct"]]]) = []
#guard spans copulaVerbs (doc [bare "This result represents a major advance"]) = []

/-! ## Adverbs in -ly -/

/-- `It quickly and quietly ran early, only on a likely family day.` -/
def adverbs : List (List String) :=
  [["It it PRON 5 nsubj", "quickly quickly ADV 5 advmod", "and and CCONJ 4 cc",
    "Quietly quietly ADV 2 conj", "ran run VERB 0 root", "early early ADV 5 advmod",
    ", , PUNCT 8 punct", "only only ADV 13 advmod", "on on ADP 13 case", "a a DET 13 det",
    "likely likely ADJ 13 amod", "family family NOUN 13 compound", "day day NOUN 5 obl",
    ". . PUNCT 5 punct"]]

-- An adverb in -ly is a hit. A word of the class `plain-ly`, an adjective and a noun are
-- none. The form is compared by its key.
#guard (adverbLoad (doc [adverbs])).map (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(1, 2, "an adverb in -ly"), (3, 4, "an adverb in -ly")]
#guard spans adverbLoad (doc [bare "It quickly and quietly ran"]) = []
#guard spans adverbLoad (doc [[["Fly fly ADV 0 root"]]]) = [("p01", 0, 1)]
#guard spans adverbLoad (doc [[["ly ly ADV 0 root"]]]) = []

/-! ## Triads -/

/-- `The plan is fast, cheap and reliable.` -/
def triad : List (List String) :=
  [["The the DET 2 det", "plan plan NOUN 4 nsubj", "is be AUX 4 cop", "fast fast ADJ 0 root",
    ", , PUNCT 6 punct", "cheap cheap ADJ 4 conj", "and and CCONJ 8 cc",
    "reliable reliable ADJ 4 conj", ". . PUNCT 4 punct"]]

-- A word with two conjuncts of its part of speech: the hit is the words from the first
-- conjunct to the end of the last one.
#guard (triads (doc [triad])).map (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(3, 8, "a coordination of three words with the part of speech ADJ")]
#guard spans triads (doc [[["We we PRON 2 nsubj", "came come VERB 0 root", ", , PUNCT 4 punct",
    "saw see VERB 2 conj", "and and CCONJ 6 cc", "left leave VERB 2 conj",
    "the the DET 8 det", "town town NOUN 6 obj", ". . PUNCT 2 punct"]]]) = [("p01", 1, 8)]
-- Two conjuncts, four conjuncts, and conjuncts of two parts of speech are no triad.
#guard spans triads (doc [[["It it PRON 3 nsubj", "is be AUX 3 cop", "fast fast ADJ 0 root",
    "and and CCONJ 5 cc", "cheap cheap ADJ 3 conj", ". . PUNCT 3 punct"]]]) = []
#guard spans triads (doc [[["a a X 0 root", "b b X 1 conj", "c c X 1 conj", "d d X 1 conj"]]]) = []
#guard spans triads (doc [[["It it PRON 3 nsubj", "is be AUX 3 cop", "fast fast ADJ 0 root",
    ", , PUNCT 5 punct", "a a DET 6 det", "bargain bargain NOUN 3 conj", "and and CCONJ 8 cc",
    "reliable reliable ADJ 3 conj", ". . PUNCT 3 punct"]]]) = []
#guard spans triads (doc [bare "fast , cheap and reliable"]) = []

/-! ## A participle clause at the end of a sentence -/

/-- `The court agreed, highlighting the key role of the rule.` -/
def trailing : List (List String) :=
  [["The the DET 2 det", "court court NOUN 3 nsubj", "agreed agree VERB 0 root",
    ", , PUNCT 5 punct", "highlighting highlight VERB 3 advcl", "the the DET 8 det",
    "key key ADJ 8 amod", "role role NOUN 5 obj", "of of ADP 11 case", "the the DET 11 det",
    "rule rule NOUN 8 nmod", ". . PUNCT 3 punct"]]

-- The verb is in the class `significance-verb`: the hit is the clause without the comma
-- and without the full stop.
#guard (trailingParticiples (doc [trailing])).map (fun hit =>
    (hit.span.start, hit.span.stop, hit.why)) =
  [(4, 11, "a participle clause after a comma at the end of the sentence")]
-- The object has a word of the class `vague` or `significance`.
#guard spans trailingParticiples (doc [[["It it PRON 2 nsubj", "ended end VERB 0 root",
    ", , PUNCT 4 punct", "marking mark VERB 2 advcl", "a a DET 7 det",
    "crucial crucial ADJ 7 amod", "change change NOUN 4 obj", ". . PUNCT 2 punct"]]]) =
  [("p01", 3, 7)]
#guard spans trailingParticiples (doc [[["It it PRON 2 nsubj", "ended end VERB 0 root",
    ", , PUNCT 4 punct", "playing play VERB 2 advcl", "its its PRON 6 nmod:poss",
    "role role NOUN 4 obj", ". . PUNCT 2 punct"]]]) = [("p01", 3, 6)]
-- No word of these classes, no comma, and a clause that is not at the end of the sentence.
#guard spans trailingParticiples (doc [[["It it PRON 2 nsubj", "ended end VERB 0 root",
    ", , PUNCT 4 punct", "leaving leave VERB 2 advcl", "the the DET 6 det",
    "town town NOUN 4 obj", ". . PUNCT 2 punct"]]]) = []
#guard spans trailingParticiples (doc [[["It it PRON 2 nsubj", "ended end VERB 0 root",
    "highlighting highlight VERB 2 advcl", "the the DET 5 det", "role role NOUN 3 obj",
    ". . PUNCT 2 punct"]]]) = []
#guard spans trailingParticiples (doc [[["Highlighting highlight VERB 6 advcl",
    "the the DET 3 det", "role role NOUN 1 obj", ", , PUNCT 1 punct", "it it PRON 6 nsubj",
    "ended end VERB 0 root", ". . PUNCT 6 punct"]]]) = []
-- A clause that is no adverbial clause, and a verb with no form in -ing.
#guard spans trailingParticiples (doc [[["It it PRON 2 nsubj", "ended end VERB 0 root",
    ", , PUNCT 4 punct", "highlighting highlight VERB 2 conj", "the the DET 6 det",
    "role role NOUN 4 obj", ". . PUNCT 2 punct"]]]) = []
#guard spans trailingParticiples (doc [[["It it PRON 2 nsubj", "ended end VERB 0 root",
    ", , PUNCT 5 punct", "to to PART 5 mark", "underscore underscore VERB 2 advcl",
    "the the DET 7 det", "role role NOUN 5 obj", ". . PUNCT 2 punct"]]]) = []

/-! ## A fragment with an -ing form as its root -/

/-- `The court agreed. Leaving the question open.` -/
def fragment : List (List String) :=
  [["The the DET 2 det", "court court NOUN 3 nsubj", "agreed agree VERB 0 root VerbForm=Fin",
    ". . PUNCT 3 punct"],
   ["Leaving leave VERB 0 root VerbForm=Ger", "the the DET 3 det", "question question NOUN 1 obj",
    "open open ADJ 1 xcomp", ". . PUNCT 1 punct"]]

-- The root of the second sentence is a form in -ing, the sentence has no finite verb, and
-- the sentence before it has one. The hit is the sentence.
#guard (gerundFragments (doc [fragment])).map (fun hit =>
    (hit.span.start, hit.span.stop, hit.why)) =
  [(4, 9, "a sentence with a form in -ing as its root and no finite verb")]
-- A finite auxiliary, the first sentence of a paragraph, and a root with no form in -ing.
#guard spans gerundFragments (doc [[["It it PRON 2 nsubj", "ended end VERB 0 root VerbForm=Fin",
    ". . PUNCT 2 punct"], ["It it PRON 3 nsubj", "is be AUX 3 aux VerbForm=Fin",
    "leaving leave VERB 0 root VerbForm=Part", ". . PUNCT 3 punct"]]]) = []
#guard spans gerundFragments (doc [[["Leaving leave VERB 0 root VerbForm=Ger",
    "now now ADV 1 advmod", ". . PUNCT 1 punct"], ["It it PRON 2 nsubj",
    "ended end VERB 0 root VerbForm=Fin", ". . PUNCT 2 punct"]]]) = []
#guard spans gerundFragments (doc [[["It it PRON 2 nsubj", "ended end VERB 0 root VerbForm=Fin",
    ". . PUNCT 2 punct"], ["A a DET 2 det", "question question NOUN 0 root",
    ". . PUNCT 2 punct"]]]) = []
-- A verb with no feature VerbForm can be finite, so the sentence is no fragment for the
-- rule. A sentence before with no finite verb is no full sentence.
#guard spans gerundFragments (doc [[["It it PRON 2 nsubj", "ended end VERB 0 root VerbForm=Fin",
    ". . PUNCT 2 punct"], ["It it PRON 3 nsubj", "is be AUX 3 aux",
    "leaving leave VERB 0 root VerbForm=Part", ". . PUNCT 3 punct"]]]) = []
#guard spans gerundFragments (doc [[["A a DET 2 det", "question question NOUN 0 root",
    ". . PUNCT 2 punct"], ["Leaving leave VERB 0 root VerbForm=Ger", "now now ADV 1 advmod",
    ". . PUNCT 1 punct"]]]) = []

/-! ## Passive clauses with no agent -/

/-- `The plan was approved. The report was written by the team. It failed.` -/
def passives : List (List String) :=
  [["The the DET 2 det", "plan plan NOUN 4 nsubj:pass", "was be AUX 4 aux:pass",
    "approved approve VERB 0 root", ". . PUNCT 4 punct"],
   ["The the DET 2 det", "report report NOUN 4 nsubj:pass", "was be AUX 4 aux:pass",
    "written write VERB 0 root", "by by ADP 7 case", "the the DET 7 det",
    "team team NOUN 4 obl:agent", ". . PUNCT 4 punct"],
   ["It it PRON 2 nsubj", "failed fail VERB 0 root", ". . PUNCT 2 punct"]]

-- A passive clause with no agent: the hit is the passive auxiliary and the verb. A passive
-- clause with an agent and an active clause are no hits.
#guard (agentlessPassives (doc [passives])).map (fun hit =>
    (hit.span.start, hit.span.stop, hit.why)) = [(2, 4, "a passive clause with no agent")]
#guard (doc [passives]).clauseCount = 3 && (doc [bare "It was approved"]).clauseCount = 0
#guard spans agentlessPassives (doc [bare "The plan was approved"]) = []
-- A passive clause with no auxiliary: the hit is the verb.
#guard spans agentlessPassives (doc [[["Plans plan NOUN 2 nsubj:pass",
    "approved approve VERB 0 root"]]]) = [("p01", 1, 2)]

/-! ## An action that is the subject of a light verb or of a copula -/

-- The hit is the noun phrase of the subject and the verb or the copula.
#guard (hiddenActions (doc [[["An a DET 2 det", "investigation investigation NOUN 6 nsubj",
    "of of ADP 5 case", "the the DET 5 det", "fire fire NOUN 2 nmod", "took take VERB 0 root",
    "place place NOUN 6 obj", ". . PUNCT 6 punct"]]])).map (fun hit =>
    (hit.span.start, hit.span.stop, hit.why)) =
  [(0, 6, "the action noun \"investigation\" is the subject of the light verb \"took\"")]
#guard (hiddenActions (doc [[["The the DET 2 det", "decisions decision NOUN 4 nsubj",
    "were be AUX 4 cop", "hard hard ADJ 0 root", ". . PUNCT 4 punct"]]])).map (fun hit =>
    (hit.span.start, hit.span.stop, hit.why)) =
  [(0, 3, "the action noun \"decisions\" is the subject of the copula \"were\"")]
#guard spans hiddenActions (doc [[["The the DET 2 det", "decision decision NOUN 4 nsubj:pass",
    "was be AUX 4 aux:pass", "made make VERB 0 root", ". . PUNCT 4 punct"]]]) = [("p01", 0, 4)]
-- A form of `be` that is the head of its clause is a copula too.
#guard (hiddenActions (doc [[["The the DET 2 det", "decision decision NOUN 3 nsubj",
    "is be AUX 0 root", "that that SCONJ 6 mark", "we we PRON 6 nsubj", "go go VERB 3 ccomp",
    ". . PUNCT 3 punct"]]])).map (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(0, 3, "the action noun \"decision\" is the subject of the copula \"is\"")]
-- A subject that is no action noun, a verb that is no light verb, and an action noun that
-- is the object.
#guard spans hiddenActions (doc [[["The the DET 2 det", "court court NOUN 3 nsubj",
    "took take VERB 0 root", "a a DET 5 det", "decision decision NOUN 3 obj",
    ". . PUNCT 3 punct"]]]) = []
#guard spans hiddenActions (doc [[["The the DET 2 det", "investigation investigation NOUN 3 nsubj",
    "ended end VERB 0 root", ". . PUNCT 3 punct"]]]) = []
#guard spans hiddenActions (doc [bare "The decision was hard"]) = []

/-! ## A subject that starts late -/

/-- A sentence with `count` words before its subject: `In w w ... w, the court agreed.` -/
def late (count : Nat) : List (List String) :=
  [["In in ADP 2 case", s!"w w NOUN {count + 4} obl"] ++
   (List.replicate (count - 2) "w w NOUN 2 nmod") ++
   [s!", , PUNCT 2 punct", s!"the the DET {count + 3} det",
    s!"court court NOUN {count + 4} nsubj", s!"agreed agree VERB 0 root",
    s!". . PUNCT {count + 4} punct"]]

-- The subject starts after 12 words or more: the hit is the noun phrase of the subject. A
-- punctuation mark is no word in this count.
#guard (lateSubjects (doc [late 12])).map (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(13, 15, "the subject starts after 12 words")]
#guard spans lateSubjects (doc [late 11]) = []
#guard (lateSubjects (doc [late 20])).map (·.why) = ["the subject starts after 20 words"]
-- A sentence whose root has no subject, and a paragraph with no parse.
#guard spans lateSubjects (doc [[["Go go VERB 0 root", "! ! PUNCT 1 punct"]]]) = []
#guard spans lateSubjects (doc [bare "In the end the court agreed"]) = []

/-! ## The rules -/

-- The rule of the adverbs needs the syntax layer, and its budget counts the words of the
-- paragraphs with a parse: 2 hits for each 100 words.
#guard Pack.styW09.needs = [.words, .syntax] && Pack.styW09.budget = some (.rate 2 100)
#guard (doc [adverbs, bare (" ".intercalate (List.replicate 300 "w"))]).parsedWordCount = 12
#guard ((Pack.styW09.findings (doc [adverbs, bare (" ".intercalate (List.replicate 300 "w"))])).map
    fun finding => (finding.place.map (·.span.start), finding.readers)) = [(some 3, ["s1"])]
-- The rules of the refined detectors read the syntax layer in this build.
#guard Pack.styW04.readsSyntax && Pack.styW06.readsSyntax && Pack.styW09.readsSyntax
-- The budget of the rule of triads counts the triads only: a semicolon chain is a finding in
-- each case.
#guard Pack.styS05.budget = some (.rate 1 300) && Pack.styS05.readsSyntax
#guard ((Pack.styS05.findings (doc [triad, triad, bare "a ; b ; c ."])).map fun finding =>
    (finding.place.map (·.para.toString), finding.message)) =
  [(some "p02", "Triad or semicolon chain (a coordination of three words with the part of " ++
     "speech ADJ). This is hit 2 of 2; the budget is 1 for each 300 words."),
   (some "p03", "Triad or semicolon chain (2 semicolons in one sentence).")]
#guard Pack.styS07.needs = [.words, .syntax] && Pack.styS07.severity == .ban
#guard Pack.styS09.needs = [.words, .syntax] && Pack.styS09.severity == .ban
-- The budget of the rule of the passive clauses counts the clauses of the paragraphs with a
-- parse: 1 passive clause with no agent for each 10 clauses.
#guard Pack.styS10.budget = some (.share 1 10) && Pack.styS10.needs = [.words, .syntax]
#guard (Pack.styS10.findings (doc [passives])).length = 0
#guard ((Pack.styS10.findings (doc [passives, passives])).map fun finding =>
    (finding.place.map (·.para.toString), finding.message)) =
  [(some "p02", "Agentless passive (a passive clause with no agent). This is hit 2 of 2; " ++
     "the budget is 1 for each 10 clauses.")]
#guard Pack.clarity.rules.map (·.id) = ["STY-S10", "STY-S11", "STY-S13"]
-- The rule of the copula substitutes has the members of its class and the copula verbs.
#guard spans Pack.styW06.detect (doc [advance, bare "It serves as a sign"]) =
  [("p02", 1, 3), ("p01", 2, 6)]
-- A finding that the rule gives only with the annotation names the reader.
#guard ((Pack.styW06.findings (doc [advance])).map (·.readers)) = [["s1"]]
#guard ((Pack.styW04.findings (doc [distinction])).map (·.readers)) = [[]]

/-! ## The kernel evaluates the detectors -/

/-- A document of one paragraph with a parse: `It quickly ran.` -/
def small : Doc :=
  let block : Block := { id := ⟨1⟩, start := 0, stop := 15, text := "It quickly ran.".toList }
  Doc.of [block] lexicon [(⟨1⟩, { reader := "s1", rows :=
    [{ word := 0, sentence := 0, form := "It", lemma := "it", upos := .pron, features := [],
       head := some 2, relation := .nsubj },
     { word := 1, sentence := 0, form := "quickly", lemma := "quickly", upos := .adv,
       features := [], head := some 2, relation := .advmod },
     { word := 2, sentence := 0, form := "ran", lemma := "run", upos := .verb, features := [],
       head := none, relation := .root },
     { word := 3, sentence := 0, form := ".", lemma := ".", upos := .punct, features := [],
       head := some 2, relation := .punct }] })]

example : ((adverbLoad small).map (·.span.start), (copulaVerbs small).length,
    (doingWorkRefined small).length) = ([1], 0, 0) := by
  decide +kernel

example : ((triads small).length, (trailingParticiples small).length,
    (gerundFragments small).length, (agentlessPassives small).length,
    (hiddenActions small).length, (lateSubjects small).length, small.clauseCount) =
    (0, 0, 0, 0, 0, 0, 1) := by
  decide +kernel

end BarocoTest.Style.Structural
