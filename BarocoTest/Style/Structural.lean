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
                ("scope", ["broader"]), ("trend", ["trend", .tagged "shift" "NOUN"]),
                ("attribution", ["consider", "considered", "seen"]),
                ("weasel", [.phrase ["experts", "say"], .phrase ["widely", "considered"]]),
                ("person", ["we", "she", "who", "author"]),
                ("copula-verb", ["mark", "represent"]),
                ("copula-substitute", [.phrase ["serves", "as"]]),
                ("plain-ly", ["only", "early"]), ("animate", ["assume", "believe"]),
                ("problem-noun", ["paradox", "trap", "divide", "vacuum"])]
    register := [("supervenience", .technical), ("base", .plain), ("vacuum", .technical)] }

/-- The document of one paragraph for each list of sentences. A sentence is a list of rows,
and a row has the form, the lemma, the part of speech, the id of the head and the relation
of a word, with a space between each two of them, and then its features if it has them, and
after the features the column MISC if it has alternatives. The words of a paragraph are the
forms. A row with no space, such as `[@smith2020]`, is text
with no word: it is in the text of the paragraph and not in the annotation. An annotation
with an error gives a paragraph with no parse. The reader of each parse is `s1`. -/
def doc (paragraphs : List (List (List String))) : Doc :=
  let line (id : Nat) (columns : String) : String :=
    match columns.splitOn " " with
    | [form, lemma, upos, head, deprel] =>
      "\t".intercalate [toString (id + 1), form, lemma, upos, "_", "_", head, deprel, "_", "_"]
    | [form, lemma, upos, head, deprel, feats] =>
      "\t".intercalate [toString (id + 1), form, lemma, upos, "_", feats, head, deprel, "_", "_"]
    | [form, lemma, upos, head, deprel, feats, misc] =>
      "\t".intercalate [toString (id + 1), form, lemma, upos, "_", feats, head, deprel, "_", misc]
    | _ => ""
  let texts := paragraphs.map fun sentences =>
    " ".intercalate (sentences.flatten.map fun columns => (columns.splitOn " ").headD "")
  let blocks := segment ("\n\n".intercalate texts).toList
  let parses := (blocks.zip paragraphs).filterMap fun (block, sentences) =>
    let annotation := "\n\n".intercalate (sentences.map fun sentence =>
      "\n".intercalate (((sentence.filter fun columns => (columns.splitOn " ").length > 1).zipIdx).map
        fun (columns, id) => line id columns))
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

/-! ## A thing that does what only a person does -/

/-- A sentence where a method assumes something. -/
def assuming : List (List String) :=
  [["The the DET 2 det", "method method NOUN 3 nsubj", "assumes assume VERB 0 root",
    "that that SCONJ 8 mark", "the the DET 6 det", "list list NOUN 8 nsubj", "is be AUX 8 cop",
    "complete complete ADJ 3 ccomp", ". . PUNCT 3 punct"]]

/-- A reading with the chain `e1` of a kind at the words of the subject of the sentence. -/
def actor (kind : Read.ChainKind) (answers : List (Oblig.Key × Read.Answer) := []) :
    Read.Reading :=
  { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text, .words] }
    chains := [{ id := "e1", label := "the method", kind, mentions := [⟨⟨1⟩, ⟨0, 2⟩⟩] }]
    answers }

-- The subject of a verb of the class `animate` is of a chain that is about no actor: the hit
-- is the words from the subject to the verb.
#guard ((inanimateActors ((doc [assuming]).readBy (actor .abstract))).map
    fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(1, 3, "\"the method\", a chain of the kind abstract, is the subject of the verb " ++
          "\"assumes\"")]
#guard spans inanimateActors ((doc [assuming]).readBy (actor .object)) = [("p01", 1, 3)]
#guard spans inanimateActors ((doc [assuming]).readBy (actor .place)) = [("p01", 1, 3)]
-- A person and a group do such an action, and the rule does not read each other kind.
#guard [Read.ChainKind.person, .group, .event, .claim, .text, .other].all fun kind =>
  inanimateActors ((doc [assuming]).readBy (actor kind)) == []
-- A document with no reading, a subject with no chain, and a paragraph with no parse.
#guard inanimateActors (doc [assuming]) = []
#guard inanimateActors ((doc [assuming]).readBy { actor .abstract with chains := [] }) = []
#guard inanimateActors ((doc [bare "The method assumes it ."]).readBy (actor .abstract)) = []
-- A verb of no such class.
#guard inanimateActors ((doc [[["The the DET 2 det", "method method NOUN 3 nsubj",
    "works work VERB 0 root", ". . PUNCT 3 punct"]]]).readBy (actor .abstract)) = []
-- The subject of a passive clause does not do the action.
#guard inanimateActors ((doc [[["The the DET 2 det", "method method NOUN 4 nsubj:pass",
    "is be AUX 4 aux:pass", "believed believe VERB 0 root", ". . PUNCT 4 punct"]]]).readBy
    (actor .abstract)) = []
-- A pronoun whose answer names the chain is of the chain.
#guard spans inanimateActors ((doc [[["It it PRON 2 nsubj", "assumes assume VERB 0 root",
    "much much ADV 2 advmod", ". . PUNCT 2 punct"]]]).readBy
    { actor .abstract [(⟨⟨1⟩, .ref, 0⟩, .given (.reference (.chain "e1")))] with
      chains := [{ id := "e1", label := "the method", kind := .abstract, mentions := [] }] }) =
  [("p01", 0, 2)]
-- A second verb has the subject of the first one, and the actor of a relative clause is the
-- noun that the clause is about.
#guard spans inanimateActors ((doc [[["The the DET 2 det", "method method NOUN 3 nsubj",
    "works work VERB 0 root", "and and CCONJ 5 cc", "assumes assume VERB 3 conj",
    "much much ADV 5 advmod", ". . PUNCT 3 punct"]]]).readBy (actor .abstract)) =
  [("p01", 1, 5)]
#guard spans inanimateActors ((doc [[["We we PRON 2 nsubj", "use use VERB 0 root",
    "a a DET 4 det", "method method NOUN 2 obj", "that that PRON 6 nsubj",
    "assumes assume VERB 4 acl:relcl", "much much ADV 6 advmod", ". . PUNCT 2 punct"]]]).readBy
    { actor .abstract with
      chains := [{ id := "e1", label := "the method", kind := .abstract
                   mentions := [⟨⟨1⟩, ⟨2, 4⟩⟩] }] }) =
  [("p01", 3, 6)]
-- A finding of the rule rests on the reading and on the annotation.
#guard ((Style.findings [Pack.styS12] (doc [assuming]) [actor .abstract]).map
    fun finding => (finding.check, finding.readers)) = [("STY-S12", ["b1", "s1"])]
#guard Style.findings [Pack.styS12] (doc [assuming]) = []
#guard Pack.styS12.needs = [.words, .syntax, .reading] && Pack.styP02.reads .reading

/-! ## A label that the text coins -/

/-- A sentence with the label `the complexity trap`, and a sentence with the same label in
the plural. -/
def trapped : List (List String) :=
  [["The the DET 3 det", "complexity complexity NOUN 3 compound", "trap trap NOUN 4 nsubj",
    "grows grow VERB 0 root", ". . PUNCT 4 punct"],
   ["These this DET 3 det", "complexity complexity NOUN 3 compound", "traps trap NOUN 4 nsubj",
    "grow grow VERB 0 root", ". . PUNCT 4 punct"]]

/-- A reading of the reader `b1` with a unit of a force at some words of the first
paragraph. -/
def defining (force : Read.Force) (start stop : Nat) : Read.Reading :=
  { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text, .words] }
    units := [{ id := "u1", place := ⟨⟨1⟩, ⟨start, stop⟩⟩, force, holder := .author
                ctx := .root }] }

/-- The words and the reason of each hit of the rule of the labels. -/
def labels (view : Doc) : List (Nat × Nat × Option Style.Severity × String) :=
  (coinedLabels view).map fun hit => (hit.span.start, hit.span.stop, hit.severity, hit.why)

-- A noun of the class with a word that says what the label is about: a part of a compound,
-- an adjective, or a nominal modifier. The hit is the noun phrase.
#guard labels (doc [trapped.take 1]) = [(0, 3, none, "the label \"complexity trap\"")]
#guard labels (doc [[["We we PRON 2 nsubj", "face face VERB 0 root", "the the DET 4 det",
    "paradox paradox NOUN 2 obj", "of of ADP 6 case", "choice choice NOUN 4 nmod",
    ". . PUNCT 2 punct"]]]) = [(2, 6, none, "the label \"paradox of choice\"")]
#guard labels (doc [[["A a DET 3 det", "digital digital ADJ 3 amod", "divide divide NOUN 4 nsubj",
    "grows grow VERB 0 root", ". . PUNCT 4 punct"]]]) =
  [(0, 3, none, "the label \"digital divide\"")]
-- A noun of the class alone is no label, and a verb with the form of such a noun is none.
#guard coinedLabels (doc [[["It it PRON 4 nsubj", "is be AUX 4 cop", "a a DET 4 det",
    "trap trap NOUN 0 root", ". . PUNCT 4 punct"]]]) = []
#guard coinedLabels (doc [[["They they PRON 2 nsubj", "divide divide VERB 0 root",
    "the the DET 5 det", "large large ADJ 5 amod", "group group NOUN 2 obj",
    ". . PUNCT 2 punct"]]]) = []
-- A head that is a declared term is no label, and a paragraph with no parse has no hit.
#guard coinedLabels (doc [[["The the DET 3 det", "quantum quantum NOUN 3 compound",
    "vacuum vacuum NOUN 4 nsubj", "grows grow VERB 0 root", ". . PUNCT 4 punct"]]]) = []
#guard coinedLabels (doc [bare "The complexity trap grows ."]) = []
-- The name of a label has the lemmas of its words with no determiner: the plural is the
-- same label. Without a reading, each of the two is a hit with the reaction of the rule.
#guard labels (doc [trapped]) =
  [(0, 3, none, "the label \"complexity trap\""), (5, 8, none, "the label \"complexity trap\"")]
-- In the view of a reader, a label that recurs is a ban if no unit defines it.
#guard labels ((doc [trapped]).readBy (defining .assert 0 5)) =
  [(0, 3, some .ban, "the label \"complexity trap\" recurs, and no unit defines it"),
   (5, 8, some .ban, "the label \"complexity trap\" recurs, and no unit defines it")]
-- A unit that defines or stipulates, with the head of one of the labels, defines the label.
#guard labels ((doc [trapped]).readBy (defining .define 0 5)) = labels (doc [trapped])
#guard labels ((doc [trapped]).readBy (defining .stipulate 5 10)) = labels (doc [trapped])
-- A unit that defines at other words defines another thing.
#guard (labels ((doc [trapped]).readBy (defining .define 3 5))).map (·.2.2.1) =
  [some .ban, some .ban]
-- A label that is one time in the text has the reaction of the rule for each reader, and so
-- has a label in a second paragraph with no parse.
#guard labels ((doc [trapped.take 1]).readBy (defining .assert 0 5)) = labels (doc [trapped.take 1])
#guard labels ((doc [trapped.take 1, bare "The complexity trap grows ."]).readBy
    (defining .assert 0 5)) = labels (doc [trapped.take 1])
-- A finding of the ban rests on the reading and on the annotation, and the warning of the
-- words is no finding while each reader has the ban.
#guard ((Style.findings [Pack.styT08] (doc [trapped]) [defining .assert 0 5]).map
    fun finding => (finding.severity, finding.readers)) =
  [(.error, ["b1", "s1"]), (.error, ["b1", "s1"])]
#guard ((Style.findings [Pack.styT08] (doc [trapped]) [defining .define 0 5]).map
    fun finding => (finding.severity, finding.readers)) = [(.warn, ["s1"]), (.warn, ["s1"])]
#guard Pack.styT08.needs = [.words, .syntax] && Pack.styT08.reads .reading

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

/-! ## Stacked asides -/

/-- A sentence of `count` words: `The plan, a draft, which we saw, is very ... very old.`
The word `draft` has the relation `aside`, and the word `saw` has the relation `clause`. -/
def asides (count : Nat) (aside : String := "appos") (clause : String := "acl:relcl") :
    List (List String) :=
  let root := count + 3
  [["The the DET 2 det", s!"plan plan NOUN {root} nsubj", ", , PUNCT 5 punct", "a a DET 5 det",
    s!"draft draft NOUN 2 {aside}", ", , PUNCT 9 punct", "which which PRON 9 obj",
    "we we PRON 9 nsubj", s!"saw see VERB 2 {clause}", ", , PUNCT 9 punct",
    s!"is be AUX {root} cop"] ++
   List.replicate (count - 9) s!"very very ADV {root} advmod" ++
   ["old old ADJ 0 root", s!". . PUNCT {root} punct"]]

-- A sentence of 35 words with an apposition and a relative clause: the hit is the sentence.
#guard (stackedAsides (doc [asides 35])).map (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(0, 39, "a sentence of 35 words with a parenthetical and a relative clause")]
#guard spans stackedAsides (doc [asides 34]) = []
-- A word with the relation `parataxis` is a parenthetical too.
#guard (stackedAsides (doc [asides 40 "parataxis"])).map (·.why) =
  ["a sentence of 40 words with a parenthetical and a relative clause"]
-- A long sentence with only one of the two is no hit.
#guard spans stackedAsides (doc [asides 35 "nmod"]) = []
#guard spans stackedAsides (doc [asides 35 "appos" "acl"]) = []
-- The parenthetical and the relative clause are in one sentence.
#guard spans stackedAsides (doc [asides 35 "nmod" ++ asides 35 "appos" "acl"]) = []
#guard spans stackedAsides (doc [asides 9 ++ asides 35]) = [("p01", 13, 52)]

/-! ## Noun stacks -/

/-- `The employee compensation level evaluation is late.` -/
def stack : List (List String) :=
  [["The the DET 5 det", "employee employee NOUN 5 compound",
    "compensation compensation NOUN 5 compound", "level level NOUN 5 compound",
    "evaluation evaluation NOUN 7 nsubj", "is be AUX 7 cop", "late late ADJ 0 root",
    ". . PUNCT 7 punct"]]

-- Four nouns in a row: the hit is the nouns.
#guard (nounStacks (doc [stack])).map (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(1, 5, "4 nouns in a row")]
-- Two nouns in a row, and three words in a row of which one is a proper noun.
#guard spans nounStacks (doc [[["The the DET 3 det", "compensation compensation NOUN 3 compound",
    "level level NOUN 5 nsubj", "is be AUX 5 cop", "low low ADJ 0 root", ". . PUNCT 5 punct"]]]) =
  []
#guard spans nounStacks (doc [[["The the DET 4 det", "Kant Kant PROPN 4 compound",
    "study study NOUN 4 compound", "group group NOUN 5 nsubj", "met meet VERB 0 root",
    ". . PUNCT 5 punct"]]]) = []
-- A noun with the register `technical` is a declared term: it is in no stack, and it ends a
-- row of nouns. A noun with another register is a noun as each other noun.
#guard spans nounStacks (doc [[["The the DET 5 det", "mind mind NOUN 5 compound",
    "supervenience supervenience NOUN 5 compound", "base base NOUN 5 compound",
    "claim claim NOUN 6 nsubj", "failed fail VERB 0 root", ". . PUNCT 6 punct"]]]) = []
#guard spans nounStacks (doc [[["The the DET 5 det",
    "supervenience supervenience NOUN 5 compound", "base base NOUN 5 compound",
    "claim claim NOUN 5 compound", "list list NOUN 6 nsubj", "failed fail VERB 0 root",
    ". . PUNCT 6 punct"]]]) = [("p01", 2, 5)]
-- The lemma of a word can have the register.
#guard spans nounStacks (doc [[["The the DET 4 det", "base base NOUN 4 compound",
    "claim claim NOUN 4 compound", "Superveniences supervenience NOUN 5 nsubj",
    "failed fail VERB 0 root", ". . PUNCT 5 punct"]]]) = []
-- The nouns of a stack are in one sentence.
#guard spans nounStacks (doc [[["Cost cost NOUN 2 compound", "level level NOUN 0 root"],
    ["Evaluation evaluation NOUN 2 nsubj", "follows follow VERB 0 root",
     ". . PUNCT 2 punct"]]]) = []
#guard spans nounStacks (doc [bare "employee compensation level evaluation"]) = []

/-! ## A dash or a colon between two clauses -/

/-- `It was clear — the plan failed.` The dash has the head with the id `head`. -/
def dashed (head : Nat := 7) : List (List String) :=
  [["It it PRON 3 nsubj", "was be AUX 3 cop", "clear clear ADJ 0 root", s!"— — PUNCT {head} punct",
    "the the DET 6 det", "plan plan NOUN 7 nsubj", "failed fail VERB 3 parataxis",
    ". . PUNCT 3 punct"]]

-- A clause, a dash, and a clause with its own subject: the hit is the dash. The dash can
-- have the head of the clause after it or the head of the clause before it as its head.
#guard (dramaticMarks (doc [dashed])).map (fun hit =>
    (hit.span.start, hit.span.stop, hit.why, hit.severity)) =
  [(3, 4, "a complete clause, then a dash, then a clause with its own subject", none)]
#guard spans dramaticMarks (doc [dashed 3]) = [("p01", 3, 4)]
-- A dash with another head is no hit.
#guard spans dramaticMarks (doc [dashed 6]) = []
-- A hit for a colon has a severity of its own.
#guard (dramaticMarks (doc [[["He he PRON 2 nsubj", "had have VERB 0 root", "one one NUM 4 nummod",
    "goal goal NOUN 2 obj", ": : PUNCT 7 punct", "he he PRON 7 nsubj",
    "wanted want VERB 2 parataxis", "more more ADJ 7 obj", ". . PUNCT 2 punct"]]])).map
    (fun hit => (hit.span.start, hit.why, hit.severity)) =
  [(4, "a complete clause, then a colon, then a clause with its own subject", some .warn)]
-- Each form of a dash is a dash.
#guard ["-", "–", "—", "--", "---"].all isDash && !isDash "" && !isDash "a-b" && !isDash ":"
-- A colon before a list, and a pair of dashes with no clause before the first one.
#guard spans dramaticMarks (doc [[["We we PRON 2 nsubj", "need need VERB 0 root",
    "two two NUM 4 nummod", "things thing NOUN 2 obj", ": : PUNCT 6 punct",
    "flour flour NOUN 4 appos", "and and CCONJ 8 cc", "milk milk NOUN 6 conj",
    ". . PUNCT 2 punct"]]]) = []
#guard spans dramaticMarks (doc [[["The the DET 2 det", "plan plan NOUN 8 nsubj",
    "— — PUNCT 5 punct", "a a DET 5 det", "draft draft NOUN 2 appos", "— — PUNCT 5 punct",
    "was be AUX 8 cop", "old old ADJ 0 root", ". . PUNCT 8 punct"]]]) = []
-- The clause after the mark has its subject after the mark: in `The plan — which failed —
-- was old`, the subject of the clause after the second dash is before it.
#guard spans dramaticMarks (doc [[["The the DET 2 det", "plan plan NOUN 8 nsubj",
    "— — PUNCT 5 punct", "which which PRON 5 nsubj", "failed fail VERB 2 acl:relcl",
    "— — PUNCT 5 punct", "was be AUX 8 cop", "old old ADJ 0 root", ". . PUNCT 8 punct"]]]) = []
-- A dash between two numbers has a number as its head: it is no hit, also with a clause on
-- each side of it.
#guard spans dramaticMarks (doc [[["We we PRON 2 nsubj", "read read VERB 0 root",
    "pages page NOUN 2 obj", "3 3 NUM 3 nummod", "– – PUNCT 6 punct", "5 5 NUM 4 nmod",
    "and and CCONJ 9 cc", "she she PRON 9 nsubj", "left leave VERB 2 conj",
    ". . PUNCT 2 punct"]]]) = []
#guard spans dramaticMarks (doc [bare "It was clear — the plan failed"]) = []

/-! ## Clefts -/

/-- `It is clear that the plan failed.` -/
def extraposed : List (List String) :=
  [["It it PRON 3 expl", "is be AUX 3 cop", "clear clear ADJ 0 root", "that that SCONJ 7 mark",
    "the the DET 6 det", "plan plan NOUN 7 nsubj", "failed fail VERB 3 csubj",
    ". . PUNCT 3 punct"]]

/-- `It was the plan that we made.` The word `It` has the relation `it`. -/
def itCleft (it : String := "nsubj") : List (List String) :=
  [[s!"It it PRON 4 {it}", "was be AUX 4 cop", "the the DET 4 det", "plan plan NOUN 0 root",
    "that that PRON 7 obj", "we we PRON 7 nsubj", "made make VERB 4 acl:relcl",
    ". . PUNCT 4 punct"]]

-- The word `it` as an expletive, a copula, and a clause that starts with `that`: the hit is
-- the words from `it` to `that`.
#guard (clefts (doc [extraposed])).map (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(0, 4, "\"it\", a copula and a clause with \"that\"")]
-- With `it` as a subject, the clause is a relative clause.
#guard spans clefts (doc [itCleft]) = [("p01", 0, 5)]
#guard spans clefts (doc [itCleft "expl"]) = [("p01", 0, 5)]
-- `It is so simple that we can go.` The word `it` is a subject, and the clause is no
-- relative clause.
#guard spans clefts (doc [[["It it PRON 4 nsubj", "is be AUX 4 cop", "so so ADV 4 advmod",
    "simple simple ADJ 0 root", "that that SCONJ 8 mark", "we we PRON 8 nsubj",
    "can can AUX 8 aux", "go go VERB 4 advcl", ". . PUNCT 4 punct"]]]) = []
-- A verb that is no copula, and a clause that does not start with `that`.
#guard spans clefts (doc [[["It it PRON 2 expl", "seems seem VERB 0 root", "that that SCONJ 6 mark",
    "the the DET 5 det", "plan plan NOUN 6 nsubj", "failed fail VERB 2 ccomp",
    ". . PUNCT 2 punct"]]]) = []
#guard spans clefts (doc [[["It it PRON 3 expl", "is be AUX 3 cop", "clear clear ADJ 0 root",
    "why why ADV 7 advmod", "the the DET 6 det", "plan plan NOUN 7 nsubj",
    "failed fail VERB 3 csubj", ". . PUNCT 3 punct"]]]) = []

/-- `What we need is a plan.` The clause is the subject, or the word `What` is the subject
and the clause is its relative clause. -/
def whatCleft (free : Bool := false) : List (List String) :=
  [[if free then "What what PRON 6 nsubj" else "What what PRON 3 obj", "we we PRON 3 nsubj",
    if free then "need need VERB 1 acl:relcl" else "need need VERB 6 csubj", "is be AUX 6 cop",
    "a a DET 6 det", "plan plan NOUN 0 root", ". . PUNCT 6 punct"]]

-- A clause that starts with `what` as the subject of a copula: the hit is the subject and
-- the copula.
#guard (clefts (doc [whatCleft])).map (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(0, 4, "a clause with \"what\" as the subject of a copula")]
#guard spans clefts (doc [whatCleft true]) = [("p01", 0, 4)]
-- A form of `be` that is the head of its clause is a copula: `What is clear is that we go.`
#guard spans clefts (doc [[["What what PRON 3 nsubj", "is be AUX 3 cop", "clear clear ADJ 4 csubj",
    "is be AUX 0 root", "that that SCONJ 7 mark", "we we PRON 7 nsubj", "go go VERB 4 ccomp",
    ". . PUNCT 4 punct"]]]) = [("p01", 0, 4)]
-- A question with `what` as its subject has no clause as its subject.
#guard spans clefts (doc [[["What what PRON 4 nsubj", "is be AUX 4 cop", "the the DET 4 det",
    "plan plan NOUN 0 root", "? ? PUNCT 4 punct"]]]) = []
#guard spans clefts (doc [bare "It is clear that the plan failed"]) = []

/-! ## A relative clause with a verb only -/

/-- `The code that people write fails.` -/
def written : List (List String) :=
  [["The the DET 2 det", "code code NOUN 6 nsubj", "that that PRON 5 obj",
    "people people NOUN 5 nsubj", "write write VERB 2 acl:relcl", "fails fail VERB 0 root",
    ". . PUNCT 6 punct"]]

-- The verb of the relative clause has a subject and the gap only: the hit is the clause.
#guard (bareRelatives (doc [written])).map (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(2, 5, "a relative clause whose verb has no object, complement or adverbial")]
-- A clause with no relative pronoun, and a clause whose relative pronoun is its subject.
#guard spans bareRelatives (doc [[["The the DET 2 det", "papers paper NOUN 6 nsubj",
    "people people NOUN 4 nsubj", "cite cite VERB 2 acl:relcl", "are be AUX 6 cop",
    "old old ADJ 0 root", ". . PUNCT 6 punct"]]]) = [("p01", 2, 4)]
#guard spans bareRelatives (doc [[["The the DET 2 det", "plan plan NOUN 6 nsubj",
    "that that PRON 4 nsubj", "failed fail VERB 2 acl:relcl", "was be AUX 6 cop",
    "old old ADJ 0 root", ". . PUNCT 6 punct"]]]) = [("p01", 2, 4)]
-- An adverbial or an object extends the clause.
#guard spans bareRelatives (doc [[["The the DET 2 det", "tools tool NOUN 8 nsubj",
    "we we PRON 4 nsubj", "use use VERB 2 acl:relcl", "every every DET 6 det",
    "day day NOUN 4 obl", "are be AUX 8 cop", "old old ADJ 0 root", ". . PUNCT 8 punct"]]]) = []
#guard spans bareRelatives (doc [[["The the DET 2 det", "people people NOUN 7 nsubj",
    "who who PRON 4 nsubj", "write write VERB 2 acl:relcl", "code code NOUN 4 obj",
    "are be AUX 7 cop", "few few ADJ 0 root", ". . PUNCT 7 punct"]]]) = []
-- A clause after a comma is no restrictive clause. The comma can be a word of the clause or
-- the word before it.
#guard spans bareRelatives (doc [[["The the DET 2 det", "code code NOUN 8 nsubj",
    ", , PUNCT 6 punct", "which which PRON 6 obj", "people people NOUN 6 nsubj",
    "write write VERB 2 acl:relcl", ", , PUNCT 6 punct", "fails fail VERB 0 root",
    ". . PUNCT 8 punct"]]]) = []
#guard spans bareRelatives (doc [[["The the DET 2 det", "code code NOUN 8 nsubj",
    ", , PUNCT 2 punct", "which which PRON 6 obj", "people people NOUN 6 nsubj",
    "write write VERB 2 acl:relcl", ", , PUNCT 2 punct", "fails fail VERB 0 root",
    ". . PUNCT 8 punct"]]]) = []
-- A relative clause whose head is no verb gives a description.
#guard spans bareRelatives (doc [[["The the DET 2 det", "plan plan NOUN 6 nsubj",
    "that that PRON 5 nsubj", "is be AUX 5 cop", "old old ADJ 2 acl:relcl",
    "failed fail VERB 0 root", ". . PUNCT 6 punct"]]]) = []
-- The clause of a cleft, and a clause in a sentence whose root has an expletive.
#guard spans bareRelatives (doc [itCleft]) = [] && spans bareRelatives (doc [itCleft "expl"]) = []
#guard spans bareRelatives (doc [[["There there PRON 2 expl", "are be VERB 0 root",
    "things thing NOUN 2 nsubj", "we we PRON 5 nsubj", "know know VERB 3 acl:relcl",
    ". . PUNCT 2 punct"]]]) = []
#guard spans bareRelatives (doc [bare "The code that people write fails"]) = []

/-! ## A short sentence with a word of significance -/

/-- `The court agreed. This is crucial.` -/
def claim : List (List String) :=
  [["The the DET 2 det", "court court NOUN 3 nsubj", "agreed agree VERB 0 root",
    ". . PUNCT 3 punct"],
   ["This this PRON 3 nsubj", "is be AUX 3 cop", "crucial crucial ADJ 0 root",
    ". . PUNCT 3 punct"]]

-- A sentence of 6 words or fewer with a word of the class `significance`: the hit is the
-- sentence.
#guard (shortClaims (doc [claim])).map (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(4, 8, "a sentence of 3 words with a word of the class significance")]
/-- A sentence of `count` words that ends in `is key.` -/
def keyed (count : Nat) : List (List String) :=
  [["It it PRON 3 nsubj"] ++ List.replicate (count - 3) s!"very very ADV {count} advmod" ++
   [s!"is be AUX {count} cop", s!"key key ADJ 0 root", s!". . PUNCT {count} punct"]]
#guard (keyed 6).map (·.length) = [7] && spans shortClaims (doc [keyed 6]) = [("p01", 0, 7)]
#guard spans shortClaims (doc [keyed 7]) = []
-- A member of the class can match by the lemma of a word.
#guard spans shortClaims (doc [[["The the DET 2 det", "keys key NOUN 3 nsubj",
    "matter matter VERB 0 root", ". . PUNCT 3 punct"]]]) = [("p01", 0, 4)]
-- A short sentence with no such word, words with no end mark, and a paragraph with no parse.
#guard spans shortClaims (doc [[["It it PRON 2 nsubj", "ended end VERB 0 root",
    ". . PUNCT 2 punct"]]]) = []
#guard spans shortClaims (doc [[["A a DET 3 det", "crucial crucial ADJ 3 amod",
    "point point NOUN 0 root"]]]) = []
#guard spans shortClaims (doc [bare "This is crucial ."]) = []

/-- A reading of the reader `b1` with one chain `e1` of a kind, with a mention at some words
of the first paragraph, and with some answers. -/
def reading (kind : Read.ChainKind) (start stop : Nat)
    (answers : List (Oblig.Key × Read.Answer) := []) : Read.Reading :=
  { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text, .words] }
    chains := [{ id := "e1", label := "trust", kind, mentions := [⟨⟨1⟩, ⟨start, stop⟩⟩] }]
    answers }

/-- A short sentence with no word of the class `significance`. -/
def fragile : List (List String) :=
  [["Trust trust NOUN 3 nsubj", "is be AUX 3 cop", "fragile fragile ADJ 0 root",
    ". . PUNCT 3 punct"]]

-- In the view of a reader, a short sentence with an abstract subject is a hit too: the
-- subject of its root is of a chain of the kind `abstract`.
#guard spans shortClaims (doc [fragile]) = []
#guard ((shortClaims ((doc [fragile]).readBy (reading .abstract 0 1))).map
    fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(0, 4, "a sentence of 3 words with an abstract subject")]
-- A subject of another kind, a subject with no chain, and a chain at another word.
#guard shortClaims ((doc [fragile]).readBy (reading .object 0 1)) = []
#guard shortClaims ((doc [fragile]).readBy { reading .abstract 0 1 with chains := [] }) = []
#guard shortClaims ((doc [fragile]).readBy (reading .abstract 2 3)) = []
-- A pronoun whose answer names the chain is of the chain.
#guard spans shortClaims ((doc [[["It it PRON 2 nsubj", "ended end VERB 0 root",
    ". . PUNCT 2 punct"]]]).readBy (reading .abstract 9 10
      [(⟨⟨1⟩, .ref, 0⟩, .given (.reference (.chain "e1")))])) = [("p01", 0, 3)]
-- A sentence with a word of the class keeps the reason of the words: the finding is that of
-- the document alone.
#guard ((shortClaims ((doc [claim]).readBy (reading .abstract 4 5))).map (·.why)) =
  ["a sentence of 3 words with a word of the class significance"]
-- A long sentence with an abstract subject is no hit.
#guard shortClaims ((doc [keyed 7]).readBy (reading .abstract 0 1)) = []

/-! ## A modifier of one class on a noun of another class -/

/-- The pairs of classes of the rule of inflated stakes. -/
def stakes : List (String × String) := [("significance", "vague"), ("scope", "trend")]

/-- `It was a crucial and lasting moment.` -/
def lasting : List (List String) :=
  [["It it PRON 7 nsubj", "was be AUX 7 cop", "a a DET 7 det", "crucial crucial ADJ 7 amod",
    "and and CCONJ 6 cc", "lasting lasting ADJ 4 conj", "moment moment NOUN 0 root",
    ". . PUNCT 7 punct"]]

/-- `It plays a key role.` The word `key` has the part of speech and the relation given. -/
def keyRole (upos : String := "ADJ") (relation : String := "amod") : List (List String) :=
  [["It it PRON 2 nsubj", "plays play VERB 0 root", "a a DET 5 det", s!"key key {upos} 5 {relation}",
    "role role NOUN 2 obj", ". . PUNCT 2 punct"]]

-- A word of the first class directly before the noun that it modifies: the hit is the hit of
-- the words.
#guard (modified stakes (doc [keyRole])).map (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(3, 5, "class significance before class vague")]
#guard modified stakes (doc [keyRole]) == adjacent stakes (doc [keyRole]).plain
-- A part of a compound is a modifier too.
#guard spans (modified stakes) (doc [keyRole "NOUN" "compound"]) = [("p01", 3, 5)]
-- A word of the first class in a modifier of the noun, with words between the two.
#guard (modified stakes (doc [lasting])).map (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(3, 7, "class significance in a modifier of class vague")]
-- The second pair of classes, and a member with a part of speech.
#guard (modified stakes (doc [[["It it PRON 2 nsubj", "follows follow VERB 0 root",
    "a a DET 5 det", "broader broader ADJ 5 amod", "shift shift NOUN 2 obj",
    ". . PUNCT 2 punct"]]])).map (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(3, 5, "class scope before class trend")]
-- With an annotation, the tree decides: a word of the first class directly before a word of
-- the second class is no hit if it is no modifier of that word.
#guard spans (modified stakes) (doc [[["They they PRON 2 nsubj", "made make VERB 0 root",
    "it it PRON 2 obj", "crucial crucial ADJ 2 xcomp", "moment moment NOUN 2 obl",
    "by by ADP 7 case", "moment moment NOUN 5 nmod", ". . PUNCT 2 punct"]]]) = []
#guard spans (adjacent stakes) (doc [bare "They made it crucial moment by moment"]) = [("p01", 3, 5)]
-- A paragraph with no annotation has the hits of the words.
#guard spans (modified stakes) (doc [bare "It plays a key role", lasting]) =
  [("p01", 3, 5), ("p02", 3, 7)]

/-! ## Vague attribution -/

/-- `The plan is widely seen as a model.` With `cited`, a citation is before the full stop. -/
def seenAs (cited : Bool := false) : List (List String) :=
  [["The the DET 2 det", "plan plan NOUN 5 nsubj:pass", "is be AUX 5 aux:pass",
    "widely widely ADV 5 advmod", "seen see VERB 0 root", "as as ADP 8 case", "a a DET 8 det",
    "model model NOUN 5 obl"] ++ (if cited then ["[@smith2020]"] else []) ++
   [". . PUNCT 5 punct"]]

-- A passive clause with no agent whose verb is in the class `attribution`: the hit is the
-- passive auxiliary and the verb.
#guard (vagueAttributions (doc [seenAs])).map (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(2, 5, "a passive of the attribution verb \"seen\" with no agent")]
-- A citation in the sentence is an attribution.
#guard spans vagueAttributions (doc [seenAs true]) = []
-- A phrase of the class `weasel` in a sentence with no citation.
#guard (vagueAttributions (doc [[["Experts expert NOUN 2 nsubj", "say say VERB 0 root",
    "it it PRON 4 nsubj", "works work VERB 2 ccomp", ". . PUNCT 2 punct"]]])).map
    (fun hit => (hit.span.start, hit.span.stop, hit.why)) = [(0, 2, "class weasel")]
#guard spans vagueAttributions (doc [[["Experts expert NOUN 2 nsubj", "say say VERB 0 root",
    "it it PRON 4 nsubj", "works work VERB 2 ccomp", "[@smith2020]", ". . PUNCT 2 punct"]]]) = []
-- The citation of another sentence does not count.
#guard spans vagueAttributions (doc [[["It it PRON 2 nsubj", "works work VERB 0 root",
    "[@smith2020]", ". . PUNCT 2 punct"], ["Experts expert NOUN 2 nsubj", "say say VERB 0 root",
    "so so ADV 2 advmod", ". . PUNCT 2 punct"]]]) = [("p01", 3, 5)]
-- A passive that has the words of a phrase of the class gives one hit: the phrase.
#guard (vagueAttributions (doc [[["It it PRON 4 nsubj:pass", "is be AUX 4 aux:pass",
    "widely widely ADV 4 advmod", "considered consider VERB 0 root", "safe safe ADJ 4 xcomp",
    ". . PUNCT 4 punct"]]])).map (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(2, 4, "class weasel")]
-- A passive with an agent, a passive of another verb, and an active clause.
#guard spans vagueAttributions (doc [[["The the DET 2 det", "plan plan NOUN 4 nsubj:pass",
    "is be AUX 4 aux:pass", "seen see VERB 0 root", "by by ADP 6 case",
    "critics critic NOUN 4 obl:agent", "as as ADP 9 case", "a a DET 9 det",
    "model model NOUN 4 obl", ". . PUNCT 4 punct"]]]) = []
#guard spans vagueAttributions (doc [passives]) = []
#guard spans vagueAttributions (doc [[["We we PRON 2 nsubj", "consider consider VERB 0 root",
    "it it PRON 2 obj", "safe safe ADJ 2 xcomp", ". . PUNCT 2 punct"]]]) = []
#guard spans vagueAttributions (doc [bare "Experts say it works"]) = []

/-! ## A hit that depends on the analysis -/

/-- `The code that people write daily fails.` The word `daily` has the head `fails`, and the
alternative `alt` in the column MISC. -/
def daily (alt : String := "Alt=5:advmod:live") : List (List String) :=
  [["The the DET 2 det", "code code NOUN 7 nsubj", "that that PRON 5 obj",
    "people people NOUN 5 nsubj", "write write VERB 2 acl:relcl", s!"daily daily ADV 7 advmod _ {alt}",
    "fails fail VERB 0 root", ". . PUNCT 7 punct"]]

-- With the head `fails`, the relative clause is bare. With the live alternative, the word
-- `daily` is in the clause, and the clause is no hit: the hit depends on the analysis.
#guard spans bareRelatives (doc [daily]) = [("p01", 2, 5)]
#guard ((Pack.styS18.unstable (doc [daily])).map fun (hit, word) =>
    (hit.span.start, hit.span.stop, word.form)) = [(2, 5, "daily")]
#guard ((Pack.styS18.findings (doc [daily])).map fun finding => (finding.flags, finding.message)) =
  [(["analysis-dependent"],
    "Bare relative clause (a relative clause whose verb has no object, complement or " ++
    "adverbial). The hit is not there with the alternative analysis of \"daily\".")]
-- A remote alternative, and no alternative: the finding has no flag.
#guard ((Pack.styS18.findings (doc [daily "Alt=5:advmod:remote"])).map fun finding =>
    (finding.flags, finding.message)) =
  [([], "Bare relative clause (a relative clause whose verb has no object, complement or " ++
        "adverbial).")]
#guard (Pack.styS18.findings (doc [daily "_"])).map (·.flags) = [[]]
-- An alternative that keeps the hit gives no flag: `The` with the head `fails`.
#guard (Pack.styS18.findings (doc [[["The the DET 2 det _ Alt=6:det:live", "code code NOUN 6 nsubj",
    "that that PRON 5 obj", "people people NOUN 5 nsubj", "write write VERB 2 acl:relcl",
    "fails fail VERB 0 root", ". . PUNCT 6 punct"]]])).map (·.flags) = [[]]
-- The alternatives of two words: the message names the two.
#guard ((Pack.styS18.findings (doc [[["The the DET 2 det", "code code NOUN 8 nsubj",
    "that that PRON 5 obj", "people people NOUN 5 nsubj", "write write VERB 2 acl:relcl",
    "daily daily ADV 8 advmod _ Alt=5:advmod:live", "now now ADV 8 advmod _ Alt=5:advmod:live",
    "fails fail VERB 0 root", ". . PUNCT 8 punct"]]])).map (·.message)) =
  ["Bare relative clause (a relative clause whose verb has no object, complement or " ++
   "adverbial). The hit is not there with the alternative analysis of \"daily\" or \"now\"."]
-- A hit that the rule gives without the annotation too can depend on the analysis: the
-- finding names no reader, and it has the flag.
#guard ((Pack.styT06.findings (doc [[["It it PRON 2 nsubj", "plays play VERB 0 root",
    "a a DET 5 det", "key key ADJ 5 amod _ Alt=2:xcomp:live", "role role NOUN 2 obj",
    ". . PUNCT 2 punct"]]])).map fun finding => (finding.readers, finding.flags)) =
  [([], ["analysis-dependent"])]
-- A rule that does not read the syntax layer has no such hit.
#guard (Pack.styW02.unstable (doc [daily])).isEmpty && (Pack.styS18.unstable (doc [written])).isEmpty
-- A paragraph in a document of two paragraphs: the hit of the other paragraph has no flag.
#guard ((Pack.styS18.findings (doc [written, daily])).map fun finding =>
    (finding.place.map (·.para.toString), finding.flags)) =
  [(some "p01", []), (some "p02", ["analysis-dependent"])]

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
#guard Pack.clarity.rules.map (·.id) =
  ["STY-S10", "STY-S11", "STY-S12", "STY-S13", "STY-S14", "STY-S15", "STY-S16", "STY-S17",
   "STY-S18", "STY-P04", "STY-P05", "STY-P06"]
-- The rule of inflated stakes reads the tree in this build, and the rule of vague
-- attribution needs the syntax layer and the Markdown structure.
#guard Pack.styT06.readsSyntax && Pack.styT06.needs = [.words]
#guard ((Pack.styT06.findings (doc [keyRole, lasting])).map fun finding =>
    (finding.place.map (·.para.toString), finding.readers)) =
  [(some "p01", []), (some "p02", ["s1"])]
#guard Pack.styT07.needs = [.words, .syntax, .markdown] && Pack.styT07.severity == .ban
-- The rule of the short claim is in the pack `tropes`. A reading refines it: the kind of
-- the subject is the kind of a chain.
#guard Pack.styP02.needs = [.words, .syntax] && Pack.styP02.refines = [.reading] &&
  Pack.styP02.severity == .ban && Pack.tropes.rules.any (·.id == "STY-P02")
-- The rule of the dash and the colon is a ban for a dash and a warning for a colon.
#guard Pack.styS16.severity == .ban && Pack.styS14.severity == .warn &&
  Pack.styS15.severity == .warn
#guard (Pack.styS16.findings (doc [dashed])).map (·.severity) = [.error]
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

example : ((stackedAsides small).length, (nounStacks small).length,
    (dramaticMarks small).length) = (0, 0, 0) := by
  decide +kernel

example : ((clefts small).length, (bareRelatives small).length, (shortClaims small).length) =
    (0, 0, 0) := by
  decide +kernel

example : ((modified [("significance", "vague")] small).length,
    (vagueAttributions small).length) = (0, 0) := by
  decide +kernel

example : (Pack.styS18.unstable small).length = 0 := by
  decide +kernel

end BarocoTest.Style.Structural
