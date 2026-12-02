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
                ("person", ["we", "she", "who", "author"]),
                ("copula-verb", ["mark", "represent"]),
                ("copula-substitute", [.phrase ["serves", "as"]]),
                ("plain-ly", ["only", "early"])] }

/-- The document of one paragraph for each list of sentences. A sentence is a list of rows,
and a row has the form, the lemma, the part of speech, the id of the head and the relation
of a word, with a space between each two of them. The words of a paragraph are the forms.
A list with no sentence is a paragraph with no parse: its only "row" is the text. The reader
of each parse is `s1`. -/
def doc (paragraphs : List (List (List String))) : Doc :=
  let line (id : Nat) (columns : String) : String :=
    match columns.splitOn " " with
    | [form, lemma, upos, head, deprel] =>
      "\t".intercalate [toString (id + 1), form, lemma, upos, "_", "_", head, deprel, "_", "_"]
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

/-! ## The rules -/

-- The rule of the adverbs needs the syntax layer, and its budget counts the words of the
-- paragraphs with a parse: 2 hits for each 100 words.
#guard Pack.styW09.needs = [.words, .syntax] && Pack.styW09.budget = some (.rate 2 100)
#guard (doc [adverbs, bare (" ".intercalate (List.replicate 300 "w"))]).parsedWordCount = 12
#guard ((Pack.styW09.findings (doc [adverbs, bare (" ".intercalate (List.replicate 300 "w"))])).map
    fun finding => (finding.place.map (·.span.start), finding.readers)) = [(some 3, ["s1"])]
-- The rules of the refined detectors read the syntax layer in this build.
#guard Pack.styW04.readsSyntax && Pack.styW06.readsSyntax && Pack.styW09.readsSyntax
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

end BarocoTest.Style.Structural
