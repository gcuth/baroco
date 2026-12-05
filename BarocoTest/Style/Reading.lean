import Baroco.Style.Pack

/-!
# Tests for the style rules that a reading refines

A rule that a reading refines reads the document as each reader reads it. The
tests give the answers of a reader to the rules, and they check the findings
of a version with no reading, with one reading and with two readings.
-/

namespace BarocoTest.Style.Reading

open Baroco
open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report
open Baroco.Style

/-- The lexicon of the tests: the class of the rule `STY-T05`, a class of the rule `STY-W02`,
and the triggers of the kind `STANCE` for the members of the first class. -/
def lexicon : Lexicon :=
  { classes := [("obvious", [.form "clearly", .phrase ["of", "course"]]), ("stock", ["robust"])]
    triggers := [{ kind := .stance, forms := ["clearly"] },
                 { kind := .stance, forms := ["of", "course"] }] }

/-- The document of the tests. The question of the first paragraph is before a long sentence
with the word `clearly` at the word 8. The question of the second paragraph is before a short
sentence, and the words `Of course` are at the word 6. -/
def doc : Doc :=
  Doc.of (segment ("Who could doubt it? The claim is clearly true, and it holds in each " ++
    "case that we saw.\n\nIs it so? Yes. Of course it is robust.").toList) lexicon

/-- A unit that the author asserts in the root context. -/
def unit (id : String) (start stop : Nat) (para : Nat := 1) : TextUnit :=
  { id, place := ⟨⟨para⟩, ⟨start, stop⟩⟩, force := .assert, holder := .author, ctx := .root }

/-- A reading with some answers by a reader with a name and an independence. -/
def read (id : String) (answers : List (Key × Answer)) (independence : Independence := .fresh) :
    Reading :=
  { reader := { id, role := .blind, independence, saw := [.text, .words] }
    units := [unit "u1" 0 5, unit "u2" 5 21]
    answers }

/-- The key of the question of a paragraph: each question of the tests starts at the word
0. -/
def question (para : Nat := 1) : Key := ⟨⟨para⟩, .quest, 0⟩

/-- The key of the obligation of the word `clearly`. -/
def clearly : Key := ⟨⟨1⟩, .stance, 8⟩

/-- The answer that takes a question as rhetorical. -/
def rhetorical : Answer := .given (.rhetorical "u1")

/-- The answer that finds no support for a claim. -/
def noSupport : Answer := .given (.support [])

/-- The hits of a detector in a view: the paragraph, the words, the reaction and the
reason. -/
def hits (detect : Doc → List Hit) (view : Doc) :
    List (String × Nat × Nat × Option Style.Severity × String) :=
  (detect view).map fun hit =>
    (hit.para.toString, hit.span.start, hit.span.stop, hit.severity, hit.why)

/-! ## The view of a reader -/

#guard doc.reading.isNone && (doc.readBy (read "b1" [])).reading.any (·.reader.id == "b1")
-- The answer of the reading of a view to an obligation is the body of its answer.
#guard (doc.readBy (read "b1" [(question, rhetorical)])).answerTo question =
  some (.rhetorical "u1")
#guard (doc.readBy (read "b1" [(question, .given (.question none)
    [{ body := .rhetorical "u1", status := .live }])])).answerTo question = some (.question none)
-- A reason for no answer is no body, and a view with no reading has no answer.
#guard (doc.readBy (read "b1" [(question, .na .quoted)])).answerTo question = none
#guard (doc.readBy (read "b1" [])).answerTo question = none
#guard doc.answerTo question = none
-- The document without its annotations keeps the reading of the view.
#guard (doc.readBy (read "b1" [])).plain.reading.isSome

/-! ## STY-S03: a question that a reader takes as rhetorical -/

/-- The reason of the hit of the rule on words. -/
def onWords : String := "a question, then a sentence of at most 8 words"

-- On words, the rule finds the question of the second paragraph only.
#guard hits answered doc = [("p02", 0, 6, none, onWords)]
-- In the view of a reader who takes the first question as rhetorical, this question is a
-- hit too, at its words.
#guard hits answered (doc.readBy (read "b1" [(question, rhetorical)])) =
  [("p01", 0, 5, none, "a rhetorical question"), ("p02", 0, 6, none, onWords)]
-- A question with a hit on words has no second hit.
#guard hits answered (doc.readBy (read "b1" [(question 2, rhetorical)])) =
  [("p02", 0, 6, none, onWords)]
-- No hit: a real question, with or without an answer in the text.
#guard hits answered (doc.readBy (read "b1" [(question, .given (.question none))])) =
  [("p02", 0, 6, none, onWords)]
#guard hits answered (doc.readBy (read "b1" [(question, .given (.question (some "u2")))])) =
  [("p02", 0, 6, none, onWords)]
-- No hit: a reason for no answer, and no answer.
#guard hits answered (doc.readBy (read "b1" [(question, .na .quoted)])) =
  [("p02", 0, 6, none, onWords)]
#guard hits answered (doc.readBy (read "b1" [])) = [("p02", 0, 6, none, onWords)]
-- No hit: the alternative of an answer is not the answer.
#guard hits answered (doc.readBy (read "b1" [(question, .given (.question none)
    [{ body := .rhetorical "u1", status := .live }])])) = [("p02", 0, 6, none, onWords)]
-- No hit: an answer at a word that starts no question is an answer to no obligation.
#guard hits answered (doc.readBy (read "b1" [(⟨⟨1⟩, .quest, 5⟩, rhetorical)])) =
  [("p02", 0, 6, none, onWords)]
-- No hit: a question mark with no word raises no obligation.
#guard hits answered ((Doc.of (segment "?\n\nThe claim holds.".toList) lexicon).readBy
    (read "b1" [(question, rhetorical)])) = []

/-! ## STY-T05: a claim that nothing in the text supports -/

/-- The reason of a hit at a claim with no support. -/
def bare : String := "class obvious, and nothing in the text supports the claim"

-- On words, each member of the class is a hit with the reaction of the rule.
#guard hits (unsupported "obvious") doc =
  [("p01", 8, 9, none, "class obvious"), ("p02", 6, 8, none, "class obvious")]
-- In the view of a reader who finds no support for the claim, the hit is a ban with a reason
-- of its own.
#guard hits (unsupported "obvious") (doc.readBy (read "b1" [(clearly, noSupport)])) =
  [("p01", 8, 9, some .ban, bare), ("p02", 6, 8, none, "class obvious")]
-- A multiword member has its obligation at its first word.
#guard hits (unsupported "obvious") (doc.readBy (read "b1" [(⟨⟨2⟩, .stance, 6⟩, noSupport)])) =
  [("p01", 8, 9, none, "class obvious"), ("p02", 6, 8, some .ban, bare)]
-- The hit keeps the reaction of the rule: a unit supports the claim.
#guard hits (unsupported "obvious")
    (doc.readBy (read "b1" [(clearly, .given (.support ["u2"]))])) =
  hits (unsupported "obvious") doc
-- The hit keeps the reaction of the rule: a reason for no answer, no answer, an alternative
-- with no support, and an answer at another word.
#guard hits (unsupported "obvious") (doc.readBy (read "b1" [(clearly, .na .otherSense)])) =
  hits (unsupported "obvious") doc
#guard hits (unsupported "obvious") (doc.readBy (read "b1" [])) =
  hits (unsupported "obvious") doc
#guard hits (unsupported "obvious") (doc.readBy (read "b1" [(clearly, .given (.support ["u2"])
    [{ body := .support [], status := .live }])])) = hits (unsupported "obvious") doc
#guard hits (unsupported "obvious") (doc.readBy (read "b1" [(⟨⟨1⟩, .stance, 9⟩, noSupport)])) =
  hits (unsupported "obvious") doc
-- A class with no member in the text has no hit.
#guard hits (unsupported "stance") (doc.readBy (read "b1" [(clearly, noSupport)])) = []

/-! ## STY-S01: a denial with a correction -/

/-- A lexicon with a negation and two correction forms of the kind `NEGC`. -/
def denying : Lexicon :=
  { classes := []
    triggers := [{ kind := .negc, forms := ["not"] },
                 { kind := .negc, forms := ["but"], correction := true },
                 { kind := .negc, forms := ["rather"], correction := true }] }

/-- A document with three denials before a correction form: one in the first paragraph, at
the words 2 to 6, and two in the second paragraph, at the words 3 to 7 and 16 to 19. The
last one is `not only ... but also`: the words correct no denial. -/
def denial : Doc :=
  Doc.of (segment ("It is not a bug, but a feature. Critics say that the plan is a risk.\n\n" ++
    "The plan is not a risk. Rather, it is a chance. It is not only fast but also " ++
    "safe.").toList) denying

/-- The key of the obligation of a denial. -/
def denied (para word : Nat) : Key := ⟨⟨para⟩, .negc, word⟩

/-- A reading of the document of the denials, with some answers. -/
def denier (answers : List (Key × Answer)) (id : String := "b1") : Reading :=
  { reader := { id, role := .blind, independence := .fresh, saw := [.text, .words] }
    units := [unit "u1" 0 10, unit "u2" 10 19], answers }

-- The places of the rule are the obligations of the kind `NEGC`.
#guard ((gen denial).obligations.filter (·.kind == .negc)).map
    (fun found => (found.para.toString, found.span.start, found.span.stop)) =
  [("p01", 2, 7), ("p02", 3, 8), ("p02", 16, 20)]
-- A document with no reading has no hit: the rule needs the answer of a reader.
#guard denials denial = []
#guard denials (denial.readBy (denier [])) = []
-- No unit of the text puts the denied claim forward: a ban. A unit puts it forward: a hit
-- with the reaction of the rule.
#guard hits denials (denial.readBy (denier [(denied 1 2, .given (.denial none)),
    (denied 2 3, .given (.denial (some "u2")))])) =
  [("p01", 2, 7, some .ban, "nobody puts the denied claim forward"),
   ("p02", 3, 8, none, "a unit of the text puts the denied claim forward")]
-- The reader says that the words correct no denial, or that they are quoted: no hit.
#guard denials (denial.readBy (denier [(denied 2 16, .na .otherSense),
    (denied 1 2, .na .quoted)])) = []
-- An answer at a word that starts no obligation of the kind is no hit.
#guard denials (denial.readBy (denier [(denied 1 3, .given (.denial none))])) = []
-- An alternative of an answer does not change the hit.
#guard hits denials (denial.readBy (denier [(denied 1 2, .given (.denial (some "u2"))
    [{ body := .denial none, status := .live }])])) =
  [("p01", 2, 7, none, "a unit of the text puts the denied claim forward")]

/-! ## STY-S08: a range without a scale -/

/-- A lexicon with the start form and the end form of the kind `RANGE`. -/
def ranging : Lexicon :=
  { classes := []
    triggers := [{ kind := .range, forms := ["from"] },
                 { kind := .range, forms := ["to"], closing := true }] }

/-- A document with three places of the kind `RANGE` in its first paragraph, at the words 6
to 8, 13 to 15 and 18 to 22. The last one gives no range. -/
def ranged : Doc :=
  Doc.of (segment ("The tool helps a firm, from startups to banks. It grew from 1990 to " ++
    "2000. From here we go to the gain.").toList) ranging

/-- The key of the obligation of a range of the first paragraph. -/
def range (word : Nat) : Key := ⟨⟨1⟩, .range, word⟩

/-- A reading of the document of the ranges, with some answers. -/
def ranger (answers : List (Key × Answer)) : Reading :=
  { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text, .words] }
    units := [unit "u1" 0 11], answers }

-- The places of the rule are the obligations of the kind `RANGE`.
#guard ((gen ranged).obligations.filter (·.kind == .range)).map
    (fun found => (found.span.start, found.span.stop)) = [(6, 9), (13, 16), (18, 23)]
-- A document with no reading has no hit: the rule needs the answer of a reader.
#guard scalelessRanges ranged = [] && scalelessRanges (ranged.readBy (ranger [])) = []
-- The reader finds no scale that joins the two ends: a hit at the words from the start form
-- to the end form.
#guard hits scalelessRanges (ranged.readBy (ranger [(range 6, .given (.range none))])) =
  [("p01", 6, 9, none, "no scale joins the two ends of the range")]
-- A range with a scale, and a place that gives no range for the reader, are no hits.
#guard scalelessRanges (ranged.readBy (ranger [(range 13, .given (.range (some "time"))),
    (range 18, .na .otherSense)])) = []
-- An alternative of an answer does not change the hit, and an answer at a word that starts
-- no obligation of the kind is no hit.
#guard scalelessRanges (ranged.readBy (ranger [(range 13, .given (.range (some "time"))
    [{ body := .range none, status := .live }])])) = []
#guard scalelessRanges (ranged.readBy (ranger [(range 7, .given (.range none))])) = []
-- The obligations of a kind that a reading answers, each with its answer.
#guard (answersOf (ranged.readBy (ranger [(range 6, .given (.range none)),
    (range 18, .na .otherSense)])) .range).map (fun (found, body) => (found.span.start, body)) =
  [(6, .range none)]
#guard answersOf ranged .range = []

/-! ## STY-P04, STY-P05 and STY-P06: what joins the sentences of a paragraph -/

/-- A lexicon with two pronouns and a connective. -/
def joining : Lexicon :=
  { classes := []
    triggers := [{ kind := .ref, forms := ["it"] }, { kind := .ref, forms := ["that"] },
                 { kind := .conn, forms := ["however"], types := [.contrast] }] }

/-- A document of two paragraphs. The first one has four sentences, at the words 0 to 4, 5
to 10, 11 to 14 and 15 to 18. The second one has two sentences, at the words 0 to 3 and 4 to
10, and its second sentence starts with the connective `However`. -/
def joined : Doc :=
  Doc.of (segment ("Kant wrote a book. The book has three parts. It is long. That is all.\n\n" ++
    "Kant liked walks. However, the weather was bad.").toList) joining

/-- The document of the tests with a lexicon in which the form `that` is narrow: the form
raises an obligation only where a syntax annotation gives its word the part of speech of a
pronoun. -/
def narrowed : Doc :=
  { joined with
    lexicon := { joining with
      triggers := joining.triggers.map fun trigger =>
        if trigger.forms == ["that"] then { trigger with narrow := [.pron] } else trigger } }

/-- The document of the tests with a lexicon that does not have the form `that`. -/
def unasked : Doc :=
  { joined with
    lexicon := { joining with
      triggers := joining.triggers.filter (·.forms != ["that"]) } }

/-- A sentence of the document of the tests, as a place. -/
def sentence (start stop : Nat) (para : Nat := 1) : Place := ⟨⟨para⟩, ⟨start, stop⟩⟩

/-- A chain of the reading of the tests. -/
def chain (id : String) (mentions : List Place) : Chain :=
  { id, label := id, kind := .other, mentions }

/-- The key of the obligation of the word `It`, of the word `That` and of the connective. -/
def itKey : Key := ⟨⟨1⟩, .ref, 11⟩
/-- The key of the obligation of the word `That`. -/
def thatKey : Key := ⟨⟨1⟩, .ref, 15⟩
/-- The key of the obligation of the connective `However`. -/
def howeverKey : Key := ⟨⟨2⟩, .conn, 4⟩

/-- The reading of the tests. The chain `e1` is Kant, and the chain `e2` is the book: the
word `It` refers to it. The word `That` points at the third sentence. Each sentence has a
unit, and each unit expresses a proposition of its own: the last sentence of the first
paragraph says again what its first sentence says. The reader takes the connective as a
contrast between the two sentences of the second paragraph. -/
def joiner : Reading :=
  { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text, .words] }
    chains := [chain "e1" [sentence 0 1, sentence 0 1 2], chain "e2" [sentence 2 4, sentence 5 7]]
    units := [{ unit "u1" 0 5 with props := ["P1"] }, { unit "u2" 5 11 with props := ["P2"] },
              { unit "u3" 11 15 with props := ["P3"] }, { unit "u4" 15 19 with props := ["P1"] },
              { unit "u5" 0 4 2 with props := ["P4"] }, { unit "u6" 4 11 2 with props := ["P5"] }]
    answers := [(itKey, .given (.reference (.chain "e2"))),
                (thatKey, .given (.reference (.discourse (sentence 11 15)))),
                (howeverKey, .given (.relation .contrast [.unit "u5"] (.unit "u6")))]
    map := { props := ["P1", "P2", "P3", "P4", "P5"].map fun id => { id, gloss := id } } }

/-- The reading of the tests with another answer to the obligation of a key, or with no
answer to it. -/
def answering (key : Key) (answer : Option Answer) (reading : Reading := joiner) : Reading :=
  { reading with
    answers := reading.answers.filter (·.1 != key) ++ (answer.map (key, ·)).toList }

/-- The reading of the tests with other propositions for a unit. -/
def saying (id : String) (props : List String) (reading : Reading := joiner) : Reading :=
  { reading with
    units := reading.units.map fun item => if item.id == id then { item with props } else item }

/-- The paragraph and the words of each hit of a detector in a view. -/
def places (detect : Doc → List Hit) (view : Doc) : List (String × Nat × Nat) :=
  (detect view).map fun hit => (hit.para.toString, hit.span.start, hit.span.stop)

-- The obligations of the document: a unit for each sentence, the two pronouns and the
-- connective. The reading of the tests answers each of them.
#guard ((gen joined).obligations.filter (·.kind != .unit)).map (·.key) =
  [itKey, thatKey, howeverKey]
#guard (gen joined).obligations.all (stateOf joiner · == .answered)

-- The chains of a sentence: those with a mention that has a word of it, and those that the
-- answers to the references at its words name.
#guard chainsIn joiner (sentence 0 5) = ["e1", "e2"] && chainsIn joiner (sentence 5 11) = ["e2"]
#guard chainsIn joiner (sentence 11 15) = ["e2"] && chainsIn joiner (sentence 15 19) = []
#guard chainsIn joiner (sentence 0 4 2) = ["e1"] && chainsIn joiner (sentence 4 11 2) = []

-- Two sentences have a link if a chain has a mention in each of them.
#guard linked joiner [] (sentence 0 5) (sentence 5 11)
#guard linked joiner [] (sentence 0 5) (sentence 0 4 2)
-- An answer joins the sentence of its obligation to the words that it names: the word
-- `That` points at the third sentence. Without this answer, the two have no link.
#guard linked joiner [] (sentence 11 15) (sentence 15 19)
#guard !linked joiner [thatKey] (sentence 11 15) (sentence 15 19)
#guard !linked joiner [] (sentence 5 11) (sentence 15 19)
-- A connective joins the sentences of the units that its answer names.
#guard linked joiner [] (sentence 0 4 2) (sentence 4 11 2)
#guard !linked joiner [howeverKey] (sentence 0 4 2) (sentence 4 11 2)
#guard linked (answering howeverKey (some (.given (.inference ["u5"] "u6" .defeasible))))
    [] (sentence 0 4 2) (sentence 4 11 2)
-- An answer that names no unit and no words joins nothing.
#guard !linked (answering howeverKey (some (.given .unrelated))) [] (sentence 0 4 2)
    (sentence 4 11 2)

-- STY-P04. The last sentence of a paragraph of three sentences or more says again what an
-- earlier unit says, and no chain has its first mention there: the hit is the sentence. A
-- paragraph of two sentences has no hit.
#guard hits emptyClosings (joined.readBy joiner) =
  [("p01", 15, 19, none,
    "the last sentence of the paragraph introduces no chain and no proposition")]
-- A proposition that no earlier unit expresses is new. A unit of a later paragraph is not
-- earlier.
#guard emptyClosings (joined.readBy (saying "u4" ["P6"])) = []
#guard emptyClosings (joined.readBy (saying "u4" ["P1", "P5"])) = []
-- A chain with its first mention in the sentence is new. A chain with an earlier mention is
-- not, and a mention of a later paragraph is not earlier.
#guard emptyClosings (joined.readBy { joiner with
    chains := joiner.chains ++ [chain "e3" [sentence 17 18, sentence 2 3 2]] }) = []
#guard places emptyClosings (joined.readBy { joiner with
    chains := joiner.chains ++ [chain "e3" [sentence 17 18, sentence 8 10]] }) =
  [("p01", 15, 19)]
-- A sentence whose units express no proposition is no hit: the reading does not say what
-- the sentence adds.
#guard emptyClosings (joined.readBy (saying "u4" [])) = []
-- A sentence with an obligation that has no answer is no hit.
#guard emptyClosings (joined.readBy (answering thatKey none)) = []
#guard places emptyClosings (joined.readBy (answering thatKey (some (.na .otherSense)))) =
  [("p01", 15, 19)]
-- A document with no reading has no hit.
#guard emptyClosings joined = []

-- A narrow form raises no obligation in a paragraph with no syntax annotation, so a reader
-- gets no question about it. The sentence of such a place is not read: the word `That` could
-- point at the sentence before it. Without the form in the lexicon, the sentence is a hit.
#guard (gen narrowed).silent.map (fun place => (place.span.start, place.trigger)) = [(15, "that")]
#guard emptyClosings (narrowed.readBy (answering thatKey none)) = []
#guard unconnected (narrowed.readBy (answering thatKey none)) = []
#guard places emptyClosings (unasked.readBy (answering thatKey none)) = [("p01", 15, 19)]
#guard places unconnected (unasked.readBy (answering thatKey none)) = [("p01", 15, 19)]

-- STY-P05. Each two sentences in a row have a link in the reading of the tests.
#guard unconnected (joined.readBy joiner) = []
-- The word `That` refers to nothing for the reader: the last sentence of the first paragraph
-- has no link to the sentence before it. The hit is the second sentence of the two.
#guard hits unconnected (joined.readBy (answering thatKey (some (.given (.reference .generic))))) =
  [("p01", 15, 19, none,
    "no chain and no answer of the reader joins the sentence to the sentence before it")]
-- The connective signals no relation for the reader: the two sentences of the second
-- paragraph have no link.
#guard places unconnected (joined.readBy (answering howeverKey (some (.given .unrelated)))) =
  [("p02", 4, 11)]
-- The word `It` refers to nothing for the reader: the third sentence has no chain. The word
-- `That` joins the last sentence to it.
#guard places unconnected (joined.readBy (answering itKey (some (.given (.reference .expletive))))) =
  [("p01", 11, 15)]
-- A mention of a chain of the sentence before it joins the last sentence.
#guard unconnected (joined.readBy { answering thatKey (some (.given (.reference .generic))) with
    chains := [chain "e1" [sentence 0 1, sentence 0 1 2],
               chain "e2" [sentence 2 4, sentence 5 7, sentence 16 17]] }) = []
-- An obligation with no answer says nothing about a link: its sentence is not read, so the
-- sentence is in no hit.
#guard unconnected (joined.readBy (answering howeverKey none)) = []
#guard unconnected (joined.readBy (answering itKey none
    (answering thatKey (some (.given (.reference .generic)))))) = []
#guard unconnected (joined.readBy { answering thatKey (some (.given (.reference .generic))) with
    units := joiner.units.filter (·.id != "u4") }) = []
-- The rule reads a reading with chains.
#guard unconnected joined = []
#guard unconnected (joined.readBy { answering thatKey (some (.given (.reference .generic))) with
    chains := [] }) = []

-- STY-P06. The reader takes the connective as a contrast between two sentences that have no
-- other link: the hit is the connective.
#guard hits emptyContrasts (joined.readBy joiner) =
  [("p02", 4, 5, none,
    "no chain and no other answer of the reader joins the sentences of the two sides")]
-- A chain with a mention in each of the two sentences joins them, and so does another
-- answer with an end in each.
#guard emptyContrasts (joined.readBy { joiner with
    chains := joiner.chains ++ [chain "e3" [sentence 2 3 2, sentence 7 8 2]] }) = []
#guard emptyContrasts (joined.readBy (answering ⟨⟨2⟩, .ref, 6⟩
    (some (.given (.reference (.discourse (sentence 0 3 2))))))) = []
-- A contrast between words of one sentence, another relation, and a connective with no
-- answer are no hits.
#guard emptyContrasts (joined.readBy (answering howeverKey (some (.given
    (.relation .contrast [.words (sentence 6 8 2)] (.words (sentence 8 10 2))))))) = []
#guard emptyContrasts (joined.readBy (answering howeverKey (some (.given
    (.relation .concession [.unit "u5"] (.unit "u6")))))) = []
#guard emptyContrasts (joined.readBy (answering howeverKey none)) = []
-- A side in another paragraph is a side in another sentence.
#guard places emptyContrasts (joined.readBy (answering howeverKey (some (.given
    (.relation .contrast [.unit "u3"] (.unit "u6")))))) = [("p02", 4, 5)]
-- A side can be some words. A sentence of a side with an obligation that has no answer is
-- not read, so the connective is no hit.
#guard places emptyContrasts (joined.readBy (answering howeverKey (some (.given
    (.relation .contrast [.words (sentence 0 3 2)] (.unit "u6")))))) = [("p02", 4, 5)]
#guard emptyContrasts (joined.readBy { answering howeverKey (some (.given
    (.relation .contrast [.words (sentence 0 3 2)] (.unit "u6")))) with
    units := joiner.units.filter (·.id != "u5") }) = []
-- The rule reads a reading with chains.
#guard emptyContrasts joined = [] && emptyContrasts (joined.readBy { joiner with chains := [] }) = []

/-! ## Quotations with no source -/

/-- A document with two quotations in its first paragraph, at the words 3 to 4 and 11 to
12, and a block quotation as its second paragraph. -/
def quoting : Doc :=
  Doc.of (segment ("Smith says \"it holds\", and others say \"it fails\".\n\n" ++
    "> The tool reads each draft.").toList) { classes := [] }

/-- The key of the obligation of a quotation. -/
def quotation (word : Nat) (para : Nat := 1) : Key := ⟨⟨para⟩, .quote, word⟩

/-- A reading of the document of the quotations, with some answers. -/
def quoter (answers : List (Key × Answer)) : Reading :=
  { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text, .words] }
    units := [unit "u1" 0 15], answers }

-- The places of the rule are the obligations of the kind `QUOTE`.
#guard ((gen quoting).obligations.filter (·.kind == .quote)).map
    (fun found => (found.para.toString, found.span.start, found.span.stop)) =
  [("p01", 3, 5), ("p01", 11, 13), ("p02", 0, 6)]
-- A document with no reading has no hit: the rule needs the answer of a reader.
#guard sourcelessQuotations quoting = [] &&
  sourcelessQuotations (quoting.readBy (quoter [])) = []
-- The reader finds no source for the quoted words: a hit at these words.
#guard hits sourcelessQuotations (quoting.readBy (quoter
    [(quotation 3, .given (.quoted (some "smith2020"))), (quotation 11, .given (.quoted none)),
     (quotation 0 2, .given (.quoted none))])) =
  [("p01", 11, 13, none, "the text names no source for the quoted words"),
   ("p02", 0, 6, none, "the text names no source for the quoted words")]
-- Marks that quote the words of no speaker are no hit, and an alternative of an answer does
-- not change the hit.
#guard sourcelessQuotations (quoting.readBy (quoter [(quotation 3, .na .otherSense),
    (quotation 11, .given (.quoted (some "lee2019")) [{ body := .quoted none, status := .live }])])) =
  []
-- The rule of the pack is a ban, it reads quotations, and it needs a reading.
#guard (Pack.styQ01.severity, Pack.styQ01.inQuotations, Pack.styQ01.needs) =
  (.ban, true, [.markdown, .reading])
#guard (Pack.styQ01.hits (quoting.readBy (quoter [(quotation 11, .given (.quoted none))]))).map
    (fun hit => (hit.span.start, hit.span.stop)) = [(11, 13)]

/-! ## The rules of the build that read a reading -/

#guard (Style.rules.filter (·.readsReading)).map (·.id) =
  ["STY-S01", "STY-S03", "STY-S08", "STY-P02", "STY-T05", "STY-T08", "STY-C03", "STY-C04",
   "STY-C05", "STY-C06", "STY-S12", "STY-P04", "STY-P05", "STY-P06", "STY-E01", "STY-E04",
   "STY-Q01"]
-- A reading refines a rule, or the rule needs one: such a rule does not run in a version
-- with no reading.
#guard ((Style.rules.filter (·.readsReading)).filter (·.needs.contains .reading)).map (·.id) =
  ["STY-S01", "STY-S08", "STY-C03", "STY-C04", "STY-C05", "STY-C06", "STY-S12", "STY-P04",
   "STY-P05", "STY-P06", "STY-Q01"]
#guard ((Style.rules.filter (·.readsReading)).filter (·.refines.contains .reading)).map (·.id) =
  ["STY-S03", "STY-P02", "STY-T05", "STY-T08", "STY-E01", "STY-E04"]
#guard Pack.styS03.reads .syntax && Pack.styS03.reads .reading && !Pack.styT05.reads .syntax
#guard !Pack.styW02.readsReading && !Pack.styW02.reads .reading

/-! ## The findings of a version with readings -/

/-- The rules of the tests: the two rules that read a reading, and a rule that does not. -/
def rules : List Rule := [Pack.styS03, Pack.styT05, Pack.styW02]

/-- What the tests read of a finding: its check with its paragraph and its first word, its
severity, its readers and its flags. A finding about the document as a whole has its check
only. -/
def shown (finding : Finding) : String × Report.Severity × List String × List String :=
  let place := match finding.place with
    | some found => s!" {found.para} {found.span.start}"
    | none => ""
  (finding.check ++ place, finding.severity, finding.readers, finding.flags)

/-- The findings of some rules in a version with some readings, as the tests read them. -/
def found (readings : List Reading) (rules : List Rule := rules) (view : Doc := doc) :
    List (String × Report.Severity × List String × List String) :=
  (findings rules view readings).map shown

/-- The findings of the rules on words. -/
def plain : List (String × Report.Severity × List String × List String) :=
  [("STY-T05 p01 8", .warn, [], []),
   ("STY-S03 p02 0", .error, [], []),
   ("STY-T05 p02 6", .warn, [], []),
   ("STY-W02 p02 10", .error, [], [])]

/-- The answers of a reader who takes the first question as rhetorical, and who finds no
support for the claim with the word `clearly`. -/
def strict : List (Key × Answer) := [(question, rhetorical), (clearly, noSupport)]

/-- The answers of a reader who takes the first question as a real question, and who finds a
unit that supports the claim. -/
def lenient : List (Key × Answer) :=
  [(question, .given (.question none)), (clearly, .given (.support ["u2"]))]

-- With no reading, the findings are those of the rules on words.
#guard found [] = plain
#guard found [] = (findings rules doc).map shown
-- A reading that changes no hit changes no finding.
#guard found [read "b1" lenient] = plain
#guard found [read "b1" []] = plain

-- A finding that the rule gives only with the reading names the reader. The warning at the
-- word `clearly` is no finding: in the view of each reader, the hit is a ban.
#guard found [read "b1" strict] =
  [("STY-S03 p01 0", .error, ["b1"], []),
   ("STY-T05 p01 8", .error, ["b1"], []),
   ("STY-S03 p02 0", .error, [], []),
   ("STY-T05 p02 6", .warn, [], []),
   ("STY-W02 p02 10", .error, [], [])]
-- The message and the evidence of such a finding give the reason of the hit.
#guard ((findings rules doc [read "b1" strict]).filter (·.readers == ["b1"])).map
    (fun finding => (finding.message, finding.evidence)) =
  [("Question answered at once (a rhetorical question).",
    [("rule", .text "Question answered at once"), ("why", .text "a rhetorical question")]),
   ("Asserted obviousness (class obvious, and nothing in the text supports the claim).",
    [("rule", .text "Asserted obviousness"), ("why", .text bare)])]

-- Two fresh readers give the same finding: each has its finding, and the two findings are
-- corroborated.
#guard found [read "b1" strict, read "b2" strict] =
  [("STY-S03 p01 0", .error, ["b1"], ["corroborated"]),
   ("STY-S03 p01 0", .error, ["b2"], ["corroborated"]),
   ("STY-T05 p01 8", .error, ["b1"], ["corroborated"]),
   ("STY-T05 p01 8", .error, ["b2"], ["corroborated"]),
   ("STY-S03 p02 0", .error, [], []),
   ("STY-T05 p02 6", .warn, [], []),
   ("STY-W02 p02 10", .error, [], [])]
-- The readers do not agree: the warning is a finding, because one reader keeps the hit of
-- the words, and the ban is the finding of the other reader. The warning is first.
#guard found [read "b1" strict, read "b2" lenient] =
  [("STY-S03 p01 0", .error, ["b1"], []),
   ("STY-T05 p01 8", .warn, [], []),
   ("STY-T05 p01 8", .error, ["b1"], []),
   ("STY-S03 p02 0", .error, [], []),
   ("STY-T05 p02 6", .warn, [], []),
   ("STY-W02 p02 10", .error, [], [])]
#guard found [read "b1" lenient, read "b2" strict] =
  [("STY-S03 p01 0", .error, ["b2"], []),
   ("STY-T05 p01 8", .warn, [], []),
   ("STY-T05 p01 8", .error, ["b2"], []),
   ("STY-S03 p02 0", .error, [], []),
   ("STY-T05 p02 6", .warn, [], []),
   ("STY-W02 p02 10", .error, [], [])]
-- A finding that rests only on a reading of the drafting session is not independent, and it
-- corroborates nothing.
#guard (found [read "a1" strict .shared, read "b1" strict]).take 4 =
  [("STY-S03 p01 0", .error, ["a1"], ["not-independent"]),
   ("STY-S03 p01 0", .error, ["b1"], []),
   ("STY-T05 p01 8", .error, ["a1"], ["not-independent"]),
   ("STY-T05 p01 8", .error, ["b1"], [])]

-- A rule that reads no reading has the findings of the document alone.
#guard found [read "b1" strict] [Pack.styW02] = [("STY-W02 p02 10", .error, [], [])]
-- The source waives a rule for a block: the hit of a reading in the block is no finding.
#guard found [read "b1" strict] rules (doc.waiving [("STY-S03", ⟨1⟩), ("STY-T05", ⟨1⟩)]) =
  plain.drop 1
-- A severity of the owner is the severity of each finding of the rule.
#guard (found [read "b1" strict]
    (configure rules [("STY-T05", { severity := some .note })])).filter
    (·.1.startsWith "STY-T05") =
  [("STY-T05 p01 8", .note, ["b1"], []), ("STY-T05 p02 6", .note, [], [])]
-- A rule does not read the words of a block quotation: a question there is no hit.
#guard found [read "b1" [(question, rhetorical)]] [Pack.styS03]
    (Doc.of (segment "> Who could doubt it?\n\nThe claim holds.".toList) lexicon) = []

/-! ## The readers of a finding that rests on two layers -/

/-- A rule for the tests of the framework. In the view of a reader, it gives a hit at the first
word of each paragraph with a syntax annotation in force, and a finding about the document as
a whole. Its budget permits no hit of a document with no reading. -/
def toy : Rule :=
  { id := "STY-X01", title := "Toy", needs := [.words], refines := [.syntax, .reading]
    built := [.syntax, .reading], severity := .warn, repairs := []
    detect := fun doc =>
      if doc.reading.isNone then [] else
        doc.paras.filterMap fun para =>
          para.parse.map fun _ => { para := para.block.id, span := ⟨0, 1⟩, why := "two layers" }
    detectWhole := fun doc => if doc.reading.isSome then ["a reading"] else [] }

/-- The document of the tests with a syntax annotation of the first paragraph by a reader. -/
def parsed (reader : String) : Doc :=
  Doc.of doc.blocks lexicon [(⟨1⟩, { reader, rows := [] })]

-- A finding that rests on a reading and on a syntax annotation names the reader of the
-- reading and then the reader of the annotation. A finding about the document as a whole
-- that rests on a reading names its reader.
#guard found [read "b1" []] [toy] (parsed "s1") =
  [("STY-X01 p01 0", .warn, ["b1", "s1"], []), ("STY-X01", .warn, ["b1"], [])]
-- One reader gave the two layers: the finding names the reader one time.
#guard found [read "a1" [] .shared] [toy] (parsed "a1") =
  [("STY-X01 p01 0", .warn, ["a1"], ["not-independent"]),
   ("STY-X01", .warn, ["a1"], ["not-independent"])]
-- With no reading, the rule has no finding.
#guard found [] [toy] (parsed "s1") = []

/-- A rule with a budget of one hit: a hit at the word 3 of the first paragraph, and in the
view of a reader a hit at its word 0 too. -/
def counted : Rule :=
  { id := "STY-X02", title := "Counted", needs := [.words], refines := [.reading]
    built := [.reading], severity := .warn, repairs := [], budget := some (.count 1)
    detect := fun doc =>
      [{ para := ⟨1⟩, span := ⟨3, 4⟩, why := "words" }] ++
      (if doc.reading.isSome then [{ para := ⟨1⟩, span := ⟨0, 1⟩, why := "reading" }] else []) }

-- The hit of the words is in the budget of the document alone. In the view of a reader, the
-- hit of the reading takes the place in the budget, so the hit of the words is a finding: it
-- names the reader, because the rule does not give this finding without the reading.
#guard found [] [counted] = []
#guard found [read "b1" [], read "b2" []] [counted] =
  [("STY-X02 p01 3", .warn, ["b1"], ["corroborated"]),
   ("STY-X02 p01 3", .warn, ["b2"], ["corroborated"])]

/-! ## The hits that a rule finds in a version -/

#guard (Pack.styS03.foundWith doc []).map (·.para.toString) = ["p02"]
-- The hits in the view of each reader, each one time.
#guard (Pack.styS03.foundWith doc [read "b1" strict, read "b2" strict]).map (·.para.toString) =
  ["p01", "p02"]
-- A rule that reads no reading has the hits of the document alone.
#guard (Pack.styW02.foundWith doc [read "b1" strict]).map (·.para.toString) = ["p02"]

/-! ## The same finding -/

/-- A finding of the tests. -/
def finding : Finding :=
  { check := "STY-T05", severity := .warn, place := some ⟨⟨1⟩, ⟨8, 9⟩⟩, message := "One."
    evidence := [("why", .text "class obvious")], readers := ["b1"] }

-- The message, the severity, the repairs and the flags are no part of what makes a finding
-- the same finding: the key of a finding does not have them.
#guard finding.isSame { finding with message := "Two.", severity := .error, repairs := ["Do."],
                                     flags := ["corroborated"] }
#guard !finding.isSame { finding with check := "STY-S03" }
#guard !finding.isSame { finding with place := none }
#guard !finding.isSame { finding with readers := ["b2"] }
#guard !finding.isSame { finding with evidence := [] }

/-! ## The findings of a rule that needs a reading -/

-- A finding of the rule rests on the reading: it names the reader. Two readers have a
-- finding each, and two fresh readers with one finding corroborate each other.
#guard (findings [Pack.styS01] denial).map shown = []
#guard (findings [Pack.styS01] denial [denier [(denied 1 2, .given (.denial none))]]).map shown =
  [("STY-S01 p01 2", Report.Severity.error, ["b1"], [])]
#guard (findings [Pack.styS01] denial
    [denier [(denied 1 2, .given (.denial none))],
     denier [(denied 1 2, .given (.denial none)), (denied 2 3, .given (.denial (some "u2")))]
       "b2"]).map shown =
  [("STY-S01 p01 2", Report.Severity.error, ["b1"], ["corroborated"]),
   ("STY-S01 p01 2", Report.Severity.error, ["b2"], ["corroborated"]),
   ("STY-S01 p02 3", Report.Severity.warn, ["b2"], [])]
#guard ((findings [Pack.styS01] denial [denier [(denied 1 2, .given (.denial none))]]).map
    (·.message)) = ["Denial then correction (nobody puts the denied claim forward)."]

-- A finding of the rule of the ranges is a warning that rests on the reading.
#guard (findings [Pack.styS08] ranged [ranger [(range 6, .given (.range none))]]).map shown =
  [("STY-S08 p01 6", Report.Severity.warn, ["b1"], [])]
#guard ((findings [Pack.styS08] ranged [ranger [(range 6, .given (.range none))]]).map
    (·.message)) = ["Range without a scale (no scale joins the two ends of the range)."]
#guard findings [Pack.styS08] ranged = []

-- A finding of each rule of the sentences of a paragraph is a warning that rests on the
-- reading.
#guard (findings [Pack.styP04, Pack.styP05, Pack.styP06] joined [joiner]).map shown =
  [("STY-P04 p01 15", Report.Severity.warn, ["b1"], []),
   ("STY-P06 p02 4", Report.Severity.warn, ["b1"], [])]
#guard ((findings [Pack.styP04, Pack.styP05, Pack.styP06] joined
    [answering howeverKey (some (.given .unrelated))]).map (·.message)) =
  ["Closing sentence adds nothing (the last sentence of the paragraph introduces no chain " ++
     "and no proposition).",
   "Unconnected neighbours (no chain and no answer of the reader joins the sentence to the " ++
     "sentence before it)."]
#guard findings [Pack.styP04, Pack.styP05, Pack.styP06] joined = []

/-! ## The kernel evaluates the rules -/

example : hits scalelessRanges (ranged.readBy (ranger [(range 6, .given (.range none))])) =
    [("p01", 6, 9, none, "no scale joins the two ends of the range")] := by
  decide +kernel
example : places emptyClosings (joined.readBy joiner) = [("p01", 15, 19)] := by
  decide +kernel
example : places unconnected (joined.readBy (answering howeverKey (some (.given .unrelated)))) =
    [("p02", 4, 11)] := by
  decide +kernel
example : places emptyContrasts (joined.readBy joiner) = [("p02", 4, 5)] := by
  decide +kernel

example : hits answered (doc.readBy (read "b1" [(question, rhetorical)])) =
    [("p01", 0, 5, none, "a rhetorical question"), ("p02", 0, 6, none, onWords)] := by
  decide +kernel
example : hits (unsupported "obvious") (doc.readBy (read "b1" [(clearly, noSupport)])) =
    [("p01", 8, 9, some .ban, bare), ("p02", 6, 8, none, "class obvious")] := by
  decide +kernel
example : (Pack.styS03.foundWith doc [read "b1" strict, read "b2" strict]).map
    (·.para.toString) = ["p01", "p02"] := by
  decide +kernel
example : hits denials (denial.readBy (denier [(denied 1 2, .given (.denial none))])) =
    [("p01", 2, 7, some .ban, "nobody puts the denied claim forward")] := by
  decide +kernel
example : (found [read "b1" strict, read "b2" strict]).map (·.2.2) =
    [(["b1"], ["corroborated"]), (["b2"], ["corroborated"]), (["b1"], ["corroborated"]),
     (["b2"], ["corroborated"]), ([], []), ([], []), ([], [])] := by
  decide +kernel

end BarocoTest.Style.Reading
