import Baroco.Oblig.Gen

/-!
# Tests for `Baroco.Oblig.Gen`
-/

namespace BarocoTest.Oblig.Gen

open Baroco
open Baroco.Source
open Baroco.Syntax
open Baroco.Oblig

/-- The lexicon of the tests: some triggers of each kind. The references `that` and `one`,
the connective `before` and the scope-bearing form `never` are narrow. The scope-bearing
forms `a` and `some` are weak. The kind `NEGC` has the negations `not`, `n't` and `no`, the
narrow negation `hardly`, and five correction forms. The words `supervenience` and `premise`
are technical terms. -/
def lexicon : Lexicon :=
  { classes := []
    register := [("supervenience", .technical), ("premise", .technical), ("smith", .proper)]
    triggers :=
      [{ kind := .ref, forms := ["it"] }, { kind := .ref, forms := ["this"] },
       { kind := .ref, forms := ["the", "former"] },
       { kind := .ref, forms := ["that"], narrow := [.pron, .det] },
       { kind := .ref, forms := ["one"], narrow := [.pron] },
       { kind := .conn, forms := ["so"], types := [.inference] },
       { kind := .conn, forms := ["if"], types := [.condition] },
       { kind := .conn, forms := ["even", "if"], types := [.concession, .condition] },
       { kind := .conn, forms := ["therefore"], types := [.inference] },
       { kind := .conn, forms := ["that", "is"], types := [.restatement] },
       { kind := .conn, forms := ["it", "follows", "that"], types := [.inference] },
       { kind := .conn, forms := ["before"], types := [.temporal], narrow := [.sconj, .cconj] },
       { kind := .attr, forms := ["argues"] },
       { kind := .attr, forms := ["on", "this", "view"] },
       { kind := .attr, forms := ["on", "*", "'s", "account"] },
       { kind := .stance, forms := ["surely"] },
       { kind := .stance, forms := ["of", "course"] },
       { kind := .prom, forms := ["below"] },
       { kind := .prom, forms := ["i", "will", "argue"] },
       { kind := .back, forms := ["above"] },
       { kind := .back, forms := ["as", "noted"] },
       { kind := .modal, forms := ["must"] }, { kind := .modal, forms := ["have", "to"] },
       { kind := .quant, forms := ["every"] }, { kind := .quant, forms := ["few"] },
       { kind := .quant, forms := ["a", "few"] }, { kind := .quant, forms := ["all"] },
       { kind := .quant, forms := ["almost", "all"] },
       { kind := .scope, forms := ["something"] }, { kind := .scope, forms := ["anything"] },
       { kind := .scope, forms := ["no", "one"] }, { kind := .scope, forms := ["not"] },
       { kind := .scope, forms := ["if"] }, { kind := .scope, forms := ["never"], narrow := [.adv] },
       { kind := .scope, forms := ["a"], weak := true },
       { kind := .scope, forms := ["some"], weak := true },
       { kind := .scope, forms := ["must"], weak := true },
       { kind := .scope, forms := ["few"], narrow := [.adj] },
       { kind := .negc, forms := ["not"] }, { kind := .negc, forms := ["n't"] },
       { kind := .negc, forms := ["no"] }, { kind := .negc, forms := ["hardly"], narrow := [.adv] },
       { kind := .negc, forms := ["but"], correction := true },
       { kind := .negc, forms := ["rather"], correction := true },
       { kind := .negc, forms := ["instead"], correction := true },
       { kind := .negc, forms := ["—"], correction := true },
       { kind := .negc, forms := [";"], correction := true },
       { kind := .cmp, forms := ["more"] }, { kind := .cmp, forms := ["better"] },
       { kind := .cmp, forms := ["further"], narrow := [.adj, .adv] },
       { kind := .cmp, forms := ["than"], closing := true },
       { kind := .ex, forms := ["for", "example"] }, { kind := .ex, forms := ["such", "as"] },
       { kind := .ex, forms := ["consider"], narrow := [.verb] },
       { kind := .range, forms := ["from"] },
       { kind := .range, forms := ["to"], closing := true },
       { kind := .range, forms := ["through"], closing := true, narrow := [.adp] }] }

/-- The document of a text, with no syntax annotation. -/
def doc (text : String) : Doc := Doc.of (segment text.toList) lexicon

/-- The ids of the obligations of a document. -/
def ids (document : Doc) : List String := (gen document).obligations.map (·.id)

/-- The silent places of a document: the kind, the first word and the trigger of each. -/
def silent (document : Doc) : List (String × Nat × String) :=
  (gen document).silent.map fun place => (place.kind.name, place.span.start, place.trigger)

/-- The obligations of one kind in a document: the first word, the word after the last
word, and the question of each. -/
def ofKind (kind : Kind) (document : Doc) : List (Nat × Nat × String) :=
  ((gen document).obligations.filter (·.kind == kind)).map fun obligation =>
    (obligation.span.start, obligation.span.stop, obligation.question)

/-- The paragraph of the worked example of the specification, appendix C. -/
def worked : String :=
  "Every event has a cause. So there is something that caused every event. " ++
  "If something caused every event, it existed before anything else. " ++
  "Therefore something existed before anything else."

/-! ## The worked example -/

-- Each of the four sentences raises a unit. The connectives `So`, `If` and `Therefore` raise
-- a relation, the pronoun `it` raises a reference, and each word `every` raises a quantity.
-- Each sentence has two scope-bearing items or more, so each raises an order of scope. These
-- are the 15 obligations of the specification, appendix C. The obligations are in text
-- order, and at one word in the order of the kinds.
#guard ids (doc worked) =
  ["O:p01:UNIT:0", "O:p01:SCOPE:0", "O:p01:QUANT:0", "O:p01:UNIT:6", "O:p01:CONN:6",
   "O:p01:SCOPE:6", "O:p01:QUANT:12", "O:p01:UNIT:15", "O:p01:CONN:15", "O:p01:SCOPE:15",
   "O:p01:QUANT:18", "O:p01:REF:21", "O:p01:UNIT:27", "O:p01:CONN:27", "O:p01:SCOPE:27"]
-- The forms `that` and `before` are narrow: with no syntax annotation they raise nothing,
-- and the result has the three places.
#guard ((gen (doc worked)).silent.map fun place =>
    (place.kind.name, place.para.toString, place.span.start, place.span.stop, place.trigger)) =
  [("REF", "p01", 10, 11, "that"), ("CONN", "p01", 23, 24, "before"),
   ("CONN", "p01", 30, 31, "before")]
#guard (gen (doc worked)).silentCounts = [(Kind.ref, "that", 1), (Kind.conn, "before", 2)]
-- An obligation has the words that raise it, its question, and what raised it.
#guard ((gen (doc worked)).obligations.map fun obligation =>
    (obligation.span.start, obligation.span.stop, obligation.origin.name)) =
  [(0, 6, "sentence"), (0, 6, "sentence"), (0, 1, "trigger"), (6, 15, "sentence"),
   (6, 7, "trigger"), (6, 15, "sentence"), (12, 13, "trigger"), (15, 27, "sentence"),
   (15, 16, "trigger"), (15, 27, "sentence"), (18, 19, "trigger"),
   (21, 22, "trigger"), (27, 34, "sentence"), (27, 28, "trigger"), (27, 34, "sentence")]
#guard ((gen (doc worked)).obligations.filter (·.kind == .ref)).map
    (fun obligation => (obligation.question, obligation.origin.triggerText)) =
  [("What does \"it\" refer to?", some "it")]
#guard (((gen (doc worked)).obligations.filter (·.kind == .unit)).map (·.question)).eraseDups =
  ["What does this sentence say, with what force, and who says it?"]
#guard ofKind .conn (doc worked) =
  [(6, 7, "Which relation does \"So\" signal, and between which units?"),
   (15, 16, "Which relation does \"If\" signal, and between which units?"),
   (27, 28, "Which relation does \"Therefore\" signal, and between which units?")]

-- Each kind has its question. The question of a trigger quotes the words of the text.
#guard Kind.all.map (question · (.trigger "so") "so") =
  ["What does this sentence say, with what force, and who says it?",
   "What does \"so\" refer to?",
   "Which relation does \"so\" signal, and between which units?",
   "Whose view does \"so\" introduce, how far does the view extend, and does the author " ++
     "endorse it?",
   "What in the text supports the claim that \"so\" marks?",
   "Is this a real question, and where does the text answer it?",
   "What does \"so\" promise, and where does the text deliver it?",
   "What does \"so\" point at?",
   "Which takes scope over which: so?",
   "Which kind of modality does \"so\" have?",
   "How many does \"so\" say, and of which things?",
   "Was the claim that the text denies with so put forward, and where?",
   "In which sense does the text use the term \"so\"?",
   "What makes \"so\" definite?",
   "What does \"so\" compare with?",
   "Which general claim does \"so\" give an example of?",
   "Who is quoted here?",
   "Which claim of the text has the support of so?",
   "Which scale joins the two ends of the range in \"so\"?"]
-- The question of a unit is for a sentence, or for a clause with the head that it quotes.
#guard [Origin.sentence, .clause].map (question .unit · "caused") =
  ["What does this sentence say, with what force, and who says it?",
   "What does the clause with the head \"caused\" say, with what force, and who says it?"]

/-! ## Sentences -/

-- A sentence that ends in a question mark raises a question too, after its unit.
#guard ids (doc "It follows. So what? We ask.") =
  ["O:p01:UNIT:0", "O:p01:REF:0", "O:p01:UNIT:3", "O:p01:CONN:3", "O:p01:QUEST:3",
   "O:p01:UNIT:6"]
#guard ofKind .quest (doc "So what?") =
  [(0, 3, "Is this a real question, and where does the text answer it?")]
-- The id of an obligation has its paragraph, so another paragraph does not change it.
#guard ids (doc "We ask.\n\nIt follows.") = ["O:p01:UNIT:0", "O:p02:UNIT:0", "O:p02:REF:0"]
#guard ids (doc "One went.\n\nWe ask.\n\nIt follows.") =
  ["O:p01:UNIT:0", "O:p02:UNIT:0", "O:p03:UNIT:0", "O:p03:REF:0"]
-- Words with no letter and no digit say nothing: they raise no unit and no question.
#guard ids (doc "?!") = [] && ids (doc "") = []
-- A heading and a list item have words, so each raises a unit.
#guard ids (doc "# The claim\n\n- A point") = ["O:p01:UNIT:0", "O:p02:UNIT:0"]

/-! ## Triggers -/

-- A trigger of two forms raises one obligation at its two words, and the question quotes
-- the words of the text.
#guard ofKind .ref (doc "The former holds.") = [(0, 2, "What does \"The former\" refer to?")]
-- Each match of a trigger raises an obligation, also in one sentence.
#guard (ofKind .ref (doc "It holds this and it holds.")).map (·.1) = [0, 2, 4]
-- A word in a token of two words can be a trigger.
#guard ids (doc "It's true.") = ["O:p01:UNIT:0", "O:p01:REF:0"]

-- A reporting verb and a frame raise an attribution. The form `*` of a trigger is any one
-- word, and the obligation keeps the text of its trigger.
#guard ofKind .attr (doc "Smith argues the point.") =
  [(1, 2, "Whose view does \"argues\" introduce, how far does the view extend, and does " ++
    "the author endorse it?")]
#guard ((gen (doc "On Smith's account the point holds.")).obligations.filter
    (·.kind == .attr)).map (fun obligation =>
      (obligation.id, obligation.span.stop, obligation.origin.triggerText)) =
  [("O:p01:ATTR:0", 4, some "on * 's account")]
#guard (ofKind .attr (doc "On Smith's account the point holds.")).map (·.2.2) =
  ["Whose view does \"On Smith's account\" introduce, how far does the view extend, and " ++
   "does the author endorse it?"]
-- A word of assurance raises a stance.
#guard ofKind .stance (doc "Surely the point holds, of course.") =
  [(0, 1, "What in the text supports the claim that \"Surely\" marks?"),
   (5, 7, "What in the text supports the claim that \"of course\" marks?")]
-- A forward reference raises a promise, and a back reference raises a pointer.
#guard ofKind .prom (doc "I will argue the point below.") =
  [(0, 3, "What does \"I will argue\" promise, and where does the text deliver it?"),
   (5, 6, "What does \"below\" promise, and where does the text deliver it?")]
#guard ofKind .back (doc "As noted above, the point holds.") =
  [(0, 2, "What does \"As noted\" point at?"), (2, 3, "What does \"above\" point at?")]

-- In one kind, the trigger with the most forms wins, and no trigger of the kind starts
-- inside its words: `Even if` raises one relation, and its word `if` raises none.
#guard ids (doc "Even if it holds, so what?") =
  ["O:p01:UNIT:0", "O:p01:CONN:0", "O:p01:QUEST:0", "O:p01:REF:2", "O:p01:CONN:5"]
#guard (ofKind .conn (doc "Even if it holds, so what?")).map (fun found => (found.1, found.2.1)) =
  [(0, 2), (5, 6)]
-- The kinds do not hide each other: the words of a trigger can raise another kind.
#guard ids (doc "On this view the point holds.") =
  ["O:p01:UNIT:0", "O:p01:ATTR:0", "O:p01:REF:1"]
#guard ids (doc "It follows that the point holds.") =
  ["O:p01:UNIT:0", "O:p01:REF:0", "O:p01:CONN:0"]
#guard silent (doc "It follows that the point holds.") = [("REF", 2, "that")]
#guard ids (doc "That is, the point holds.") = ["O:p01:UNIT:0", "O:p01:CONN:0"]
#guard silent (doc "That is, the point holds.") = [("REF", 0, "that")]

/-! ## Narrow triggers and the syntax annotation -/

/-- The document of a text of one paragraph where the reader `s1` gave each word a part of
speech, a head and a relation. The words are one sentence. -/
def parsed (text : String) (rows : List (Upos × Option Nat × Relation)) : Doc :=
  let blocks := segment text.toList
  Doc.of blocks lexicon <| blocks.map fun block =>
    let typed : List Row := (block.words.zip rows).map fun (word, upos, head, relation) =>
      { word := word.index, sentence := 0, form := word.form, lemma := word.form, upos
        features := [], head, relation }
    (block.id, { reader := "s1", rows := typed })

/-- The document of a text of one sentence where the reader `s1` gave the words the parts of
speech `tags`. The second word is the root, and each other word is its dependent with the
relation `dep`. So the second word is the one head of a clause, if it is a verb. -/
def tagged (text : String) (tags : List Upos) : Doc :=
  parsed text <| tags.zipIdx.map fun (upos, word) =>
    (upos, if word == 1 then none else some 1, if word == 1 then .root else .dep)

/-- The ids of the obligations of a document, and the triggers of its silent places. -/
def both (document : Doc) : List String × List String :=
  ((gen document).obligations.map (·.id), (gen document).silent.map (·.trigger))

-- A narrow trigger raises an obligation where the row of its word has one of its parts of
-- speech. Each other place of the form is in the list of the silent places.
#guard both (tagged "We know that one holds." [.pron, .verb, .sconj, .pron, .verb, .punct]) =
  (["O:p01:UNIT:0", "O:p01:UNIT:1", "O:p01:REF:3"], ["that"])
#guard both (tagged "We know that one holds." [.pron, .verb, .pron, .num, .verb, .punct]) =
  (["O:p01:UNIT:0", "O:p01:UNIT:1", "O:p01:REF:2"], ["one"])
#guard both (doc "We know that one holds.") = (["O:p01:UNIT:0"], ["that", "one"])
-- The connective `before` is narrow: it raises a relation as a conjunction, and nothing as
-- a preposition.
#guard both (tagged "We left before it ended." [.pron, .verb, .sconj, .pron, .verb, .punct]) =
  (["O:p01:UNIT:0", "O:p01:UNIT:1", "O:p01:CONN:2", "O:p01:REF:3"], [])
#guard both (tagged "We left before it." [.pron, .verb, .adp, .pron, .punct]) =
  (["O:p01:UNIT:0", "O:p01:UNIT:1", "O:p01:REF:3"], ["before"])

/-! ## Clauses -/

/-- The units of a document: the first word, the word after the last word, and what raised
each. -/
def units (document : Doc) : List (Nat × Nat × String) :=
  ((gen document).obligations.filter (·.kind == .unit)).map fun obligation =>
    (obligation.span.start, obligation.span.stop, obligation.origin.name)

/-- The third sentence of the worked example, with its tree: the clause of `caused` is an
adverbial clause of the clause of `existed`, and `before` is a preposition. -/
def conditional : Doc :=
  parsed "If something caused every event, it existed before anything else."
    [(.sconj, some 2, .mark), (.pron, some 2, .nsubj), (.verb, some 7, .advcl),
     (.det, some 4, .det), (.noun, some 2, .obj), (.punct, some 2, .punct),
     (.pron, some 7, .nsubj), (.verb, none, .root), (.adp, some 9, Relation.case),
     (.pron, some 7, .obl), (.adv, some 9, .advmod), (.punct, some 7, .punct)]

-- With a syntax annotation in force, the head of each clause raises a unit at its word. The
-- sentence raises its unit as before.
#guard ids conditional =
  ["O:p01:UNIT:0", "O:p01:CONN:0", "O:p01:SCOPE:0", "O:p01:UNIT:2", "O:p01:QUANT:3",
   "O:p01:REF:6", "O:p01:UNIT:7"]
#guard units conditional = [(0, 12, "sentence"), (2, 3, "clause"), (7, 8, "clause")]
#guard silent conditional = [("CONN", 8, "before")]
#guard (ofKind .unit conditional).map (·.2.2) =
  ["What does this sentence say, with what force, and who says it?",
   "What does the clause with the head \"caused\" say, with what force, and who says it?",
   "What does the clause with the head \"existed\" say, with what force, and who says it?"]

/-- A sentence whose first word is the head of a clause. -/
def recalled : Doc :=
  parsed "Recall that it holds."
    [(.verb, none, .root), (.sconj, some 3, .mark), (.pron, some 3, .nsubj),
     (.verb, some 0, .ccomp), (.punct, some 0, .punct)]

-- The first word of a sentence can be the head of a clause. The word then has one unit: the
-- unit of the clause, which asks more than the unit of the sentence.
#guard ids recalled = ["O:p01:UNIT:0", "O:p01:REF:2", "O:p01:UNIT:3"]
#guard units recalled = [(0, 1, "clause"), (3, 4, "clause")]
#guard units recalled.plain = [(0, 5, "sentence")]

/-- A sentence with no verb and no copula. -/
def fragment : Doc :=
  parsed "A fine point."
    [(.det, some 2, .det), (.adj, some 2, .amod), (.noun, none, .root), (.punct, some 2, .punct)]

/-- A sentence whose predicate is an adjective with a copula. -/
def copular : Doc :=
  parsed "The point is clear."
    [(.det, some 1, .det), (.noun, some 3, .nsubj), (.aux, some 3, .cop), (.adj, none, .root),
     (.punct, some 3, .punct)]

-- A sentence with no clause has the unit of the sentence only. A word with a copula is the
-- head of a clause, and the copula is not.
#guard units fragment = [(0, 4, "sentence")]
#guard units copular = [(0, 5, "sentence"), (3, 4, "clause")]

/-- Two provisional sentences that the annotation gives as one sentence. -/
def joined : Doc :=
  parsed "It follows. So what?"
    [(.pron, some 1, .nsubj), (.verb, none, .root), (.punct, some 1, .punct),
     (.adv, some 4, .advmod), (.pron, some 1, .parataxis), (.punct, some 1, .punct)]

-- The sentences of a paragraph with a syntax annotation in force are those of the
-- annotation: the unit and the question of a sentence are at its first word.
#guard ids joined =
  ["O:p01:UNIT:0", "O:p01:REF:0", "O:p01:QUEST:0", "O:p01:UNIT:1", "O:p01:CONN:3"]
#guard ids joined.plain =
  ["O:p01:UNIT:0", "O:p01:REF:0", "O:p01:UNIT:3", "O:p01:CONN:3", "O:p01:QUEST:3"]

/-! ## An annotation removes no question of a trigger (principle P2) -/

/-- The documents with a syntax annotation of these tests. -/
def annotated : List Doc :=
  [conditional, recalled, fragment, copular, joined,
   tagged "We know that one holds." [.pron, .verb, .sconj, .pron, .verb, .punct],
   tagged "We left before it." [.pron, .verb, .adp, .pron, .punct]]

-- Each obligation that a trigger raises without the annotation is there with the annotation.
#guard annotated.all fun document =>
  ((gen document.plain).obligations.filter (·.origin.triggerText.isSome)).all
    ((gen document).obligations.contains ·)
-- An annotation makes no silent place: each silent place is there without the annotation.
#guard annotated.all fun document =>
  (gen document).silent.all ((gen document.plain).silent.contains ·)
-- An annotation that keeps the sentences keeps the id of each obligation.
#guard (annotated.filter fun document =>
    document.paras.map (·.sentences) == document.plain.paras.map (·.sentences)).length = 6
#guard (annotated.filter fun document =>
    document.paras.map (·.sentences) == document.plain.paras.map (·.sentences)).all
  fun document => (ids document.plain).all ((ids document).contains ·)

/-! ## The number of silent places -/

-- Each narrow trigger has the number of its silent places, in the order of its first place.
#guard (gen (doc "We know that one holds. Before that, one more.")).silentCounts =
  [(Kind.ref, "that", 2), (Kind.ref, "one", 2), (Kind.conn, "before", 1)]
#guard (gen (doc "It follows.")).silentCounts = []

/-! ## The obligations that an annotation adds -/

-- The obligations that rest on the annotations of a document: the document without its
-- annotations raises no obligation with their ids. They are the units of the clauses, and
-- the narrow forms with a listed part of speech.
#guard (addedBySyntax conditional ⟨1⟩).map (·.id) = ["O:p01:UNIT:2", "O:p01:UNIT:7"]
#guard (addedBySyntax (tagged "We know that one holds." [.pron, .verb, .pron, .num, .verb, .punct])
    ⟨1⟩).map
    (·.id) = ["O:p01:UNIT:1", "O:p01:REF:2"]
-- The unit of a clause at the first word of a sentence has the id of the unit of the
-- sentence, so it is not new.
#guard (addedBySyntax recalled ⟨1⟩).map (·.id) = ["O:p01:UNIT:3"]
-- An annotation that joins two sentences moves the question of the second one.
#guard (addedBySyntax joined ⟨1⟩).map (·.id) = ["O:p01:QUEST:0", "O:p01:UNIT:1"]
-- A sentence with no clause adds nothing, and so does a document with no annotation.
#guard addedBySyntax fragment ⟨1⟩ = [] && addedBySyntax (doc worked) ⟨1⟩ = []
-- The obligations of a document for the checks of its readings: each obligation, and the
-- ids of those that rest on a syntax annotation.
#guard (asked conditional).obligations = (gen conditional).obligations
#guard (asked conditional).bySyntax = ["O:p01:UNIT:2", "O:p01:UNIT:7"]
#guard (asked (doc worked)).bySyntax = [] && (asked (doc worked)).obligations.length = 15

/-! ## A view that holds its obligations -/

-- A view can hold the obligations of its document. A function that reads the obligations of
-- a view reads those that the view holds, and computes them for a view that holds none.
#guard (doc worked).raised.isNone && raisedOf (doc worked) = gen (doc worked)
#guard (held (doc worked)).raised = some (gen (doc worked)) &&
  raisedOf (held (doc worked)) = gen (doc worked)
-- The obligations are those of the paragraphs of the view. A view with other sentences
-- holds none: the view of a document without its annotations, or without one of them.
#guard (held (tagged "That is so." [.pron, .aux, .adv, .punct])).plain.raised.isNone &&
  ((held (tagged "That is so." [.pron, .aux, .adv, .punct])).plainAt ⟨1⟩).raised.isNone
#guard raisedOf (held (tagged "That is so." [.pron, .aux, .adv, .punct])).plain =
  gen (doc "That is so.")

-- The obligations of one kind of a view are those of the document with this kind, for a
-- view that holds its obligations and for a view that holds none.
#guard Kind.all.all fun kind =>
  [doc worked, doc "It is not a bug, but a feature. He said \"no\" from one to ten.",
   tagged "That is so." [.pron, .aux, .adv, .punct]].all fun view =>
    obligationsOf view kind = (gen view).obligations.filter (·.kind == kind) &&
    obligationsOf (held view) kind = (gen view).obligations.filter (·.kind == kind)

/-! ## The kinds of a result -/

-- A result can keep the obligations and the silent places of some kinds only.
#guard (fun raised : Raised => (raised.obligations.map (·.id), raised.silentCounts))
    ((gen (doc worked)).ofKinds [.ref, .quest]) =
  (["O:p01:REF:21"], [(Kind.ref, "that", 1)])
#guard ((gen (doc worked)).ofKinds Kind.all) = gen (doc worked)

/-! ## Bare plural subjects -/

/-- The document of a text of one sentence where the reader `s1` gave each word a part of
speech, its features, a head and a relation. -/
def featured (text : String) (rows : List (Upos × Features × Option Nat × Relation)) : Doc :=
  let blocks := segment text.toList
  Doc.of blocks lexicon <| blocks.map fun block =>
    let typed : List Row := (block.words.zip rows).map fun (word, upos, features, head, relation) =>
      { word := word.index, sentence := 0, form := word.form, lemma := word.form, upos, features
        head, relation }
    (block.id, { reader := "s1", rows := typed })

/-- `Dogs bark.`, with a plural noun as the subject of a verb in the present tense. -/
def dogs : Doc :=
  featured "Dogs bark."
    [(.noun, [("Number", "Plur")], some 1, .nsubj), (.verb, [("Tense", "Pres")], none, .root),
     (.punct, [], some 1, .punct)]

-- A bare plural subject of a clause in the present tense raises a quantity at its word. The
-- obligation rests on the syntax annotation: the document without it raises no such thing.
#guard ids dogs = ["O:p01:UNIT:0", "O:p01:QUANT:0", "O:p01:UNIT:1"]
#guard ((gen dogs).obligations.filter (·.kind == .quant)).map
    (fun obligation => (obligation.span.start, obligation.span.stop, obligation.origin.name,
      obligation.question)) =
  [(0, 1, "subject", "How many \"Dogs\" does the clause speak of?")]
#guard (asked dogs).bySyntax = ["O:p01:QUANT:0", "O:p01:UNIT:1"]
#guard ids dogs.plain = ["O:p01:UNIT:0"]
-- A subject with a quantifier at its word, or among its dependents, has the obligation of
-- the quantifier, and no second one.
#guard ((gen (featured "Few dogs bark."
    [(.adj, [], some 1, .amod), (.noun, [("Number", "Plur")], some 2, .nsubj),
     (.verb, [("Tense", "Pres")], none, .root), (.punct, [], some 2, .punct)])).obligations.filter
    (·.kind == .quant)).map (fun obligation => (obligation.span.start, obligation.origin.name)) =
  [(0, "trigger")]
#guard ((gen (featured "Few bark."
    [(.noun, [("Number", "Plur")], some 1, .nsubj), (.verb, [("Tense", "Pres")], none, .root),
     (.punct, [], some 1, .punct)])).obligations.filter (·.kind == .quant)).map
    (fun obligation => (obligation.span.start, obligation.origin.name)) = [(0, "trigger")]

/-! ## Orders of scope -/

/-- The obligations of the kind `SCOPE` of a document: the words of each, with the words of
its items. -/
def scopes (document : Doc) : List (Nat × Nat × List (Nat × Nat)) :=
  ((gen document).obligations.filter (·.kind == .scope)).map fun obligation =>
    (obligation.span.start, obligation.span.stop,
     obligation.items.map fun item => (item.start, item.stop))

-- A sentence with two scope-bearing items or more raises an order of scope at its words. The
-- items are the matches of the scope-bearing forms: those of the kind `SCOPE`, the modal
-- words and the quantifiers. These are the four obligations of the worked example.
#guard scopes (doc worked) =
  [(0, 6, [(0, 1), (3, 4)]), (6, 15, [(9, 10), (12, 13)]),
   (15, 27, [(15, 16), (16, 17), (18, 19), (24, 25)]), (27, 34, [(28, 29), (31, 32)])]
-- The question names each item: its words, and the number of its first word. A sentence
-- raises the obligation, so it has no trigger.
#guard (ofKind .scope (doc worked)).map (·.2.2) =
  ["Which takes scope over which: \"Every\" (0), \"a\" (3)?",
   "Which takes scope over which: \"something\" (9), \"every\" (12)?",
   "Which takes scope over which: \"If\" (15), \"something\" (16), \"every\" (18), " ++
     "\"anything\" (24)?",
   "Which takes scope over which: \"something\" (28), \"anything\" (31)?"]
#guard (((gen (doc worked)).obligations.filter (·.kind == .scope)).map (·.origin.name)).eraseDups =
  ["sentence"]
-- Only an obligation of this kind has items.
#guard ((gen (doc worked)).obligations.filter (·.kind != .scope)).all (·.items.isEmpty)
-- A sentence with one item raises no order, and the items of two sentences are not one list.
#guard scopes (doc "Every dog barks.") = [] && scopes (doc "Every dog barks. It is not so.") = []
-- A weak form is an item only with an item that is not weak in its sentence.
#guard scopes (doc "A dog bit a man.") = [] && scopes (doc "Some dog bit a man.") = []
#guard scopes (doc "A dog did not bite a man.") = [(0, 8, [(0, 1), (3, 4), (5, 6)])]
-- The forms of the three kinds match as one list, and the longest match wins: `a few` is one
-- item, and so is `no one`. An item of two words has the two words.
#guard scopes (doc "A few dogs bit a man.") = [(0, 7, [(0, 2), (4, 5)])]
#guard scopes (doc "No one must go.") = [(0, 5, [(0, 2), (2, 3)])]
#guard (ofKind .scope (doc "No one must go.")).map (·.2.2) =
  ["Which takes scope over which: \"No one\" (0), \"must\" (2)?"]
-- A narrow form is an item only where the row of its word has one of its parts of speech.
-- Each other place of it is a silent place.
#guard scopes (doc "It never fits every case.") = [] &&
  silent (doc "It never fits every case.") = [("SCOPE", 1, "never")]
#guard scopes (tagged "It never fits every case." [.pron, .adv, .verb, .det, .noun, .punct]) =
  [(0, 6, [(1, 2), (3, 4)])]
#guard silent (tagged "It never fits every case." [.pron, .adv, .verb, .det, .noun, .punct]) = []
#guard scopes (tagged "It never fits every case." [.pron, .noun, .verb, .det, .noun, .punct]) = []
-- A match is weak only if each form that matches its words is weak: the word `must` is a
-- weak form of the kind `SCOPE` in this lexicon, and a modal word that is not weak.
#guard scopes (doc "It must be a dog.") = [(0, 6, [(1, 2), (3, 4)])]
-- A match is an item if one of its forms raises an obligation there: the word `few` is a
-- quantifier, and a narrow form of the kind `SCOPE` that raises nothing with no annotation.
-- The place is then no silent place.
#guard scopes (doc "Few dogs bit a man.") = [(0, 6, [(0, 1), (3, 4)])] &&
  silent (doc "Few dogs bit a man.") = []

/-! ## Denials with a correction -/

/-- The words of each obligation of the kind `NEGC` of a document. -/
def denials (document : Doc) : List (Nat × Nat) :=
  (ofKind .negc document).map fun (start, stop, _) => (start, stop)

-- A negation raises a denial if a correction form follows it in its sentence: `but`, a dash
-- or a semicolon. The obligation has the words from the negation to the correction form, and
-- its question names the two.
#guard ofKind .negc (doc "It is not a bug, but a feature.") =
  [(2, 7, "Was the claim that the text denies with \"not\", before \"but\", put forward, " ++
          "and where?")]
#guard denials (doc "It is not a bug—it is a feature.") = [(2, 6)]
#guard denials (doc "The plan is not valid; the second premise is false.") = [(3, 6)]
-- A negation that is a clitic is a word of its own.
#guard ofKind .negc (doc "It isn't a bug, but a feature.") =
  [(2, 7, "Was the claim that the text denies with \"n't\", before \"but\", put forward, " ++
          "and where?")]
-- The trigger of the obligation is the negation.
#guard ((gen (doc "It is not a bug, but a feature.")).obligations.filter (·.kind == .negc)).map
    (fun obligation => (obligation.origin.name, obligation.origin.triggerText)) =
  [("trigger", some "not")]
-- The correction form can open the next sentence of the paragraph.
#guard denials (doc "The mind is not a machine. Rather, it is a process.") = [(3, 8)]
#guard denials (doc "We do not ban them. Instead we tax them.") = [(2, 7)]
-- A correction form at another place of the next sentence corrects nothing, and the next
-- paragraph is another text.
#guard denials (doc "The mind is not a machine. It is rather a process.") = []
#guard denials (doc "The mind is not a machine.\n\nRather, it is a process.") = []
#guard denials (doc "It is not so. It is so. Rather, it is so.") = []
-- A negation alone and a correction form alone raise nothing.
#guard denials (doc "It is not a bug.") = [] && denials (doc "It is a bug, but a small one.") = []
#guard denials (doc "It is a bug; but it is not a large one.") = []
-- Of two negations before a correction form, the second one has the correction. Of two
-- correction forms after a negation, the first one is the correction.
#guard denials (doc "It is not that he did not try, but that he failed.") = [(6, 10)]
#guard denials (doc "It is not a bug, but a feature — a good one.") = [(2, 7)]
#guard denials (doc "It is not red but blue, and not big but small.") = [(2, 5), (8, 11)]
-- A narrow negation raises a denial only where the row of its word has one of its parts of
-- speech. Each other place of it is a silent place.
#guard denials (doc "It hardly fits, but it works.") = [] &&
  silent (doc "It hardly fits, but it works.") = [("NEGC", 1, "hardly")]
#guard denials (tagged "It hardly fits, but it works."
    [.pron, .adv, .verb, .punct, .cconj, .pron, .verb, .punct]) = [(1, 5)]
-- A correction form raises no obligation of its own, and no silent place.
#guard ids (doc "But it works.") = ["O:p01:UNIT:0", "O:p01:REF:1"]

/-! ## Ranges -/

/-- The words of each obligation of the kind `RANGE` of a document. -/
def ranges (document : Doc) : List (Nat × Nat) :=
  (ofKind .range document).map fun (start, stop, _) => (start, stop)

-- The start form of a range raises an obligation if an end form follows it in its sentence.
-- The obligation has the words from the start form to the end form, and its question has
-- these words.
#guard ofKind .range (doc "The tool helps each firm, from startups to banks.") =
  [(6, 9, "Which scale joins the two ends of the range in \"from startups to\"?")]
#guard ((gen (doc "It grew from 1990 to 2000.")).obligations.filter (·.kind == .range)).map
    (fun obligation => (obligation.id, obligation.origin.name, obligation.origin.triggerText)) =
  [("O:p01:RANGE:2", "trigger", some "from")]
-- An end form in the next sentence, or in the next paragraph, ends no range.
#guard ranges (doc "We start from here. To end, we go.") = []
#guard ranges (doc "We start from here.\n\nWe go to the end.") = []
-- A start form alone and an end form alone raise nothing.
#guard ranges (doc "We start from here.") = [] && ranges (doc "We go to the end.") = []
-- Of two start forms before an end form, the second one has the end. Of two end forms after
-- a start form, the first one is the end.
#guard ranges (doc "Apart from what we took from the first to the last, we go to it.") =
  [(5, 9)]
-- A word after the start form that is no word of a range raises the question too: the
-- reader says that the words give no range.
#guard ranges (doc "From here it is easy to go.") = [(0, 6)]
-- A narrow end form ends a range only where the row of its word has one of its parts of
-- speech. Each other place of it is a silent place.
#guard ranges (doc "We count from two through nine.") = [] &&
  silent (doc "We count from two through nine.") = [("RANGE", 4, "through")]
#guard ranges (tagged "We count from two through nine."
    [.pron, .verb, .adp, .num, .adp, .num, .punct]) = [(2, 5)]
-- An end form raises no obligation of its own, and no silent place.
#guard ids (doc "We go to the end.") = ["O:p01:UNIT:0"]

/-! ## Definite noun phrases -/

/-- A row of the tests of the definite noun phrases: the lemma of the word, if it is not its
form; the part of speech; the features; the head; and the relation. -/
abbrev PhraseRow := Option String × Upos × Features × Option Nat × Relation

/-- The document of a text where the reader `s1` gave the words of each paragraph the rows
of `rows`. A paragraph with no row has no annotation. Each paragraph is one sentence. -/
def annotatedBy (text : String) (rows : List (List PhraseRow)) : Doc :=
  let blocks := segment text.toList
  Doc.of blocks lexicon <| (blocks.zip rows).filterMap fun (block, own) =>
    if own.isEmpty then none
    else some (block.id, {
      reader := "s1"
      rows := (block.words.zip own).map fun (word, lemma, upos, features, head, relation) =>
        { word := word.index, sentence := 0, form := word.form, lemma := lemma.getD word.form
          upos, features, head, relation } })

/-- The rows of `The door was open.`, with the features `features` of the noun. -/
def doorRows (features : Features := []) : List PhraseRow :=
  [(none, .det, [], some 1, .det), (none, .noun, features, some 3, .nsubj),
   (none, .aux, [], some 3, .cop), (none, .adj, [], none, .root), (none, .punct, [], some 3, .punct)]

/-- The words of each obligation of the kind `DEF` of a document, with its question. -/
def definites (document : Doc) : List (Nat × Nat × String) := ofKind .definite document

-- A singular noun phrase with the determiner `the` raises an obligation at its words, if no
-- earlier word mentions its noun. The obligation rests on the syntax annotation.
#guard definites (annotatedBy "The door was open." [doorRows]) =
  [(0, 2, "What makes \"The door\" definite?")]
#guard ((gen (annotatedBy "The door was open." [doorRows [("Number", "Sing")]])).obligations.filter
    (·.kind == .definite)).map (fun obligation => (obligation.id, obligation.origin.name)) =
  [("O:p01:DEF:0", "phrase")]
#guard (asked (annotatedBy "The door was open." [doorRows])).bySyntax.contains "O:p01:DEF:0"
-- A paragraph with no annotation has no such obligation.
#guard definites (doc "The door was open.") = []
-- A plural noun raises nothing, and a noun with another determiner raises nothing.
#guard definites (annotatedBy "The doors were open." [doorRows [("Number", "Plur")]]) = []
#guard definites (annotatedBy "A door was open." [doorRows]) = []
-- The words of the phrase go from the determiner to the noun.
#guard definites (annotatedBy "The old door fell."
    [[(none, .det, [], some 2, .det), (none, .adj, [], some 2, .amod),
      (none, .noun, [], some 3, .nsubj), (none, .verb, [], none, .root),
      (none, .punct, [], some 3, .punct)]]) =
  [(0, 3, "What makes \"The old door\" definite?")]
-- An earlier word of the paragraph with the form of the noun mentions it.
#guard definites (annotatedBy "A door fell, and the door broke."
    [[(none, .det, [], some 1, .det), (none, .noun, [], some 2, .nsubj),
      (none, .verb, [], none, .root), (none, .punct, [], some 7, .punct),
      (none, .cconj, [], some 7, .cc), (none, .det, [], some 6, .det),
      (none, .noun, [], some 7, .nsubj), (none, .verb, [], some 2, .conj),
      (none, .punct, [], some 2, .punct)]]) = []
-- A later word mentions nothing: the first of two phrases with one noun raises the question.
#guard (definites (annotatedBy "The door fell, and the door broke."
    [[(none, .det, [], some 1, .det), (none, .noun, [], some 2, .nsubj),
      (none, .verb, [], none, .root), (none, .punct, [], some 7, .punct),
      (none, .cconj, [], some 7, .cc), (none, .det, [], some 6, .det),
      (none, .noun, [], some 7, .nsubj), (none, .verb, [], some 2, .conj),
      (none, .punct, [], some 2, .punct)]])).map (·.1) = [0]
-- A word of an earlier paragraph mentions the noun too, with an annotation or with none.
#guard definites (annotatedBy "We saw a door.\n\nThe door was open." [[], doorRows]) = []
#guard definites (annotatedBy "We saw a house.\n\nThe door was open." [[], doorRows]) =
  [(0, 2, "What makes \"The door\" definite?")]
-- A word with the form of the lemma of the noun mentions it.
#guard definites (annotatedBy "We like color.\n\nThe colour was red."
    [[], [(none, .det, [], some 1, .det), (some "color", .noun, [], some 3, .nsubj),
          (none, .aux, [], some 3, .cop), (none, .adj, [], none, .root),
          (none, .punct, [], some 3, .punct)]]) = []
-- A plural form of the noun is no mention of it: a reader says that the thing is familiar.
#guard (definites (annotatedBy "We saw doors.\n\nThe door was open." [[], doorRows])).length = 1

/-! ## Comparatives -/

/-- The words of each obligation of the kind `CMP` of a document, with what raised it. -/
def comparisons (document : Doc) : List (Nat × Nat × String) :=
  ((gen document).obligations.filter (·.kind == .cmp)).map fun obligation =>
    (obligation.span.start, obligation.span.stop, obligation.origin.name)

-- A comparative with no end form after it raises an obligation at its words: the question
-- asks for the standard of the comparison.
#guard ofKind .cmp (doc "The new tool is better.") =
  [(4, 5, "What does \"better\" compare with?")]
#guard ((gen (doc "We need more time.")).obligations.filter (·.kind == .cmp)).map
    (fun obligation => (obligation.id, obligation.origin.name, obligation.origin.triggerText)) =
  [("O:p01:CMP:2", "trigger", some "more")]
-- A comparative with an end form after it in its sentence raises nothing: the words after
-- the end form give the standard.
#guard comparisons (doc "The new tool is better than the old one.") = []
#guard comparisons (doc "It costs more, by a lot, than the old one.") = []
-- An end form in the next sentence, or in the next paragraph, gives no standard.
#guard comparisons (doc "The tool is better. Than what?") = [(3, 4, "trigger")]
#guard comparisons (doc "The tool is better.\n\nThan what?") = [(3, 4, "trigger")]
-- Of two comparatives before an end form, the second one has the standard. The first one
-- raises the question, and a reader gives the words of the standard.
#guard comparisons (doc "It is better and more simple than the old one.") = [(2, 3, "trigger")]
-- An end form raises no obligation of its own, and no silent place.
#guard ids (doc "Other than that, we agree.") = ["O:p01:UNIT:0"]
-- A narrow comparative raises the obligation only where the row of its word has one of its
-- parts of speech. Each other place of it is a silent place.
#guard comparisons (doc "We go further.") = [] &&
  silent (doc "We go further.") = [("CMP", 2, "further")]
#guard comparisons (tagged "We go further." [.pron, .verb, .adv, .punct]) = [(2, 3, "trigger")]
-- In a paragraph with a syntax annotation, a word with the comparative degree is a
-- comparative too. The obligation rests on the annotation.
#guard comparisons (featured "The tool is faster."
    [(.det, [], some 1, .det), (.noun, [], some 3, .nsubj), (.aux, [], some 3, .cop),
     (.adj, [("Degree", "Cmp")], none, .root), (.punct, [], some 3, .punct)]) =
  [(3, 4, "comparative")]
#guard (asked (featured "The tool is faster."
    [(.det, [], some 1, .det), (.noun, [], some 3, .nsubj), (.aux, [], some 3, .cop),
     (.adj, [("Degree", "Cmp")], none, .root), (.punct, [], some 3, .punct)])).bySyntax.contains
  "O:p01:CMP:3"
#guard comparisons (featured "It is faster than that."
    [(.pron, [], some 2, .nsubj), (.aux, [], some 2, .cop),
     (.adj, [("Degree", "Cmp")], none, .root), (.adp, [], some 4, .case),
     (.pron, [], some 2, .obl), (.punct, [], some 2, .punct)]) = []
-- A word with the comparative degree that is a form of the lexicon too has one obligation:
-- that of the form.
#guard comparisons (featured "We need more."
    [(.pron, [], some 1, .nsubj), (.verb, [], none, .root),
     (.adj, [("Degree", "Cmp")], some 1, .obj), (.punct, [], some 1, .punct)]) =
  [(2, 3, "trigger")]

/-! ## Examples -/

-- A form that introduces an example raises an obligation at its words: the question asks
-- for the general claim.
#guard ofKind .ex (doc "Some birds do not fly. Penguins, for example, swim.") =
  [(8, 10, "Which general claim does \"for example\" give an example of?")]
#guard ofKind .ex (doc "Birds such as penguins swim.") =
  [(1, 3, "Which general claim does \"such as\" give an example of?")]
-- A narrow form raises the obligation only where the row of its word has one of its parts
-- of speech. Each other place of it is a silent place.
#guard ofKind .ex (doc "Consider the penguin.") = [] &&
  silent (doc "Consider the penguin.") = [("EX", 0, "consider")]
#guard ofKind .ex (tagged "Consider the penguin." [.verb, .det, .noun, .punct]) =
  [(0, 1, "Which general claim does \"Consider\" give an example of?")]

/-! ## Quotations and citations -/

-- A quotation raises an obligation at its words: the words between two quotation marks.
#guard ofKind .quote (doc "Smith says \"the result is robust\" and goes on.") =
  [(3, 7, "Who is quoted here?")]
#guard ((gen (doc "She said \"no\" and \"never\".")).obligations.filter (·.kind == .quote)).map
    (fun obligation => (obligation.id, obligation.origin.name)) =
  [("O:p01:QUOTE:3", "quotation"), ("O:p01:QUOTE:7", "quotation")]
-- A block quotation is one quotation, and two marks with no word between them quote nothing.
#guard ofKind .quote (doc "> The result is robust.") = [(0, 5, "Who is quoted here?")]
#guard ofKind .quote (doc "He wrote \"\" there.") = []
-- A mark with no partner quotes nothing.
#guard ofKind .quote (doc "He said \"no and left.") = []

-- A sentence with a citation raises an obligation at its words, and the question names the
-- citation by its first key.
#guard ofKind .cite (doc "The result is robust [@smith2020]. We agree.") =
  [(0, 5, "Which claim of the text has the support of the citation @smith2020?")]
#guard ((gen (doc "The result is robust [@smith2020].")).obligations.filter
    (·.kind == .cite)).map (fun obligation => (obligation.id, obligation.origin.name)) =
  [("O:p01:CITE:0", "citation")]
-- The citations of one sentence have one obligation.
#guard (ofKind .cite (doc "It holds [@a1; @b2] in each case [@c3], as @d4 says.")).map (·.2.2) =
  ["Which claim of the text has the support of the citations @a1, @c3 and @d4?"]
-- A citation in brackets after the end of a sentence is of that sentence, and a key with no
-- brackets between two sentences is of the sentence after it.
#guard (ofKind .cite (doc "It holds. [@a1] @b2 says no.")).map (fun (start, stop, _) =>
    (start, stop)) = [(0, 3), (3, 6)]
-- A sentence with no citation raises nothing.
#guard ofKind .cite (doc "The result is robust.") = []
#guard citationNames ["a1"] = "the citation @a1" &&
  citationNames ["a1", "b2"] = "the citations @a1 and @b2"

/-! ## Technical terms -/

/-- The id and the term of each obligation of the kind `TERM` of a document. -/
def terms (document : Doc) : List (String × Option String) :=
  ((gen document).obligations.filter (·.kind == .term)).map fun obligation =>
    (obligation.id, obligation.origin.termKey)

/-- The document of a text where the reader `s1` gave each word of each paragraph a lemma.
The rows of a paragraph are one sentence with no verb. -/
def lemmatized (text : String) (lemmas : List (List String)) : Doc :=
  let blocks := segment text.toList
  Doc.of blocks lexicon <| (blocks.zip lemmas).map fun (block, own) =>
    let typed : List Row := (block.words.zip own).map fun (word, lemma) =>
      { word := word.index, sentence := 0, form := word.form, lemma, upos := .x, features := []
        head := if word.index == 0 then none else some 0
        relation := if word.index == 0 then .root else .dep }
    (block.id, { reader := "s1", rows := typed })

-- A word with the register `technical` raises a question at its first use in the document.
-- A later use raises nothing, and a word with another register raises nothing.
#guard ofKind .term (doc "Supervenience is a relation. Smith says that supervenience holds.") =
  [(0, 1, "In which sense does the text use the term \"Supervenience\"?")]
#guard terms (doc "It holds.\n\nThe premise holds.\n\nSo supervenience and the premise hold.") =
  [("O:p02:TERM:1", some "premise"), ("O:p03:TERM:1", some "supervenience")]
-- The lexicon raises the obligation: it has no trigger, and its source is the term.
#guard ((gen (doc "Supervenience holds.")).obligations.filter (·.kind == .term)).map
    (fun obligation => (obligation.origin.name, obligation.origin.triggerText, obligation.span))
  = [("term", none, ⟨0, 1⟩)]
-- With no syntax annotation, a term is a form: the form `premises` is no word of the lexicon.
#guard terms (doc "The premises hold. A premise holds.") = [("O:p01:TERM:5", some "premise")]
-- With a syntax annotation, the lemma of a word names its term, so two forms of one lemma
-- are one term. The first of these obligations rests on the annotation.
#guard terms (lemmatized "The premises hold. A premise holds."
    [["the", "premise", "hold", ".", "a", "premise", "hold", "."]]) =
  [("O:p01:TERM:1", some "premise")]
#guard (asked (lemmatized "The premises hold. A premise holds."
    [["the", "premise", "hold", ".", "a", "premise", "hold", "."]])).bySyntax.contains
  "O:p01:TERM:1"
-- The first use is the first one in the document: an annotation of an earlier paragraph can
-- take the question from a later paragraph.
#guard terms (lemmatized "The premises hold.\n\nA premise holds."
    [["the", "premise", "hold", "."], ["a", "premise", "hold", "."]]) =
  [("O:p01:TERM:1", some "premise")]
#guard terms (doc "The premises hold.\n\nA premise holds.") = [("O:p02:TERM:1", some "premise")]
-- An annotation adds the obligations of its paragraph that the document does not raise
-- without it: here the term of the lemma `premise`.
#guard (addedBySyntax (lemmatized "The premises hold.\n\nA premise holds."
    [["the", "premise", "hold", "."], ["a", "premise", "hold", "."]]) ⟨1⟩).map (·.id) =
  ["O:p01:TERM:1"]
#guard addedBySyntax (lemmatized "The premises hold.\n\nA premise holds."
    [["the", "premise", "hold", "."], ["a", "premise", "hold", "."]]) ⟨2⟩ = []
-- If the lexicon gives senses to a term, the text uses the term in more than one sense:
-- each use of the term raises a question, and the question names the senses.
#guard ofKind .term (Doc.of
    (segment "The premise holds. So the premise fails.\n\nSupervenience and a premise.".toList)
    { lexicon with senses := [("premise", ["given", "assumed", "shown"])] }) =
  [(1, 2, "In which sense does the text use the term \"premise\": given, assumed or shown?"),
   (6, 7, "In which sense does the text use the term \"premise\": given, assumed or shown?"),
   (0, 1, "In which sense does the text use the term \"Supervenience\"?"),
   (3, 4, "In which sense does the text use the term \"premise\": given, assumed or shown?")]
#guard ((gen (Doc.of (segment "The premise holds.".toList)
    { lexicon with senses := [("premise", ["given", "shown"])] })).obligations.filter
    (·.kind == .term)).map (fun obligation => (obligation.question, obligation.origin.senses)) =
  [("In which sense does the text use the term \"premise\": given or shown?", ["given", "shown"])]
-- A word with senses that is no technical term raises nothing.
#guard terms (Doc.of (segment "Smith holds it. Smith holds it.".toList)
    { lexicon with senses := [("smith", ["one", "two"])] }) = []
-- The obligations of some paragraphs are those of the document in these paragraphs.
#guard ((gen (doc "The premise holds.\n\nThe premise and supervenience hold.")).ofParas
    [⟨2⟩]).obligations.map (·.id) =
  ["O:p02:UNIT:0", "O:p02:TERM:3"]
-- They are in the order of the paragraphs that the caller names.
#guard ((gen (doc "The premise holds.\n\nThe premise and supervenience hold.")).ofParas
    [⟨2⟩, ⟨1⟩]).obligations.map (·.id) =
  ["O:p02:UNIT:0", "O:p02:TERM:3", "O:p01:UNIT:0", "O:p01:TERM:1"]

/-! ## Modal words and quantifiers -/

/-- A text with modal words and quantifiers. -/
def modal : String := "A few rules must change, and almost all of us have to agree. Few do."

-- A modal word raises the question of its kind of modality, at each of its words.
#guard ofKind .modal (doc modal) =
  [(3, 4, "Which kind of modality does \"must\" have?"),
   (11, 13, "Which kind of modality does \"have to\" have?")]
-- A quantifier raises the question of its force and of its domain. The trigger with the
-- most forms wins at a word, and no trigger of the kind starts inside its words.
#guard ofKind .quant (doc modal) =
  [(0, 2, "How many does \"A few\" say, and of which things?"),
   (7, 9, "How many does \"almost all\" say, and of which things?"),
   (15, 16, "How many does \"Few\" say, and of which things?")]
-- The kinds do not hide each other, and at one word they are in the order of the kinds.
#guard ids (doc "It must hold for every case.") =
  ["O:p01:UNIT:0", "O:p01:REF:0", "O:p01:SCOPE:0", "O:p01:MODAL:1", "O:p01:QUANT:4"]
-- The three quantifiers of the worked example (the specification, appendix C).
#guard (ofKind .quant (doc worked)).map (·.1) = [0, 12, 18]

/-! ## The kernel evaluates the generator -/

example : ids dogs = ["O:p01:UNIT:0", "O:p01:QUANT:0", "O:p01:UNIT:1"] := by decide +kernel
example : ids (doc "It must hold for every case.") =
    ["O:p01:UNIT:0", "O:p01:REF:0", "O:p01:SCOPE:0", "O:p01:MODAL:1", "O:p01:QUANT:4"] := by
  decide +kernel
example : ids (doc "It follows. So what?") =
    ["O:p01:UNIT:0", "O:p01:REF:0", "O:p01:UNIT:3", "O:p01:CONN:3", "O:p01:QUEST:3"] := by
  decide +kernel

example : (ids recalled, silent recalled) =
    (["O:p01:UNIT:0", "O:p01:REF:2", "O:p01:UNIT:3"], [("REF", 1, "that")]) := by
  decide +kernel

end BarocoTest.Oblig.Gen
