import Baroco.Oblig.Gen

/-!
# Tests for `Baroco.Oblig.Gen`
-/

namespace BarocoTest.Oblig.Gen

open Baroco
open Baroco.Source
open Baroco.Syntax
open Baroco.Oblig

/-- The lexicon of the tests: triggers of the kind `REF`, of which `that` and `one` are
narrow. -/
def lexicon : Lexicon :=
  { classes := []
    triggers := [{ kind := .ref, forms := ["it"] }, { kind := .ref, forms := ["this"] },
                 { kind := .ref, forms := ["the", "former"] },
                 { kind := .ref, forms := ["that"], narrow := [.pron, .det] },
                 { kind := .ref, forms := ["one"], narrow := [.pron] }] }

/-- The document of a text, with no syntax annotation. -/
def doc (text : String) : Doc := Doc.of (segment text.toList) lexicon

/-- The ids of the obligations of a document. -/
def ids (document : Doc) : List String := (gen document).obligations.map (·.id)

/-- The paragraph of the worked example of the specification, appendix C. -/
def worked : String :=
  "Every event has a cause. So there is something that caused every event. " ++
  "If something caused every event, it existed before anything else. " ++
  "Therefore something existed before anything else."

/-! ## The worked example -/

-- Each of the four sentences raises a unit, and the pronoun `it` raises a reference. The
-- obligations are in text order.
#guard ids (doc worked) =
  ["O:p01:UNIT:0", "O:p01:UNIT:6", "O:p01:UNIT:15", "O:p01:REF:21", "O:p01:UNIT:27"]
-- The form `that` is narrow: with no syntax annotation it raises nothing, and the result
-- has its place.
#guard ((gen (doc worked)).silent.map fun place =>
    (place.kind.name, place.para.toString, place.span.start, place.span.stop, place.trigger)) =
  [("REF", "p01", 10, 11, "that")]
-- An obligation has the words that raise it, its question, and what raised it.
#guard ((gen (doc worked)).obligations.map fun obligation =>
    (obligation.span.start, obligation.span.stop, obligation.origin.name)) =
  [(0, 6, "sentence"), (6, 15, "sentence"), (15, 27, "sentence"), (21, 22, "trigger"),
   (27, 34, "sentence")]
#guard ((gen (doc worked)).obligations.filter (·.kind == .ref)).map
    (fun obligation => (obligation.question, obligation.origin.triggerText)) =
  [("What does \"it\" refer to?", some "it")]
#guard (((gen (doc worked)).obligations.filter (·.kind == .unit)).map (·.question)).eraseDups =
  ["What does this sentence say, with what force, and who says it?"]

-- Each kind has its question. The question of a trigger quotes the words of the text.
#guard Kind.all.map (question · "so") =
  ["What does this sentence say, with what force, and who says it?",
   "What does \"so\" refer to?",
   "Which relation does \"so\" signal, and between which units?",
   "Whose view does \"so\" introduce, how far does the view extend, and does the author " ++
     "endorse it?",
   "What in the text supports the claim that \"so\" marks?",
   "Is this a real question, and where does the text answer it?",
   "What does \"so\" promise, and where does the text deliver it?",
   "What does \"so\" point at?"]

/-! ## Sentences -/

-- A sentence that ends in a question mark raises a question too, after its unit.
#guard ids (doc "It follows. So what? We ask.") =
  ["O:p01:UNIT:0", "O:p01:REF:0", "O:p01:UNIT:3", "O:p01:QUEST:3", "O:p01:UNIT:6"]
#guard (((gen (doc "So what?")).obligations.filter (·.kind == .quest)).map fun obligation =>
    (obligation.span.start, obligation.span.stop, obligation.question)) =
  [(0, 3, "Is this a real question, and where does the text answer it?")]
-- The id of an obligation has its paragraph, so another paragraph does not change it.
#guard ids (doc "We ask.\n\nIt follows.") = ["O:p01:UNIT:0", "O:p02:UNIT:0", "O:p02:REF:0"]
#guard ids (doc "One more.\n\nWe ask.\n\nIt follows.") =
  ["O:p01:UNIT:0", "O:p02:UNIT:0", "O:p03:UNIT:0", "O:p03:REF:0"]
-- Words with no letter and no digit say nothing: they raise no unit and no question.
#guard ids (doc "?!") = [] && ids (doc "") = []
-- A heading and a list item have words, so each raises a unit.
#guard ids (doc "# The claim\n\n- A point") = ["O:p01:UNIT:0", "O:p02:UNIT:0"]

/-! ## Triggers -/

-- A trigger of two forms raises one obligation at its two words, and the question quotes
-- the words of the text.
#guard ((gen (doc "The former holds.")).obligations.filter (·.kind == .ref)).map
    (fun obligation => (obligation.id, obligation.span.stop, obligation.question)) =
  [("O:p01:REF:0", 2, "What does \"The former\" refer to?")]
-- Each match of a trigger raises an obligation, also in one sentence.
#guard (ids (doc "It holds this and it holds.")).filter (·.endsWith "UNIT:0" == false) =
  ["O:p01:REF:0", "O:p01:REF:2", "O:p01:REF:4"]
-- A word in a token of two words can be a trigger.
#guard ids (doc "It's so.") = ["O:p01:UNIT:0", "O:p01:REF:0"]

/-! ## Narrow triggers and the syntax annotation -/

/-- The document of `We know that one holds.` where the reader `s1` gave the words the parts
of speech `tags`. -/
def tagged (tags : List Upos) : Doc :=
  let blocks := segment "We know that one holds.".toList
  Doc.of blocks lexicon <| blocks.map fun block =>
    (block.id, { reader := "s1", rows := (block.words.zip tags).map fun (word, upos) =>
      { word := word.index, sentence := 0, form := word.form, lemma := word.form, upos
        features := [], head := if word.index == 1 then none else some 1
        relation := if word.index == 1 then .root else .dep } })

-- A narrow trigger raises an obligation where the row of its word has one of its parts of
-- speech. Each other place of the form is in the list of the silent places.
#guard (fun raised : Raised => (raised.obligations.map (·.id), raised.silent.map (·.trigger)))
    (gen (tagged [.pron, .verb, .sconj, .pron, .verb, .punct])) =
  (["O:p01:UNIT:0", "O:p01:REF:3"], ["that"])
#guard (fun raised : Raised => (raised.obligations.map (·.id), raised.silent.map (·.trigger)))
    (gen (tagged [.pron, .verb, .pron, .num, .verb, .punct])) =
  (["O:p01:UNIT:0", "O:p01:REF:2"], ["one"])
#guard (fun raised : Raised => (raised.obligations.map (·.id), raised.silent.map (·.trigger)))
    (gen (doc "We know that one holds.")) = (["O:p01:UNIT:0"], ["that", "one"])

/-! ## The kernel evaluates the generator -/

example : ids (doc "It follows. So what?") =
    ["O:p01:UNIT:0", "O:p01:REF:0", "O:p01:UNIT:3", "O:p01:QUEST:3"] := by
  decide +kernel

end BarocoTest.Oblig.Gen
