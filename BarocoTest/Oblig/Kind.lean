import Baroco.Oblig.Kind

/-!
# Tests for `Baroco.Oblig.Kind`
-/

namespace BarocoTest.Oblig.Kind

open Baroco.Oblig
open Baroco.Source

/-! ## The kinds of obligation -/

-- The kinds of this build, in the order of the specification, with their names in an id.
-- The kind `RANGE` is the last one: the specification does not have it.
#guard Kind.all.map (·.name) =
  ["UNIT", "REF", "CONN", "ATTR", "STANCE", "QUEST", "PROM", "BACK", "SCOPE", "MODAL", "QUANT",
   "NEGC", "TERM", "DEF", "CMP", "EX", "QUOTE", "CITE", "RANGE"]
#guard Kind.all.all fun kind => Kind.parse kind.name == some kind
-- A name is in upper case, and a name that is not in the list is no kind.
#guard Kind.parse "CONN" = some .conn && Kind.parse "conn" = none && Kind.parse "HEDGE" = none
#guard Kind.all.map (·.rank) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
-- A sentence raises the kinds `UNIT` and `QUEST`: they have no trigger forms. A register of
-- the lexicon raises the kind `TERM`, and a noun phrase of a syntax annotation raises the
-- kind `DEF`. A quotation raises the kind `QUOTE`, and a citation raises the kind `CITE`.
#guard (Kind.all.filter (·.hasTriggers)).map (·.name) =
  ["REF", "CONN", "ATTR", "STANCE", "PROM", "BACK", "SCOPE", "MODAL", "QUANT", "NEGC", "CMP",
   "EX", "RANGE"]
-- A sentence raises the kind `SCOPE` too: its forms are the scope-bearing words that a
-- sentence counts, with the modal words and the quantifiers. A negation with a correction
-- form after it raises the kind `NEGC`: its forms are the negations and the correction
-- forms. The start form of a range with an end form after it raises the kind `RANGE`, and
-- a comparative with no end form after it raises the kind `CMP`.
#guard (Kind.all.filter (·.raisesAtTrigger)).map (·.name) =
  ["REF", "CONN", "ATTR", "STANCE", "PROM", "BACK", "MODAL", "QUANT", "EX"]
#guard Kind.scopeBearing.map (·.name) = ["SCOPE", "MODAL", "QUANT"]

/-! ## The relations that a connective can signal -/

#guard Link.all.map (·.name) =
  ["inference", "explanation", "condition", "concession", "contrast", "temporal", "purpose",
   "elaboration", "instance", "restatement", "alternative", "addition", "none"]
#guard Link.all.all fun link => Link.parse link.name == some link
#guard Link.parse "none" = some .unrelated && Link.parse "reason" = none

/-! ## The answer of each kind -/

-- Each kind has one form of answer, with a name for the reader.
#guard Kind.all.map (·.answerType) =
  ["units", "reference", "relation", "attribution", "support", "question", "promise", "pointer",
   "order", "modality", "quantity", "denial", "sense", "definiteness", "standard", "instance",
   "source", "claim", "scale"]
-- A reader can say that the question of a kind does not apply, with a reason of the closed
-- list of the kind. Each sentence has a unit, so the kind `UNIT` has no such reason. A
-- connective with another sense has the relation `none`, which is an answer.
#guard Kind.all.map (fun kind => kind.naReasons.map (·.name)) =
  [[], ["other-sense", "quoted"], ["quoted"], ["other-sense", "quoted"],
   ["other-sense", "quoted"], ["quoted"], ["other-sense", "quoted"], ["other-sense", "quoted"],
   ["other-sense", "quoted"], ["other-sense", "quoted"], ["other-sense", "quoted"],
   ["other-sense", "quoted"], ["other-sense", "quoted"], ["other-sense", "quoted"],
   ["other-sense", "quoted"], ["other-sense", "quoted"], ["other-sense", "quoted"],
   ["other-sense", "quoted"], ["other-sense", "quoted"]]
#guard NaReason.all.all fun reason => NaReason.parse reason.name == some reason
#guard NaReason.parse "na" = none

/-! ## The obligation record -/

/-- An obligation of the kind `kind` at the words from `start` to `stop` of the paragraph
`p02`. -/
def at_ (kind : Kind) (start stop : Nat) (origin : Origin := .sentence) : Obligation :=
  { kind, para := ⟨2⟩, span := ⟨start, stop⟩, question := "What?", origin }

-- The key of an obligation has its paragraph, its kind and its first word, and the id is the
-- text of the key. A text is the id of a key if the key has exactly this text.
#guard (at_ .conn 6 7 (.trigger "so")).key = ⟨⟨2⟩, .conn, 6⟩
#guard Key.parse "O:p02:CONN:6" = some ⟨⟨2⟩, .conn, 6⟩
#guard Key.parse "O:p120:BACK:0" = some ⟨⟨120⟩, .back, 0⟩
#guard Key.parse "O:p01:SCOPE:0" = some ⟨⟨1⟩, .scope, 0⟩
#guard [at_ .conn 6 7, at_ .unit 0 5, at_ .back 120 122].all fun obligation =>
  Key.parse obligation.id == some obligation.key
#guard ["", "O:p02:CONN", "O:p02:CONN:6:1", "o:p02:CONN:6", "O:p2:CONN:6", "O:p02:conn:6",
        "O:p02:HEDGE:6", "O:p02:CONN:06", "O:p02:CONN:", "O:p02:CONN:x", "O:p02:CONN:6 ",
        "F-0001"].all fun text => Key.parse text == none
-- The keys of a paragraph are in the order of the words, and then of the kinds.
#guard (Key.mk ⟨1⟩ .conn 6).isBefore ⟨⟨1⟩, .unit, 7⟩ && (Key.mk ⟨1⟩ .unit 6).isBefore ⟨⟨1⟩, .conn, 6⟩
#guard (Key.mk ⟨1⟩ .back 9).isBefore ⟨⟨2⟩, .unit, 0⟩ && !(Key.mk ⟨1⟩ .conn 6).isBefore ⟨⟨1⟩, .conn, 6⟩
#guard !(Key.mk ⟨2⟩ .unit 0).isBefore ⟨⟨1⟩, .back, 9⟩

-- The id has the paragraph, the kind and the first word: it does not change when another
-- paragraph changes.
#guard (at_ .conn 6 7 (.trigger "so")).id = "O:p02:CONN:6"
#guard (at_ .unit 0 5).id = "O:p02:UNIT:0"
#guard (at_ .back 120 122).id = "O:p02:BACK:120"
-- What raised an obligation: a sentence, a clause of a syntax annotation, the subject of
-- such a clause, a comparative or a noun phrase of the annotation, a quotation, a citation,
-- a trigger, or a technical term.
#guard [Origin.sentence, .clause, .subject, .comparative, .phrase, .quotation, .citation,
        .trigger "so", .term "premise"].map (·.name) =
  ["sentence", "clause", "subject", "comparative", "phrase", "quotation", "citation",
   "trigger", "term"]
#guard (Origin.term "premise").termKey = some "premise" && (Origin.trigger "so").termKey = none
-- A term has the ids of its senses, if the lexicon gives it senses.
#guard (Origin.term "premise" ["given", "shown"]).senses = ["given", "shown"] &&
  (Origin.term "premise").senses = [] && (Origin.trigger "so").senses = []
-- Only an obligation of the kind `SCOPE` has items.
#guard (at_ .conn 6 7).items = []
#guard (Origin.trigger "it follows that").triggerText = some "it follows that" &&
  Origin.sentence.triggerText = none

/-! ## The kernel evaluates the closed lists -/

example : (Kind.parse "REF", Link.parse "inference") = (some .ref, some .inference) := by
  decide +kernel

example : ((at_ .conn 6 7).id, Kind.conn.naReasons.map (·.name)) =
    ("O:p02:CONN:6", ["quoted"]) := by
  decide +kernel

example : (Key.parse "O:p02:CONN:6", Key.parse "O:p02:CONN:06") = (some ⟨⟨2⟩, .conn, 6⟩, none) := by
  decide +kernel

end BarocoTest.Oblig.Kind
