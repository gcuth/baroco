import Baroco.Oblig.Kind

/-!
# Tests for `Baroco.Oblig.Kind`
-/

namespace BarocoTest.Oblig.Kind

open Baroco.Oblig
open Baroco.Source

/-! ## The kinds of obligation -/

-- The kinds of this build, in the order of the specification, with their names in an id.
#guard Kind.all.map (·.name) =
  ["UNIT", "REF", "CONN", "ATTR", "STANCE", "QUEST", "PROM", "BACK"]
#guard Kind.all.all fun kind => Kind.parse kind.name == some kind
-- A name is in upper case, and a kind of a later milestone is no kind of this build.
#guard Kind.parse "CONN" = some .conn && Kind.parse "conn" = none && Kind.parse "SCOPE" = none
-- A sentence raises the kinds `UNIT` and `QUEST`: they have no trigger forms.
#guard (Kind.all.filter (·.hasTriggers)).map (·.name) =
  ["REF", "CONN", "ATTR", "STANCE", "PROM", "BACK"]

/-! ## The relations that a connective can signal -/

#guard Link.all.map (·.name) =
  ["inference", "explanation", "condition", "concession", "contrast", "temporal", "purpose",
   "elaboration", "instance", "restatement", "alternative", "addition", "none"]
#guard Link.all.all fun link => Link.parse link.name == some link
#guard Link.parse "none" = some .unrelated && Link.parse "reason" = none

/-! ## The answer of each kind -/

-- Each kind has one form of answer, with a name for the reader.
#guard Kind.all.map (·.answerType) =
  ["units", "reference", "relation", "attribution", "support", "question", "promise", "pointer"]
-- A reader can say that the question of a kind does not apply, with a reason of the closed
-- list of the kind. Each sentence has a unit, so the kind `UNIT` has no such reason. A
-- connective with another sense has the relation `none`, which is an answer.
#guard Kind.all.map (fun kind => kind.naReasons.map (·.name)) =
  [[], ["other-sense", "quoted"], ["quoted"], ["other-sense", "quoted"],
   ["other-sense", "quoted"], ["quoted"], ["other-sense", "quoted"], ["other-sense", "quoted"]]
#guard NaReason.all.all fun reason => NaReason.parse reason.name == some reason
#guard NaReason.parse "na" = none

/-! ## The obligation record -/

/-- An obligation of the kind `kind` at the words from `start` to `stop` of the paragraph
`p02`. -/
def at_ (kind : Kind) (start stop : Nat) (origin : Origin := .sentence) : Obligation :=
  { kind, para := ⟨2⟩, span := ⟨start, stop⟩, question := "What?", origin }

-- The id has the paragraph, the kind and the first word: it does not change when another
-- paragraph changes.
#guard (at_ .conn 6 7 (.trigger "so")).id = "O:p02:CONN:6"
#guard (at_ .unit 0 5).id = "O:p02:UNIT:0"
#guard (at_ .back 120 122).id = "O:p02:BACK:120"
-- What raised an obligation: a sentence, a clause of a syntax annotation, or a trigger.
#guard [Origin.sentence, .clause, .trigger "so"].map (·.name) = ["sentence", "clause", "trigger"]
#guard (Origin.trigger "it follows that").triggerText = some "it follows that" &&
  Origin.sentence.triggerText = none

/-! ## The kernel evaluates the closed lists -/

example : (Kind.parse "REF", Link.parse "inference") = (some .ref, some .inference) := by
  decide +kernel

example : ((at_ .conn 6 7).id, Kind.conn.naReasons.map (·.name)) =
    ("O:p02:CONN:6", ["quoted"]) := by
  decide +kernel

end BarocoTest.Oblig.Kind
