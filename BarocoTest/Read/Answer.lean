import Baroco.Read.Answer

/-!
# Tests for `Baroco.Read.Answer`
-/

namespace BarocoTest.Read.Answer

open Baroco.Read
open Baroco.Oblig
open Baroco.Source

/-! ## The closed lists of an answer -/

#guard Status.all.map (·.name) = ["live", "remote"]
#guard Status.all.all fun status => Status.parse status.name == some status
#guard Mode.all.map (·.name) = ["deductive", "defeasible"]
#guard Mode.all.all fun mode => Mode.parse mode.name == some mode
#guard Endorse.all.map (·.name) = ["yes", "no", "neutral", "unclear"]
#guard Endorse.all.all fun endorse => Endorse.parse endorse.name == some endorse
#guard Status.parse "open" = none && Mode.parse "inductive" = none && Endorse.parse "maybe" = none

-- The kinds of modality and the forces of a quantifier are closed lists.
#guard Modality.all.map (·.name) = ["epistemic", "deontic", "alethic", "ability", "other"]
#guard Modality.all.all fun which => Modality.parse which.name == some which
#guard Quantity.all.map (·.name) = ["all", "most", "typical", "some", "kind"]
#guard Quantity.all.all fun force => Quantity.parse force.name == some force
#guard Modality.parse "moral" = none && Quantity.parse "none" = none

-- A holder is one of four words, or the id of an opponent or of a source.
#guard Holder.words.map (·.name) = ["author", "reader", "hypothetical", "common"]
#guard Holder.words.all fun holder => Holder.parse holder.name == holder
#guard Holder.parse "smith2020" = .named "smith2020" && (Holder.named "humean").name = "humean"

/-! ## The kind of an answer -/

/-- A place in the first paragraph. -/
def place (start stop : Nat) : Place := ⟨⟨1⟩, ⟨start, stop⟩⟩

/-- One answer of each form. -/
def bodies : List Body :=
  [.reference (.chain "e1"), .reference (.bound (place 16 17)) (cataphoric := true),
   .reference .expletive, .reference (.discourse (place 0 6)), .reference .generic,
   .inference ["u1"] "u2" .deductive, .relation .condition [.words (place 16 20)] (.unit "u3"),
   .unrelated, .attribution (.named "smith2020") (place 0 9) .neutral, .support ["u1"],
   .question (some "u4"), .rhetorical "u2", .promise "an argument" .outside,
   .pointer (some (.unit "u1")), .order [0, 3], .modality .deontic, .quantity .typical "events",
   .denial (some "u2"), .denial none, .defined "u3", .background, .sense "given",
   .definite .unique, .definite (.bridging (place 0 2)), .definite .familiar,
   .compared (.words (place 0 2)), .compared (.gloss "the old tool"),
   .instanceOf (some "u1"), .instanceOf none, .quoted (some "smith2020"), .quoted none,
   .cited (some "u1"), .cited none, .range (some "size"), .range none]

-- Each form of answer is for one kind of obligation. No form is for the kind `UNIT`: the
-- units of a reading answer it.
#guard bodies.map (·.kind.name) =
  ["REF", "REF", "REF", "REF", "REF", "CONN", "CONN", "CONN", "ATTR", "STANCE", "QUEST",
   "QUEST", "PROM", "BACK", "SCOPE", "MODAL", "QUANT", "NEGC", "NEGC",
   "TERM", "TERM", "TERM", "DEF", "DEF", "DEF", "CMP", "CMP", "EX", "EX", "QUOTE", "QUOTE",
   "CITE", "CITE", "RANGE", "RANGE"]
#guard (Kind.all.filter fun kind => !bodies.any (·.kind == kind)).map (·.name) = ["UNIT"]

-- The name of the way in which a word refers.
#guard [Referent.chain "e1", .bound (place 16 17), .expletive, .discourse (place 0 6),
        .generic].map (·.name) = ["chain", "bound", "expletive", "discourse", "generic"]

-- An answer is a reason for no answer, or a body with alternatives.
#guard (Answer.given (.reference .generic)
    [{ body := .reference (.chain "e1"), status := .live }]).alternatives.map (·.status) = [.live]
#guard (Answer.na .quoted).alternatives = [] && (Answer.given .unrelated).alternatives = []
#guard (Answer.given .unrelated).body = some .unrelated && (Answer.na .quoted).body = none

-- The answer to a denial names the unit that puts the denied claim forward, if a unit does.
-- An order of scope names words of its sentence, and no unit.
#guard (Body.denial (some "u2")).units = ["u2"] && (Body.denial none).units = []
#guard (Body.order [0, 3]).units = [] && (Body.order [0, 3]).places = []
-- The answer to a term names the unit that defines it, or it says that the term is background.
#guard (Body.defined "u3").units = ["u3"] && Body.background.units = [] &&
  (Body.sense "given").units = []

/-! ## The kernel evaluates the closed lists -/

example : (Holder.parse "common", Holder.parse "kant1781", Mode.parse "deductive") =
    (.common, .named "kant1781", some .deductive) := by
  decide +kernel

end BarocoTest.Read.Answer
