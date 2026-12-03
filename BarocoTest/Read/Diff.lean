import Baroco.Read.Diff

/-!
# Tests for `Baroco.Read.Diff`
-/

namespace BarocoTest.Read.Diff

open Baroco
open Baroco.Source
open Baroco.Oblig
open Baroco.Read

/-- A place of a paragraph. -/
def place (start stop : Nat) (para : Nat := 1) : Place := ⟨⟨para⟩, ⟨start, stop⟩⟩

/-- The paragraphs of the document of the tests, in text order. The paragraph 3 is before
the paragraph 2: a later version put a new paragraph between two others. -/
def order : List ParaId := [⟨1⟩, ⟨3⟩, ⟨2⟩]

/-! ## Places that share words -/

#guard (⟨0, 5⟩ : Span).shared ⟨3, 9⟩ = 2 && (⟨0, 5⟩ : Span).shared ⟨5, 9⟩ = 0
#guard (⟨0, 5⟩ : Span).shared ⟨7, 9⟩ = 0 && (⟨2, 4⟩ : Span).shared ⟨0, 9⟩ = 2
#guard (⟨3, 9⟩ : Span).size = 6 && (⟨3, 3⟩ : Span).size = 0
#guard (place 0 5).sharesWord (place 4 9) && !(place 0 5).sharesWord (place 5 9)
#guard !(place 0 5).sharesWord (place 0 5 2)
-- The share of the longer place: 4 of 5 words is 0.8, and 3 of 5 words is not.
#guard (place 0 5).sharesPart 4 5 (place 1 5) && !(place 0 5).sharesPart 4 5 (place 2 5)
#guard (place 0 4).sharesPart 1 2 (place 2 6) && !(place 0 4).sharesPart 1 2 (place 3 7)
#guard !(place 0 5).sharesPart 1 2 (place 0 5 2)
#guard !(place 3 3).sharesPart 1 2 (place 3 3)

/-! ## The mention of a chain that is nearest to a word -/

/-- The mentions of a chain, in the order of a reading: by the number of the paragraph. -/
def mentions : List Place := [place 2 3, place 9 11, place 4 5 2, place 0 1 3]

-- The nearest mention before a word is the last mention that starts before it, in text
-- order.
#guard nearestMention order mentions (place 12 13) false = some (place 9 11)
#guard nearestMention order mentions (place 9 10) false = some (place 2 3)
#guard nearestMention order mentions (place 2 3) false = none
#guard nearestMention order mentions (place 0 1 2) false = some (place 0 1 3)
#guard nearestMention order mentions (place 6 7 2) false = some (place 4 5 2)
-- For a cataphoric reference, it is the first mention that starts after the word.
#guard nearestMention order mentions (place 0 1) true = some (place 2 3)
#guard nearestMention order mentions (place 9 10) true = some (place 0 1 3)
#guard nearestMention order mentions (place 4 5 2) true = none
#guard nearestMention order [] (place 4 5) false = none

/-! ## The view of an answer to a reference -/

/-- A reader with the name `id`. -/
def reader (id : String) : Reader :=
  { id, role := .blind, independence := .fresh, saw := [.text, .words] }

/-- A reading with the chain `e1` of the mentions of the tests, and the chain `e2` with no
mention. -/
def withChains : Reading :=
  { reader := reader "b1"
    chains := [{ id := "e1", label := "the first cause", kind := .abstract, mentions },
               { id := "e2", label := "a thing", kind := .other, mentions := [] }] }

#guard refView order withChains (place 12 13) (.reference (.chain "e1")) =
  some (.words (place 9 11))
#guard refView order withChains (place 0 1) (.reference (.chain "e1") true) =
  some (.words (place 2 3))
-- A chain with no mention before the word gives no antecedent.
#guard refView order withChains (place 12 13) (.reference (.chain "e2")) = some .nothing
#guard refView order withChains (place 2 3) (.reference (.chain "e1")) = some .nothing
#guard refView order withChains (place 12 13) (.reference (.bound (place 3 4))) =
  some (.words (place 3 4))
#guard refView order withChains (place 12 13) (.reference (.discourse (place 0 6))) =
  some (.words (place 0 6))
#guard refView order withChains (place 12 13) (.reference .expletive) = some .expletive
#guard refView order withChains (place 12 13) (.reference .generic) = some .generic
-- A chain that the reading does not have, and a body of another kind, have no view.
#guard refView order withChains (place 12 13) (.reference (.chain "e9")) = none
#guard refView order withChains (place 12 13) .unrelated = none

-- Two views agree if they give the same type that names no words, or words that share one
-- word at least.
#guard (RefView.words (place 9 11)).agrees (.words (place 10 14))
#guard !(RefView.words (place 9 11)).agrees (.words (place 11 14))
#guard !(RefView.words (place 9 11)).agrees (.words (place 9 11 2))
#guard RefView.expletive.agrees .expletive && RefView.generic.agrees .generic
#guard RefView.nothing.agrees .nothing
#guard !RefView.expletive.agrees .generic && !RefView.nothing.agrees .expletive
#guard !(RefView.words (place 9 11)).agrees .nothing && !RefView.generic.agrees (.words (place 0 1))

/-! ## The answers of two readers to one obligation -/

/-- An obligation of a kind at a word of the first paragraph. -/
def obligation (kind : Kind) (word : Nat) : Obligation :=
  { kind, para := ⟨1⟩, span := ⟨word, word + 1⟩, question := "", origin := .trigger "x" }

/-- The parts in which two answers to an obligation of a kind at the word 12 differ. The two
readings have the chains of the tests. -/
def differ (kind : Kind) (first second : Answer) : Option (List String) :=
  answerDifferences order withChains withChains (obligation kind 12) first second

/-- An attribution to a holder with an endorsement and an extent. -/
def attr (holder : String) (endorse : Endorse) (start stop : Nat) : Answer :=
  .given (.attribution (Holder.parse holder) (place start stop) endorse)

-- A reference: the words of the two answers share a word, or the two types are the same.
#guard differ .ref (.given (.reference (.chain "e1"))) (.given (.reference (.bound (place 10 11))))
  = some []
#guard differ .ref (.given (.reference (.chain "e1"))) (.given (.reference (.bound (place 2 3))))
  = some ["referent"]
#guard differ .ref (.given (.reference .expletive)) (.given (.reference .expletive)) = some []
#guard differ .ref (.given (.reference .expletive)) (.given (.reference .generic)) =
  some ["referent"]
#guard differ .ref (.given (.reference (.chain "e1"))) (.given (.reference .generic)) =
  some ["referent"]
-- A connective: the same relation. The mode and the units of an inference are no part of the
-- comparison of the answers.
#guard differ .conn (.given (.inference ["u1"] "u2" .deductive))
    (.given (.inference ["v1", "v2"] "v3" .defeasible)) = some []
#guard differ .conn (.given (.inference ["u1"] "u2" .deductive))
    (.given (.relation .explanation [.unit "u1"] (.unit "u2"))) = some ["relation"]
#guard differ .conn (.given (.relation .contrast [.unit "u1"] (.unit "u2")))
    (.given (.relation .contrast [.words (place 0 2)] (.words (place 3 5)))) = some []
#guard differ .conn (.given .unrelated) (.given .unrelated) = some []
#guard differ .conn (.given .unrelated) (.given (.inference ["u1"] "u2" .deductive)) =
  some ["relation"]
-- A question: the same type.
#guard differ .quest (.given (.question none)) (.given (.question (some "u1"))) = some []
#guard differ .quest (.given (.question none)) (.given (.rhetorical "u1")) = some ["type"]
-- An attribution: the same holder, the same endorsement, and extents that share 0.8 of the
-- longer one.
#guard differ .attr (attr "smith" .neutral 2 12) (attr "smith" .neutral 2 10) = some []
#guard differ .attr (attr "smith" .neutral 2 12) (attr "smith" .neutral 2 9) = some ["extent"]
#guard differ .attr (attr "smith" .neutral 2 12) (attr "jones" .yes 2 12) =
  some ["holder", "endorse"]
#guard differ .attr (attr "smith" .neutral 2 12) (attr "author" .unclear 20 30) =
  some ["holder", "endorse", "extent"]
-- A reason for no answer agrees with the same reason, and not with an answer.
#guard differ .ref (.na .quoted) (.na .quoted) = some []
#guard differ .ref (.na .quoted) (.na .otherSense) = some ["reason"]
#guard differ .ref (.na .quoted) (.given (.reference .generic)) = some ["answer"]
#guard differ .attr (attr "smith" .neutral 2 12) (.na .quoted) = some ["answer"]
-- The other kinds have no rule of agreement.
#guard differ .back (.given (.pointer none)) (.given (.pointer none)) = none
#guard differ .stance (.given (.support [])) (.given (.support ["u1"])) = none
#guard differ .prom (.na .quoted) (.na .quoted) = none
#guard (Kind.all.filter hasRule) = [.ref, .conn, .attr, .quest]
-- An answer of another kind than its obligation has no comparison.
#guard differ .ref (.given .unrelated) (.given (.reference .generic)) = none
#guard differ .ref (.given (.reference (.chain "e9"))) (.given (.reference .generic)) = none

/-! ## The answers of two readings -/

/-- The obligations of the tests: a reference, a connective, an attribution, a question, a
back reference and a second reference. -/
def obligations : List Obligation :=
  [obligation .attr 1, obligation .conn 6, obligation .ref 12, obligation .back 14,
   obligation .quest 20, obligation .ref 25]

/-- An alternative with a status. -/
def alt (body : Body) (status : Status) : Alt := { body, status }

/-- The reading of the first reader. -/
def first : Reading :=
  { withChains with
    answers :=
      [(⟨⟨1⟩, .attr, 1⟩, attr "smith" .neutral 2 12),
       (⟨⟨1⟩, .conn, 6⟩, .given (.inference ["u1"] "u2" .deductive)),
       (⟨⟨1⟩, .ref, 12⟩, .given (.reference (.chain "e1"))),
       (⟨⟨1⟩, .back, 14⟩, .given (.pointer none) [alt (.pointer (some (.unit "u1"))) .live]),
       (⟨⟨1⟩, .quest, 20⟩, .given (.question none))] }

/-- The reading of the second reader: another holder, a remote alternative for the
connective, the same referent, and no answer to the back reference and to the question. -/
def second : Reading :=
  { withChains with
    reader := reader "b2"
    answers :=
      [(⟨⟨1⟩, .attr, 1⟩, attr "jones" .neutral 2 12),
       (⟨⟨1⟩, .conn, 6⟩, .given (.inference ["u1"] "u2" .defeasible) [alt .unrelated .remote]),
       (⟨⟨1⟩, .ref, 12⟩, .given (.reference (.bound (place 9 10)))),
       (⟨⟨1⟩, .ref, 25⟩, .given (.reference .generic) [alt (.reference .expletive) .live])] }

/-- The comparison of the two readings: for each obligation, its id, the parts that differ,
and the answers to "has an answer a live alternative?" and "is it contested?". -/
def compared : List (String × Option (List String) × Bool × Bool) :=
  (compareAnswers order obligations first second).map fun item =>
    (item.obligation.id, item.differ, item.isOpen, item.isContested)

-- One item for each obligation that a reader answers. An obligation is contested if the
-- answers differ, or if an answer has a live alternative: a remote alternative does not
-- count, and a live alternative counts for an answer that only one reader gives.
#guard compared =
  [("O:p01:ATTR:1", some ["holder"], false, true),
   ("O:p01:CONN:6", some [], false, false),
   ("O:p01:REF:12", some [], false, false),
   ("O:p01:BACK:14", none, true, true),
   ("O:p01:QUEST:20", none, false, false),
   ("O:p01:REF:25", none, true, true)]
#guard ((compareAnswers order obligations first second).map fun item =>
    (item.first.isSome, item.second.isSome)) =
  [(true, true), (true, true), (true, true), (true, false), (true, false), (false, true)]
-- An obligation that no reader answers is no item.
#guard (compareAnswers order obligations { reader := reader "b1" } { reader := reader "b2" }) = []

-- The agreement of a kind is the number of obligations with answers that agree, of those
-- that the two readers answer. A kind with no rule has no rate.
#guard rates (compareAnswers order obligations first second) =
  [{ kind := .ref, both := 1, agreed := 1 }, { kind := .conn, both := 1, agreed := 1 },
   { kind := .attr, both := 1, agreed := 0 }, { kind := .quest, both := 0, agreed := 0 }]
-- A reading agrees with itself in each answer, and its live alternatives stay contested.
#guard (rates (compareAnswers order obligations first first)).all fun rate =>
  rate.both == rate.agreed
#guard ((compareAnswers order obligations first first).filter (·.isContested)).map
    (·.obligation.id) = ["O:p01:BACK:14"]

/-! ## The kernel evaluates the comparison -/

example : (compareAnswers order obligations first second).map (·.isContested) =
    [true, false, false, true, false, true] := by decide +kernel
example : (rates (compareAnswers order obligations first second)).map (·.agreed) =
    [1, 1, 0, 0] := by decide +kernel

end BarocoTest.Read.Diff
