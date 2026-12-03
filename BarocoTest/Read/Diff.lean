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
#guard (Kind.all.filter hasRule) = [.ref, .conn, .attr, .quest, .scope, .modal]
-- An answer of another kind than its obligation has no comparison.
#guard differ .ref (.given .unrelated) (.given (.reference .generic)) = none
#guard differ .ref (.given (.reference (.chain "e9"))) (.given (.reference .generic)) = none

-- Two answers about a modal word agree if they give the same kind of modality. The kind
-- `QUANT` has no rule: a domain is in the words of each reader.
#guard differ .modal (.given (.modality .deontic)) (.given (.modality .deontic)) = some []
#guard differ .modal (.given (.modality .deontic)) (.given (.modality .epistemic)) =
  some ["modality"]
#guard differ .modal (.given (.modality .other)) (.na .otherSense) = some ["answer"]
#guard differ .modal (.given (.modality .other)) (.given .unrelated) = none
-- Two answers about an order of scope agree if they give the same order of the same items.
#guard differ .scope (.given (.order [0, 3])) (.given (.order [0, 3])) = some []
#guard differ .scope (.given (.order [0, 3])) (.given (.order [3, 0])) = some ["order"]
#guard differ .scope (.given (.order [0, 3, 5])) (.given (.order [0, 3])) = some ["order"]
#guard differ .scope (.given (.order [0, 3])) (.na .otherSense) = some ["answer"]
#guard differ .scope (.given (.order [0, 3])) (.given (.modality .other)) = none
#guard differ .quant (.given (.quantity .every "events")) (.given (.quantity .most "events")) =
  none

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
   { kind := .attr, both := 1, agreed := 0 }, { kind := .quest, both := 0, agreed := 0 },
   { kind := .scope, both := 0, agreed := 0 }, { kind := .modal, both := 0, agreed := 0 }]
-- A reading agrees with itself in each answer, and its live alternatives stay contested.
#guard (rates (compareAnswers order obligations first first)).all fun rate =>
  rate.both == rate.agreed
#guard ((compareAnswers order obligations first first).filter (·.isContested)).map
    (·.obligation.id) = ["O:p01:BACK:14"]

/-! ## The units of two readings -/

/-- A unit of the first paragraph that the author asserts. -/
def unit (id : String) (start stop : Nat) (para : Nat := 1) : TextUnit :=
  { id, place := place start stop para, force := .assert, holder := .author, ctx := .root }

-- Two places align if they share one half of the longer one at least.
#guard aligns (place 0 10) (place 5 12) && !aligns (place 0 10) (place 6 12)
#guard aligns (place 0 4) (place 0 8) && !aligns (place 0 3) (place 0 8)
#guard !aligns (place 0 10) (place 0 10 2)

-- The unit that aligns best with a place shares the most words with it. Of two such units,
-- it is the first one.
#guard (bestAligned (place 0 10) [unit "v1" 0 5, unit "v2" 0 9, unit "v3" 4 12]).map (·.id) =
  some "v2"
#guard (bestAligned (place 0 10) [unit "v1" 0 6, unit "v2" 4 10]).map (·.id) = some "v1"
#guard (bestAligned (place 0 10) [unit "v1" 0 4, unit "v2" 0 10 2]).map (·.id) = none

/-- The units of the first reader: three sentences of the first paragraph, and a unit of the
third paragraph. -/
def firstUnits : Reading :=
  { reader := reader "b1"
    units := [unit "u1" 0 6, unit "u2" 6 14, { unit "u3" 14 20 with force := .suppose },
              unit "u4" 0 5 3] }

/-- The units of the second reader. The second sentence is two units, the third one is the
view of an opponent, and the reader reads the second paragraph and not the third one. -/
def secondUnits : Reading :=
  { reader := reader "b2"
    units := [unit "v1" 0 6, unit "v2" 6 9, unit "v3" 9 14,
              { unit "v4" 14 20 with force := .report, holder := .named "smith" },
              unit "v5" 0 4 2] }

/-- The comparison of the units of the two readers: the ids of each pair with the parts that
differ, and the ids of the units with no aligned unit. -/
def unitDiff (first second : Reading) :
    List (String × String × List String) × List String × List String :=
  let found := compareUnits first second
  (found.pairs.map fun pair => (pair.first.id, pair.second.id, pair.differ),
   found.firstOnly.map (·.id), found.secondOnly.map (·.id))

-- Aligned units agree if they have the same force and the same holder. The comparison is
-- for the paragraphs that the two readers read: the units of another paragraph are no part
-- of it. A unit with no aligned unit is in no pair.
#guard unitDiff firstUnits secondUnits =
  ([("u1", "v1", []), ("u2", "v3", []), ("u3", "v4", ["force", "holder"])], [], ["v2"])
-- The comparison finds the same pairs from the two sides.
#guard unitDiff secondUnits firstUnits =
  ([("v1", "u1", []), ("v3", "u2", []), ("v4", "u3", ["force", "holder"])], ["v2"], [])
#guard unitDiff firstUnits firstUnits =
  ([("u1", "u1", []), ("u2", "u2", []), ("u3", "u3", []), ("u4", "u4", [])], [], [])
-- A unit inside another unit can align with a unit that the outer unit aligns with too.
#guard unitDiff { reader := reader "b1", units := [unit "u1" 0 10, unit "u2" 0 6] }
    { reader := reader "b2", units := [unit "v1" 0 10] } =
  ([("u1", "v1", []), ("u2", "v1", [])], [], [])
#guard unitDiff { reader := reader "b1" } secondUnits = ([], [], [])

/-! ## The steps of two readings -/

/-- A step that the text does not signal. -/
def step (id : String) (prems : List String) (concl : String) : Arg.Step :=
  { id, prems, concl, mode := .deductive, marker := none, ctx := .root }

/-- The first reader with a map. Each of its first three units expresses a proposition, and
no unit expresses the proposition `AX`. Two steps have the conclusion `A2`. -/
def firstSteps : Reading :=
  { firstUnits with
    units := [{ unit "u1" 0 6 with props := ["A1"] }, { unit "u2" 6 14 with props := ["A2"] },
              { unit "u3" 14 20 with force := .suppose, props := ["A3"] }, unit "u4" 0 5 3]
    map := { props := ["A1", "A2", "A3", "AX"].map fun id => { id, gloss := id }
             steps := [step "s1" ["A1"] "A2", step "s2" ["A1", "A3"] "A2",
                       step "s3" ["AX"] "A3"] } }

/-- The second reader with a map: the unit `v3` aligns with the unit `u2` of the first
reader, and the unit `v4` with the unit `u3`. -/
def secondSteps : Reading :=
  { secondUnits with
    units := [{ unit "v1" 0 6 with props := ["B1"] }, unit "v2" 6 9,
              { unit "v3" 9 14 with props := ["B2"] },
              { unit "v4" 14 20 with force := .report, holder := .named "smith", props := ["B3"] },
              unit "v5" 0 4 2]
    map := { props := ["B1", "B2", "B3"].map fun id => { id, gloss := id }
             steps := [step "t1" ["B1"] "B2", step "t2" ["B1"] "B3"] } }

-- Two propositions of two readers align if a unit of the one aligns with a unit of the
-- other. A proposition that no unit expresses aligns with nothing.
#guard propsAlign firstSteps secondSteps "A1" "B1" && propsAlign firstSteps secondSteps "A2" "B2"
#guard !propsAlign firstSteps secondSteps "A2" "B1" && !propsAlign firstSteps secondSteps "AX" "B1"
#guard (firstSteps.expressing "A2").map (·.id) = ["u2"] && firstSteps.expressing "AX" = []
-- The sets of premises of two steps are equal if each premise of a step aligns with a
-- premise of the other step.
#guard premisesAgree firstSteps secondSteps (step "s1" ["A1"] "A2") (step "t1" ["B1"] "B2")
#guard !premisesAgree firstSteps secondSteps (step "s2" ["A1", "A3"] "A2") (step "t1" ["B1"] "B2")
#guard !premisesAgree firstSteps secondSteps (step "s1" ["A1"] "A2") (step "t" ["B1", "B3"] "B2")
#guard !premisesAgree firstSteps secondSteps (step "s3" ["AX"] "A3") (step "t2" ["B1"] "B3")
#guard premisesAgree firstSteps secondSteps (step "s" [] "A2") (step "t" [] "B2")
-- Each step is in a pair with its partner: of the steps of the other reader whose conclusion
-- aligns with its conclusion, the first one with the same premises, or the first one.
#guard (compareSteps firstSteps secondSteps).map (fun pair => (pair.first.id, pair.second.id)) =
  [("s1", "t1"), ("s2", "t1"), ("s3", "t2")]
#guard (compareSteps secondSteps firstSteps).map (fun pair => (pair.first.id, pair.second.id)) =
  [("t1", "s1"), ("t2", "s3"), ("t1", "s2")]
-- A step whose conclusion aligns with no conclusion of the other reader is in no pair, and a
-- reading with no map has no step.
#guard (compareSteps { firstSteps with map := { firstSteps.map with steps := [step "s4" ["A2"] "A1"] } }
    secondSteps).map (fun pair => (pair.first.id, pair.second.id)) = []
#guard compareSteps firstUnits secondSteps = [] && compareSteps firstSteps secondUnits = []

/-! ## The thesis of two readings -/

/-- A reading with the units of the first reader and a gist with a thesis. -/
def withThesis (thesis : Option String) : Reading :=
  { firstUnits with gist := some { thesis, supports := [], unargued := [] } }

-- A reading with a gist says where the thesis is, or that the reader can name none. A
-- reading with no gist says nothing about the thesis.
#guard (withThesis (some "u2")).thesisPlace = some (some (place 6 14))
#guard (withThesis none).thesisPlace = some none
#guard firstUnits.thesisPlace = none
-- Two readers agree if their thesis units align, or if the two can name no thesis.
#guard thesisAgrees (some (place 6 14)) (some (place 9 14))
#guard !thesisAgrees (some (place 6 14)) (some (place 14 20))
#guard thesisAgrees none none && !thesisAgrees (some (place 6 14)) none

/-! ## The kernel evaluates the comparison -/

example : (compareAnswers order obligations first second).map (·.isContested) =
    [true, false, false, true, false, true] := by decide +kernel
example : (rates (compareAnswers order obligations first second)).map (·.agreed) =
    [1, 1, 0, 0, 0, 0] := by decide +kernel
example : (compareUnits firstUnits secondUnits).pairs.map (·.differ) =
    [[], [], ["force", "holder"]] := by decide +kernel
example : thesisAgrees (withThesis (some "u2")).thesisPlace.join (some (place 9 14)) := by
  decide +kernel

end BarocoTest.Read.Diff
