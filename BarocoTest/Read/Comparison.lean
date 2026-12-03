import Baroco.Read.Comparison

/-!
# Tests for `Baroco.Read.Comparison`
-/

namespace BarocoTest.Read.Comparison

open Baroco
open Baroco.Source
open Baroco.Oblig
open Baroco.Read

/-- The blocks of the tests. The first paragraph has 13 words, and the second one has 9. -/
def blocks : List Block :=
  segment ("Smith argues that the mind is a machine. So it thinks.\n\n" ++
    "This view has critics. Are they right?").toList

/-- A place of a paragraph. -/
def place (start stop : Nat) (para : Nat := 1) : Place := ⟨⟨para⟩, ⟨start, stop⟩⟩

/-- An obligation of a kind at some words of a paragraph. -/
def obligation (kind : Kind) (start stop : Nat) (para : Nat := 1) : Obligation :=
  { kind, para := ⟨para⟩, span := ⟨start, stop⟩, question := "", origin := .trigger "x" }

/-- The obligations of the document, in text order. -/
def obligations : List Obligation :=
  [obligation .attr 1 2, obligation .conn 9 10, obligation .ref 10 11, obligation .ref 0 1 2,
   obligation .quest 5 9 2, obligation .ref 6 7 2]

/-- A unit that the author asserts. -/
def unit (id : String) (start stop : Nat) (para : Nat := 1) : TextUnit :=
  { id, place := place start stop para, force := .assert, holder := .author, ctx := .root }

/-- A reader with a name. -/
def reader (id : String) : Reader :=
  { id, role := .blind, independence := .fresh, saw := [.text, .words] }

/-- The reading of the first reader: the first sentence reports the view of Smith, and the
word `This` points at this view or, as a live alternative, at the mind. -/
def first : Reading :=
  { reader := reader "b1"
    chains := [{ id := "m1", label := "the mind", kind := .object, mentions := [place 3 5] },
               { id := "k1", label := "the critics", kind := .group, mentions := [place 3 4 2] }]
    units := [{ unit "u1" 0 8 with force := .report, holder := .named "smith",
                                   endorse := some .neutral },
              unit "u2" 9 12, unit "u3" 0 4 2, { unit "u4" 5 8 2 with force := .question }]
    answers :=
      [(⟨⟨1⟩, .attr, 1⟩, .given (.attribution (.named "smith") (place 2 8) .neutral)),
       (⟨⟨1⟩, .conn, 9⟩, .given (.inference ["u1"] "u2" .deductive)),
       (⟨⟨1⟩, .ref, 10⟩, .given (.reference (.chain "m1"))),
       (⟨⟨2⟩, .ref, 0⟩, .given (.reference (.discourse (place 2 8)))
          [{ body := .reference (.chain "m1"), status := .live }]),
       (⟨⟨2⟩, .quest, 5⟩, .given (.question none)),
       (⟨⟨2⟩, .ref, 6⟩, .given (.reference (.chain "k1")))]
    gist := some { thesis := some "u2", supports := ["u1"], unargued := [] } }

/-- The reading of the second reader: the author asserts the first sentence, the word `it`
is Smith, the connective gives an explanation, and the question is rhetorical. -/
def second : Reading :=
  { reader := reader "b2"
    chains := [{ id := "s1", label := "Smith", kind := .person, mentions := [place 0 1] },
               { id := "c1", label := "critics", kind := .group, mentions := [place 3 4 2] }]
    units := [unit "v1" 0 8, unit "v2" 9 12, unit "v3" 0 4 2,
              { unit "v4" 5 8 2 with force := .question }]
    answers :=
      [(⟨⟨1⟩, .attr, 1⟩, .given (.attribution (.named "smith") (place 2 8) .neutral)),
       (⟨⟨1⟩, .conn, 9⟩, .given (.relation .explanation [.unit "v1"] (.unit "v2"))),
       (⟨⟨1⟩, .ref, 10⟩, .given (.reference (.chain "s1"))),
       (⟨⟨2⟩, .ref, 0⟩, .given (.reference (.discourse (place 0 8)))),
       (⟨⟨2⟩, .quest, 5⟩, .given (.rhetorical "v2")),
       (⟨⟨2⟩, .ref, 6⟩, .given (.reference (.chain "c1")))]
    gist := some { thesis := some "v3", supports := [], unargued := [] } }

/-- For each item of a comparison: its kind, its topic, the parts that differ, and the
answer to "is it contested?". -/
def outline (comparison : Comparison) : List (String × String × Option (List String) × Bool) :=
  comparison.items.map fun item => (item.kind, item.topic, item.differ, item.isContested)

/-! ## Two readings -/

/-- The comparison of the two readings. -/
def both : Comparison := compareReadings blocks obligations first second

#guard (both.first, both.second) = ("b1", "b2")
-- The items are the answers in the order of the obligations, then the pairs of aligned
-- units, and then the thesis.
#guard outline both =
  [("ATTR", "the answer to O:p01:ATTR:1", some [], false),
   ("CONN", "the answer to O:p01:CONN:9", some ["relation"], true),
   ("REF", "the answer to O:p01:REF:10", some ["referent"], true),
   ("REF", "the answer to O:p02:REF:0", some [], true),
   ("QUEST", "the answer to O:p02:QUEST:5", some ["type"], true),
   ("REF", "the answer to O:p02:REF:6", some [], false),
   ("UNIT", "the units u1 and v1", some ["force", "holder"], true),
   ("UNIT", "the units u2 and v2", some [], false),
   ("UNIT", "the units u3 and v3", some [], false),
   ("UNIT", "the units u4 and v4", some [], false),
   ("THESIS", "the thesis", some ["thesis"], true)]
-- An item points at the words of its obligation, of the unit of the first side, or of the
-- thesis of the first side.
#guard both.items.map (·.place) =
  [some (place 1 2), some (place 9 10), some (place 10 11), some (place 0 1 2),
   some (place 5 9 2), some (place 6 7 2), some (place 0 8), some (place 9 12),
   some (place 0 4 2), some (place 5 8 2), some (place 9 12)]
-- What each side says is text with the words of the places.
#guard (both.items.map fun item => (item.first, item.second)).take 5 =
  [(some "the holder smith, the endorsement neutral, the extent p01 [2, 8) \"that the mind is a machine\"",
    some "the holder smith, the endorsement neutral, the extent p01 [2, 8) \"that the mind is a machine\""),
   (some "inference from u1 to u2, deductive", some "explanation from the unit v1 to the unit v2"),
   (some "the chain m1 \"the mind\"", some "the chain s1 \"Smith\""),
   (some "the part of the text p01 [2, 8) \"that the mind is a machine\"",
    some "the part of the text p01 [0, 8) \"Smith argues that the mind is a machine\""),
   (some "an open question, with no answer", some "a rhetorical question that asserts v2")]
#guard ((both.items.drop 6).map fun item => (item.first, item.second)).take 1 =
  [(some ("the unit u1 at p01 [0, 8) \"Smith argues that the mind is a machine\", with the " ++
          "force report, the holder smith and the endorsement neutral"),
    some ("the unit v1 at p01 [0, 8) \"Smith argues that the mind is a machine\", with the " ++
          "force assert and the holder author"))]
#guard (both.items.getLast?.map fun item => (item.first, item.second)) =
  some (some "p01 [9, 12) \"So it thinks\"", some "p02 [0, 4) \"This view has critics\"")
-- A live alternative of a side is with its item.
#guard both.items.map (·.firstAlts) =
  [[], [], [], ["the chain m1 \"the mind\""], [], [], [], [], [], [], []]
#guard both.items.all (·.secondAlts.isEmpty)

-- The agreement for each kind: the items that a rule compares, and those that agree.
#guard both.rates =
  [("REF", 3, 2), ("CONN", 1, 0), ("ATTR", 1, 1), ("QUEST", 1, 0), ("UNIT", 4, 3),
   ("THESIS", 1, 0)]
#guard both.contested.map (·.topic) =
  ["the answer to O:p01:CONN:9", "the answer to O:p01:REF:10", "the answer to O:p02:REF:0",
   "the answer to O:p02:QUEST:5", "the units u1 and v1", "the thesis"]
#guard (both.firstOnly, both.secondOnly) = (0, 0)

-- A reading agrees with itself. Its live alternatives stay contested.
#guard (compareReadings blocks obligations first first).rates.all fun (_, compared, agreed) =>
  compared == agreed
#guard (compareReadings blocks obligations first first).contested.map (·.topic) =
  ["the answer to O:p02:REF:0"]
-- An obligation that only one reader answers is an item if its answer has a live
-- alternative, and no rule compares it.
#guard outline (compareReadings blocks obligations first { reader := reader "b2" }) =
  [("REF", "the answer to O:p02:REF:0", none, true)]
-- A reader with no gist says nothing about the thesis, and units with no aligned unit are
-- counted.
#guard (compareReadings blocks obligations first
    { second with gist := none, units := [unit "v1" 0 8, unit "v9" 0 2 2] }).items.all
  (·.kind != "THESIS")
#guard ((compareReadings blocks obligations first
    { second with units := [unit "v1" 0 8, unit "v9" 0 1 2] }).firstOnly,
   (compareReadings blocks obligations first
    { second with units := [unit "v1" 0 8, unit "v9" 0 1 2] }).secondOnly) = (3, 1)

/-! ## The intent sheet and a reading -/

/-- The sheet of the author: the thesis is the second sentence, the first sentence is a
claim that the author holds, the word `it` is the mind, and the second paragraph gives the
view of the critics. -/
def sheet : Intent :=
  { thesis := some { gloss := "The mind thinks.", place := some (place 9 12) }
    claims := [{ id := some "c1", gloss := "The mind is a machine.", place := some (place 0 8) },
               { gloss := "A machine thinks." },
               { gloss := "Critics are wrong.", place := some (place 5 6 2) }]
    referents := [(⟨⟨1⟩, .ref, 10⟩, place 3 5), (⟨⟨2⟩, .ref, 6⟩, place 0 2 2)]
    opponents := [{ id := "critics", paras := [⟨2⟩] }]
    terms := [("machine", "a thing that computes")] }

/-- The comparison of the sheet with the first reading. -/
def withFirst : Comparison := compareSheet blocks obligations sheet first

#guard (withFirst.first, withFirst.second) = ("intent", "b1")
-- The items: the referents and the live alternatives in the order of the obligations, the
-- claims with a place and an aligned unit, the paragraphs of the opponents, and the thesis.
#guard outline withFirst =
  [("REF", "the answer to O:p01:REF:10", some [], false),
   ("REF", "the answer to O:p02:REF:0", none, true),
   ("REF", "the answer to O:p02:REF:6", some ["referent"], true),
   ("UNIT", "the claim \"c1\"", some ["endorse"], true),
   ("UNIT", "the view of the opponent \"critics\" in p02", some ["holder"], true),
   ("THESIS", "the thesis", some [], false)]
#guard (withFirst.items.map fun item => (item.first, item.second)) =
  [(some "p01 [3, 5) \"the mind\"", some "the chain m1 \"the mind\""),
   (none, some "the part of the text p01 [2, 8) \"that the mind is a machine\""),
   (some "p02 [0, 2) \"This view\"", some "the chain k1 \"the critics\""),
   (some "a claim of the author at p01 [0, 8) \"Smith argues that the mind is a machine\"",
    some ("the unit u1 at p01 [0, 8) \"Smith argues that the mind is a machine\", with the " ++
          "force report, the holder smith and the endorsement neutral")),
   (some "the view of the opponent \"critics\"", some "2 units with the holder author"),
   (some "p01 [9, 12) \"So it thinks\"", some "p01 [9, 12) \"So it thinks\"")]
-- The item of an opponent points at the words of the units of the reader in the paragraph.
#guard (withFirst.items.map (·.place)).drop 3 =
  [some (place 0 8), some (place 0 8 2), some (place 9 12)]
#guard withFirst.items.map (·.secondAlts) =
  [[], ["the chain m1 \"the mind\""], [], [], [], []]
-- The third claim has a place and no aligned unit.
#guard (withFirst.firstOnly, withFirst.secondOnly) = (1, 0)
#guard withFirst.rates =
  [("REF", 2, 1), ("CONN", 0, 0), ("ATTR", 0, 0), ("QUEST", 0, 0), ("UNIT", 2, 0),
   ("THESIS", 1, 1)]

-- The second reader takes the first sentence as a claim of the author, and the word `it` as
-- Smith. Its thesis is another sentence.
#guard outline (compareSheet blocks obligations sheet second) =
  [("REF", "the answer to O:p01:REF:10", some ["referent"], true),
   ("REF", "the answer to O:p02:REF:6", some ["referent"], true),
   ("UNIT", "the claim \"c1\"", some [], false),
   ("UNIT", "the view of the opponent \"critics\" in p02", some ["holder"], true),
   ("THESIS", "the thesis", some ["thesis"], true)]

-- A claim that the author holds: the unit of the reader is no supposition, no question and
-- no quotation; a reported view has the endorsement of the author; another unit has the
-- holder `author`.
#guard claimDifferences (unit "u1" 0 8) = []
#guard claimDifferences { unit "u1" 0 8 with force := .suppose } = ["force"]
#guard claimDifferences { unit "u1" 0 8 with force := .question, holder := .named "smith" } =
  ["force"]
#guard claimDifferences { unit "u1" 0 8 with holder := .hypothetical } = ["holder"]
#guard claimDifferences { unit "u1" 0 8 with force := .report, holder := .named "smith",
                                              endorse := some .yes } = []
#guard claimDifferences { unit "u1" 0 8 with force := .report, holder := .named "smith",
                                              endorse := some .unclear } = ["endorse"]

-- A reader that names another holder in the paragraph of an opponent agrees with the sheet.
#guard (outline (compareSheet blocks obligations sheet
    { first with units := first.units ++ [{ unit "u5" 5 6 2 with holder := .named "critics" }] })
  ).filter (·.1 == "UNIT") =
  [("UNIT", "the claim \"c1\"", some ["endorse"], true),
   ("UNIT", "the claim 3", some ["holder"], true),
   ("UNIT", "the view of the opponent \"critics\" in p02", some [], false)]
-- A reason for no answer does not agree with a referent of the sheet.
#guard (outline (compareSheet blocks obligations sheet
    { first with answers := [(⟨⟨1⟩, .ref, 10⟩, .na .otherSense)] })).head? =
  some ("REF", "the answer to O:p01:REF:10", some ["answer"], true)
-- The sheet says nothing about a paragraph that the reader does not read, and a sheet with no
-- part has no item.
#guard outline (compareSheet blocks obligations sheet
    { reader := reader "b3", units := [unit "w1" 9 12] }) = []
#guard outline (compareSheet blocks obligations {} second) = []
#guard itemKinds = ["REF", "CONN", "ATTR", "QUEST", "UNIT", "THESIS"]

/-! ## The kernel evaluates a comparison -/

example : both.rates = [("REF", 3, 2), ("CONN", 1, 0), ("ATTR", 1, 1), ("QUEST", 1, 0),
    ("UNIT", 4, 3), ("THESIS", 1, 0)] := by decide +kernel
example : (withFirst.contested.map (·.topic)).length = 4 := by decide +kernel

end BarocoTest.Read.Comparison
