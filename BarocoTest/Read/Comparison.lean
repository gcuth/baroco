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

/-- For each item of a comparison: its kind, its topic and the parts that differ. -/
def outline (comparison : Comparison) : List (String × String × List String) :=
  comparison.items.map fun item => (item.kind, item.topic, item.differ)

/-! ## Two readings -/

/-- The comparison of the two readings. -/
def both : Comparison := compareReadings blocks obligations first second

#guard (both.first, both.second) = ("b1", "b2")
-- The items are the answers that the two readers give and that a rule compares, in the order
-- of the obligations, then the pairs of aligned units, and then the thesis.
#guard outline both =
  [("ATTR", "the answer to O:p01:ATTR:1", []),
   ("CONN", "the answer to O:p01:CONN:9", ["relation"]),
   ("REF", "the answer to O:p01:REF:10", ["referent"]),
   ("REF", "the answer to O:p02:REF:0", []),
   ("QUEST", "the answer to O:p02:QUEST:5", ["type"]),
   ("REF", "the answer to O:p02:REF:6", []),
   ("UNIT", "the units u1 and v1", ["force", "holder"]),
   ("UNIT", "the units u2 and v2", []),
   ("UNIT", "the units u3 and v3", []),
   ("UNIT", "the units u4 and v4", []),
   ("THESIS", "the thesis", ["thesis"])]
-- An item points at the words of its obligation, of the unit of the first side, or of the
-- thesis of the first side.
#guard both.items.map (·.place) =
  [some (place 1 2), some (place 9 10), some (place 10 11), some (place 0 1 2),
   some (place 5 9 2), some (place 6 7 2), some (place 0 8), some (place 9 12),
   some (place 0 4 2), some (place 5 8 2), some (place 9 12)]
-- What each side says is text with the words of the places.
#guard (both.items.map fun item => (item.first, item.second)).take 5 =
  [("the holder smith, the endorsement neutral, the extent p01 [2, 8) \"that the mind is a machine\"",
    "the holder smith, the endorsement neutral, the extent p01 [2, 8) \"that the mind is a machine\""),
   ("inference from u1 to u2, deductive", "explanation from the unit v1 to the unit v2"),
   ("the chain m1 \"the mind\"", "the chain s1 \"Smith\""),
   ("the part of the text p01 [2, 8) \"that the mind is a machine\"",
    "the part of the text p01 [0, 8) \"Smith argues that the mind is a machine\""),
   ("an open question, with no answer", "a rhetorical question that asserts v2")]
#guard ((both.items.drop 6).map fun item => (item.first, item.second)).take 1 =
  [("the unit u1 at p01 [0, 8) \"Smith argues that the mind is a machine\", with the " ++
      "force report, the holder smith and the endorsement neutral",
    "the unit v1 at p01 [0, 8) \"Smith argues that the mind is a machine\", with the " ++
      "force assert and the holder author")]
#guard (both.items.getLast?.map fun item => (item.first, item.second)) =
  some ("p01 [9, 12) \"So it thinks\"", "p02 [0, 4) \"This view has critics\"")

-- The agreement for each kind: the items, and those in which the sides agree.
#guard both.rates =
  [("REF", 3, 2), ("CONN", 1, 0), ("ATTR", 1, 1), ("QUEST", 1, 0), ("SCOPE", 0, 0), ("MODAL", 0, 0), ("UNIT", 4, 3),
   ("STEP", 0, 0), ("THESIS", 1, 0)]
#guard both.contested.map (·.topic) =
  ["the answer to O:p01:CONN:9", "the answer to O:p01:REF:10", "the answer to O:p02:QUEST:5",
   "the units u1 and v1", "the thesis"]
#guard (both.firstOnly, both.secondOnly) = (0, 0)

-- A reading agrees with itself in each item.
#guard (compareReadings blocks obligations first first).contested = []
#guard (compareReadings blocks obligations first first).rates.all fun (_, compared, agreed) =>
  compared == agreed
-- An obligation that only one reader answers is no item.
#guard outline (compareReadings blocks obligations first { reader := reader "b2" }) = []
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
-- The items: the referents in the order of the obligations, the claims with a place and an
-- aligned unit, the paragraphs of the opponents, and the thesis.
#guard outline withFirst =
  [("REF", "the answer to O:p01:REF:10", []),
   ("REF", "the answer to O:p02:REF:6", ["referent"]),
   ("UNIT", "the claim \"c1\"", ["endorse"]),
   ("UNIT", "the view of the opponent \"critics\" in p02", ["holder"]),
   ("THESIS", "the thesis", [])]
#guard (withFirst.items.map fun item => (item.first, item.second)) =
  [("p01 [3, 5) \"the mind\"", "the chain m1 \"the mind\""),
   ("p02 [0, 2) \"This view\"", "the chain k1 \"the critics\""),
   ("a claim of the author at p01 [0, 8) \"Smith argues that the mind is a machine\"",
    "the unit u1 at p01 [0, 8) \"Smith argues that the mind is a machine\", with the " ++
      "force report, the holder smith and the endorsement neutral"),
   ("the view of the opponent \"critics\"", "2 units with the holder author"),
   ("p01 [9, 12) \"So it thinks\"", "p01 [9, 12) \"So it thinks\"")]
-- The item of an opponent points at the words of the units of the reader in the paragraph.
#guard (withFirst.items.map (·.place)).drop 2 =
  [some (place 0 8), some (place 0 8 2), some (place 9 12)]
-- The third claim has a place and no aligned unit.
#guard (withFirst.firstOnly, withFirst.secondOnly) = (1, 0)
#guard withFirst.rates =
  [("REF", 2, 1), ("CONN", 0, 0), ("ATTR", 0, 0), ("QUEST", 0, 0), ("SCOPE", 0, 0), ("MODAL", 0, 0), ("UNIT", 2, 0),
   ("STEP", 0, 0), ("THESIS", 1, 1)]

-- The second reader takes the first sentence as a claim of the author, and the word `it` as
-- Smith. Its thesis is another sentence.
#guard outline (compareSheet blocks obligations sheet second) =
  [("REF", "the answer to O:p01:REF:10", ["referent"]),
   ("REF", "the answer to O:p02:REF:6", ["referent"]),
   ("UNIT", "the claim \"c1\"", []),
   ("UNIT", "the view of the opponent \"critics\" in p02", ["holder"]),
   ("THESIS", "the thesis", ["thesis"])]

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
  [("UNIT", "the claim \"c1\"", ["endorse"]),
   ("UNIT", "the claim 3", ["holder"]),
   ("UNIT", "the view of the opponent \"critics\" in p02", [])]
-- A reason for no answer does not agree with a referent of the sheet.
#guard (outline (compareSheet blocks obligations sheet
    { first with answers := [(⟨⟨1⟩, .ref, 10⟩, .na .otherSense)] })).head? =
  some ("REF", "the answer to O:p01:REF:10", ["answer"])
-- The sheet says nothing about a paragraph that the reader does not read, and a sheet with no
-- part has no item.
#guard outline (compareSheet blocks obligations sheet
    { reader := reader "b3", units := [unit "w1" 9 12] }) = []
#guard outline (compareSheet blocks obligations {} second) = []
#guard itemKinds = ["REF", "CONN", "ATTR", "QUEST", "SCOPE", "MODAL", "UNIT", "STEP", "THESIS"]

/-! ## The findings of a comparison -/

/-- The check, the place, the readers and the message of each finding of a list. -/
def found (findings : List Report.Finding) :
    List (String × Option (Nat × Nat × Nat) × List String × String) :=
  findings.map fun finding =>
    (finding.check,
     finding.place.map (fun at_ => (at_.para.number, at_.span.start, at_.span.stop)),
     finding.readers, finding.message)

-- An item in which the sides differ is a finding of the check `DIFF-<KIND>`. It names the two
-- sides, what each of them says, and the parts that differ. It rests on the readings of the
-- two readers.
#guard found both.findings =
  [("DIFF-CONN", some (1, 9, 10), ["b1", "b2"],
    "The reader b1 and the reader b2 do not agree about the answer to O:p01:CONN:9. The " ++
    "reader b1: inference from u1 to u2, deductive. The reader b2: explanation from the unit " ++
    "v1 to the unit v2. Differences: relation."),
   ("DIFF-REF", some (1, 10, 11), ["b1", "b2"],
    "The reader b1 and the reader b2 do not agree about the answer to O:p01:REF:10. The " ++
    "reader b1: the chain m1 \"the mind\". The reader b2: the chain s1 \"Smith\". " ++
    "Differences: referent."),
   ("DIFF-QUEST", some (2, 5, 9), ["b1", "b2"],
    "The reader b1 and the reader b2 do not agree about the answer to O:p02:QUEST:5. The " ++
    "reader b1: an open question, with no answer. The reader b2: a rhetorical question that " ++
    "asserts v2. Differences: type."),
   ("DIFF-UNIT", some (1, 0, 8), ["b1", "b2"],
    "The reader b1 and the reader b2 do not agree about the units u1 and v1. The reader b1: " ++
    "the unit u1 at p01 [0, 8) \"Smith argues that the mind is a machine\", with the force " ++
    "report, the holder smith and the endorsement neutral. The reader b2: the unit v1 at " ++
    "p01 [0, 8) \"Smith argues that the mind is a machine\", with the force assert and the " ++
    "holder author. Differences: force, holder."),
   ("DIFF-THESIS", some (1, 9, 12), ["b1", "b2"],
    "The reader b1 and the reader b2 do not agree about the thesis. The reader b1: p01 " ++
    "[9, 12) \"So it thinks\". The reader b2: p02 [0, 4) \"This view has critics\". " ++
    "Differences: thesis.")]
-- A finding is a warning. Its evidence has what the two sides say, so another answer of a
-- reader makes another finding.
#guard both.findings.all (·.severity == .warn)
#guard (both.findings.head?.map (·.evidence)) =
  some [("about", .text "the answer to O:p01:CONN:9"),
        ("a", .text "inference from u1 to u2, deductive"),
        ("b", .text "explanation from the unit v1 to the unit v2"),
        ("differ", .texts ["relation"])]
#guard (both.findings.head?.map (·.repairs)) =
  some ["Read the words again. If a reading is wrong, correct the reading, or set the status " ++
        "reading-error. If the words can say the two things, revise the text."]

-- A finding of the comparison with the intent sheet rests on the reading of the reader only:
-- the sheet is the word of the author.
#guard (found withFirst.findings).map (fun item => (item.1, item.2.2.1)) =
  [("DIFF-REF", ["b1"]), ("DIFF-UNIT", ["b1"]), ("DIFF-UNIT", ["b1"])]
#guard (found withFirst.findings).map (·.2.2.2) =
  ["The intent sheet and the reader b1 do not agree about the answer to O:p02:REF:6. The " ++
   "intent sheet: p02 [0, 2) \"This view\". The reader b1: the chain k1 \"the critics\". " ++
   "Differences: referent.",
   "The intent sheet and the reader b1 do not agree about the claim \"c1\". The intent " ++
   "sheet: a claim of the author at p01 [0, 8) \"Smith argues that the mind is a machine\". " ++
   "The reader b1: the unit u1 at p01 [0, 8) \"Smith argues that the mind is a machine\", " ++
   "with the force report, the holder smith and the endorsement neutral. Differences: endorse.",
   "The intent sheet and the reader b1 do not agree about the view of the opponent " ++
   "\"critics\" in p02. The intent sheet: the view of the opponent \"critics\". The reader " ++
   "b1: 2 units with the holder author. Differences: holder."]
#guard (withFirst.findings.head?.map (·.repairs)) =
  some ["Read the words again. If the reading is wrong, correct the reading, or set the " ++
        "status reading-error. If the words do not say what the intent sheet says, revise " ++
        "the text."]
#guard (compareReadings blocks obligations first first).findings = []

-- The items of some kinds only.
#guard (both.ofKinds ["REF", "THESIS"]).items.map (·.kind) = ["REF", "REF", "REF", "THESIS"]
#guard (both.ofKinds ["REF", "THESIS"]).rates =
  [("REF", 3, 2), ("CONN", 0, 0), ("ATTR", 0, 0), ("QUEST", 0, 0), ("SCOPE", 0, 0), ("MODAL", 0, 0), ("UNIT", 0, 0),
   ("STEP", 0, 0), ("THESIS", 1, 0)]

/-! ## An order of scope -/

/-- An obligation of the kind `SCOPE` for the first sentence, with the items `argues` and
`a`. -/
def ordered : Obligation := { obligation .scope 0 9 with items := [⟨1, 2⟩, ⟨6, 7⟩] }

/-- The reading of a reader with one answer, to the obligation `ordered`. -/
def ordering (id : String) (answer : Answer) : Reading :=
  { reader := reader id, answers := [(ordered.key, answer)] }

-- Two orders agree if they are the same. The text of an order names each item with its words
-- and with the number of its first word.
#guard (compareReadings blocks [ordered] (ordering "b1" (.given (.order [1, 6])))
    (ordering "b2" (.given (.order [6, 1])))).items.map
    (fun item => (item.kind, item.first, item.second, item.differ)) =
  [("SCOPE", "the order \"argues\" (1), \"a\" (6)", "the order \"a\" (6), \"argues\" (1)",
    ["order"])]
#guard (compareReadings blocks [ordered] (ordering "b1" (.given (.order [1, 6])))
    (ordering "b2" (.given (.order [1, 6])))).items.map (·.differ) = [[]]
-- A word that is the first word of no item has its number only.
#guard (Answer.given (.order [1, 5])).summary blocks (ordering "b1" (.na .quoted)) ordered =
  "the order \"argues\" (1), (5)"
-- A live alternative of an order is a finding of its reading.
#guard (found (liveFindings blocks [ordered] (ordering "b1"
    (.given (.order [1, 6]) [{ body := .order [6, 1], status := .live }])))).map
    (fun item => (item.1, item.2.2.2)) =
  [("DIFF-SCOPE",
    "The reader b1 has a live alternative for the answer to O:p01:SCOPE:0: the order " ++
    "\"argues\" (1), \"a\" (6); or the order \"a\" (6), \"argues\" (1).")]

/-! ## The steps of two readings -/

/-- A reading of the first paragraph with a map of one step: the units `first` and `second`
express its premise and its conclusion, and `more` are premises that no unit expresses. -/
def stepped (id : String) (first second : TextUnit) (more : List String) : Reading :=
  { reader := reader id
    units := [{ first with props := ["P"] }, { second with props := ["C"] }]
    map := { props := [{ id := "P", gloss := "The mind is a machine." },
                       { id := "C", gloss := "The mind thinks." }] ++
                      more.map fun name => { id := name, gloss := "A machine thinks." }
             steps := [{ id := "s1", prems := "P" :: more, concl := "C", mode := .deductive
                         marker := none, ctx := .root }] } }

/-- The comparison of two readers who see the same step, and the comparison with a reader
who sees one premise more. -/
def stepItems (more : List String) : List (String × Option (Nat × Nat × Nat) × String × List String) :=
  ((compareReadings blocks [] (stepped "b1" (unit "a1" 0 8) (unit "a2" 9 12) [])
    (stepped "b2" (unit "c1" 2 8) (unit "c2" 9 12) more)).items.filter (·.kind == "STEP")).map
    fun item =>
      (item.kind, item.place.map (fun at_ => (at_.para.number, at_.span.start, at_.span.stop)),
       item.topic, item.differ)

-- Two steps whose conclusions are at aligned units are an item, at the words of the
-- conclusion. The steps agree if their premises are at aligned units too.
#guard stepItems [] = [("STEP", some (1, 9, 12), "the steps s1 and s1", [])]
#guard stepItems ["E"] = [("STEP", some (1, 9, 12), "the steps s1 and s1", ["premises"])]
-- The text of a step has the gloss of each of its propositions.
#guard stepSummary (stepped "b2" (unit "c1" 2 8) (unit "c2" 9 12) ["E"])
    { id := "s1", prems := ["P", "E"], concl := "C", mode := .deductive, marker := none, ctx := .root } =
  "the step s1 from P \"The mind is a machine.\", E \"A machine thinks.\" to C \"The mind thinks.\""
#guard stepSummary (stepped "b2" (unit "c1" 2 8) (unit "c2" 9 12) [])
    { id := "s2", prems := [], concl := "X", mode := .deductive, marker := none, ctx := .root } =
  "the step s2 from no premise to X"
-- Steps that do not agree are a finding of the check `DIFF-STEP`.
#guard (found (compareReadings blocks [] (stepped "b1" (unit "a1" 0 8) (unit "a2" 9 12) [])
    (stepped "b2" (unit "c1" 2 8) (unit "c2" 9 12) ["E"])).findings).map
    (fun item => (item.1, item.2.1, item.2.2.1)) =
  [("DIFF-STEP", some (1, 9, 12), ["b1", "b2"])]
-- The rate of the steps is the number of pairs, and of those that agree.
#guard ((compareReadings blocks [] (stepped "b1" (unit "a1" 0 8) (unit "a2" 9 12) [])
    (stepped "b2" (unit "c1" 2 8) (unit "c2" 9 12) ["E"])).rates.filter (·.1 == "STEP")) =
  [("STEP", 1, 0)]

/-! ## The support of a claim of the intent sheet -/

/-- A sheet where the author says that the first claim supports the second one. With
`more`, a third claim with no place supports it too. -/
def supported (more : Bool := false) : Intent :=
  { claims := [{ id := some "c1", gloss := "The mind is a machine.", place := some (place 0 8) },
               { id := some "c2", gloss := "The mind thinks.", place := some (place 9 12)
                 supportedBy := if more then ["c1", "c3"] else ["c1"] },
               { id := some "c3", gloss := "A machine thinks." }] }

/-- The items of the kind `STEP` of the comparison of a sheet with a reading. -/
def supportItems (sheet : Intent) (reading : Reading) :
    List (Option (Nat × Nat × Nat) × String × String × String × List String) :=
  ((compareSheet blocks [] sheet reading).items.filter (·.kind == "STEP")).map fun item =>
    (item.place.map (fun at_ => (at_.para.number, at_.span.start, at_.span.stop)), item.topic,
     item.first, item.second, item.differ)

-- The author says that a claim supports another claim, and the two have places: the reader
-- has a step from the one to the other, so the two agree.
#guard supportItems supported (stepped "b1" (unit "a1" 0 8) (unit "a2" 9 12) []) =
  [(some (1, 9, 12), "the support of the claim \"c2\"",
    "the support by p01 [0, 8) \"Smith argues that the mind is a machine\"",
    "the step s1 from P \"The mind is a machine.\" to C \"The mind thinks.\"", [])]
-- A step of the reader with a premise more does not agree with the support of the author.
#guard (supportItems supported (stepped "b1" (unit "a1" 0 8) (unit "a2" 9 12) ["E"])).map
    (·.2.2.2.2) = [["premises"]]
-- A reader with a map and with no step to the words of the claim does not see the support.
#guard (supportItems supported
    { stepped "b1" (unit "a1" 0 8) (unit "a2" 9 12) [] with
      units := [unit "a1" 0 8, unit "a2" 9 12] }).map (fun item => (item.2.2.2.1, item.2.2.2.2)) =
  [("no step to these words", ["step"])]
-- A reader with no map has no layer L5: the comparison does not read the support.
#guard supportItems supported { reader := reader "b1", units := [unit "a1" 0 8, unit "a2" 9 12] } = []
-- A support with no place is no words of the text: the comparison does not read the claim.
#guard supportItems (supported true) (stepped "b1" (unit "a1" 0 8) (unit "a2" 9 12) []) = []
-- A claim with no support, and a claim of a paragraph that the reader does not read, have
-- no such item.
#guard supportItems { claims := [{ id := some "c1", gloss := "x", place := some (place 0 4 2) },
                                 { gloss := "y", place := some (place 5 8 2), supportedBy := ["c1"] }] }
    (stepped "b1" (unit "a1" 0 8) (unit "a2" 9 12) []) = []
-- The finding of a support that the reader does not see rests on the reading of the reader.
#guard (found (compareSheet blocks [] supported
    (stepped "b1" (unit "a1" 0 8) (unit "a2" 9 12) ["E"])).findings).map
    (fun item => (item.1, item.2.1, item.2.2.1)) =
  [("DIFF-STEP", some (1, 9, 12), ["b1"])]

/-! ## A denial -/

-- The text of the answer to a denial says who puts the denied claim forward.
#guard (Answer.given (.denial (some "u1"))).summary blocks first (obligation .negc 4 8) =
  "a denial of a claim that the unit u1 puts forward"
#guard (Answer.given (.denial none)).summary blocks first (obligation .negc 4 8) =
  "a denial of a claim that nobody puts forward"
-- The text of the answer to a definite noun phrase says what makes it definite.
#guard (Answer.given (.definite .unique)).summary blocks first (obligation .definite 4 8) =
  "definite as the one thing of its kind"
#guard (Answer.given (.definite (.bridging (place 3 5)))).summary blocks first
    (obligation .definite 4 8) = "definite by a bridge from " ++ placeText blocks (place 3 5)
#guard (Answer.given (.definite .familiar)).summary blocks first (obligation .definite 4 8) =
  "definite as a thing that the reader knows"
-- The text of the answer to a comparative has the standard of the comparison.
#guard (Answer.given (.compared (.words (place 3 5)))).summary blocks first
    (obligation .cmp 4 8) = "a comparison with " ++ placeText blocks (place 3 5)
#guard (Answer.given (.compared (.gloss "the old view"))).summary blocks first
    (obligation .cmp 4 8) = "a comparison with \"the old view\""
-- The text of the answer to an example names the unit with the general claim.
#guard (Answer.given (.instanceOf (some "u1"))).summary blocks first (obligation .ex 4 8) =
  "an example of the claim of the unit u1"
#guard (Answer.given (.instanceOf none)).summary blocks first (obligation .ex 4 8) =
  "an example of no claim of the text"
-- The text of the answer to a quotation names its source, and that of the answer to a
-- citation names the unit with the claim.
#guard (Answer.given (.quoted (some "smith2020"))).summary blocks first (obligation .quote 4 8) =
  "a quotation of the source smith2020"
#guard (Answer.given (.quoted none)).summary blocks first (obligation .quote 4 8) =
  "a quotation with no source"
#guard (Answer.given (.cited (some "u1"))).summary blocks first (obligation .cite 4 8) =
  "a citation for the claim of the unit u1"
#guard (Answer.given (.cited none)).summary blocks first (obligation .cite 4 8) =
  "a citation for no claim of the text"
-- The text of the answer to a range has its scale.
#guard (Answer.given (.range (some "time"))).summary blocks first (obligation .range 4 8) =
  "a range on the scale \"time\""
#guard (Answer.given (.range none)).summary blocks first (obligation .range 4 8) =
  "two ends with no scale"

/-! ## A technical term -/

-- The text of the answer to a term says which unit defines it, or that it is background.
#guard (Answer.given (.defined "u1")).summary blocks first (obligation .term 4 5) =
  "the sense that the unit u1 defines"
#guard (Answer.given .background).summary blocks first (obligation .term 4 5) =
  "a background term"
#guard (Answer.given (.sense "given")).summary blocks first (obligation .term 4 5) =
  "the sense given"

/-! ## The live alternatives of a reading -/

-- An answer with a live alternative is a finding of its reading alone: the reader says that
-- the words can say a second thing. The finding has the answer and each live alternative.
#guard found (liveFindings blocks obligations first) =
  [("DIFF-REF", some (2, 0, 1), ["b1"],
    "The reader b1 has a live alternative for the answer to O:p02:REF:0: the part of the " ++
    "text p01 [2, 8) \"that the mind is a machine\"; or the chain m1 \"the mind\".")]
#guard ((liveFindings blocks obligations first).map fun finding =>
    (finding.severity, finding.evidence, finding.repairs)) =
  [(.warn,
    [("about", .text "the answer to O:p02:REF:0"),
     ("a", .text "the part of the text p01 [2, 8) \"that the mind is a machine\""),
     ("alternatives", .texts ["the chain m1 \"the mind\""])],
    ["Read the words again. If a reading is wrong, correct the reading, or set the status " ++
     "reading-error. If the words can say the two things, revise the text."])]
-- A remote alternative is no finding, and a reading with no alternative has none.
#guard liveFindings blocks obligations second = []
#guard liveFindings blocks obligations
    { first with answers := [(⟨⟨1⟩, .ref, 10⟩, .given (.reference .generic)
        [{ body := .reference .expletive, status := .remote }])] } = []
-- A kind with no rule of agreement can have a live alternative too.
#guard (found (liveFindings blocks (obligations ++ [obligation .back 4 5 2])
    { first with answers := [(⟨⟨2⟩, .back, 4⟩, .given (.pointer none)
        [{ body := .pointer (some (.unit "u1")), status := .live },
         { body := .pointer (some (.words (place 0 2))), status := .live }])] })).map
    (fun item => (item.1, item.2.2.2)) =
  [("DIFF-BACK",
    "The reader b1 has a live alternative for the answer to O:p02:BACK:4: a pointer at " ++
    "nothing; or a pointer at the unit u1; or a pointer at p01 [0, 2) \"Smith argues\".")]

/-! ## A comparison as text -/

#guard both.sidesText = "the readings of b1 and b2"
#guard withFirst.sidesText = "the intent sheet and the reading of b1"
#guard (compareReadings blocks obligations first first).sidesText =
  "the reading of b1 and the same reading"
-- The agreement names the kinds with an item, and the number of the items in which the sides
-- agree.
#guard both.agreementText itemKinds =
  "REF 2 of 3, CONN 0 of 1, ATTR 1 of 1, QUEST 0 of 1, UNIT 3 of 4, THESIS 0 of 1"
#guard both.agreementText ["THESIS", "CONN"] = "CONN 0 of 1, THESIS 0 of 1"
#guard withFirst.agreementText itemKinds = "REF 1 of 2, UNIT 0 of 2, THESIS 1 of 1"
#guard (compareReadings blocks obligations first { reader := reader "b2" }).agreementText
    itemKinds = "no item that a rule compares"

/-! ## The comparisons of a version -/

/-- The names of the two sides of each comparison of a version. -/
def sides (intent : Option Intent) (readings : List Reading) : List (String × String) :=
  (comparisonsOf blocks obligations intent readings).map fun item => (item.first, item.second)

-- The intent sheet with each reading, and then each two readings.
#guard sides (some sheet) [first, second] = [("intent", "b1"), ("intent", "b2"), ("b1", "b2")]
#guard sides none [first, second, { second with reader := reader "b3" }] =
  [("b1", "b2"), ("b1", "b3"), ("b2", "b3")]
-- One reading with no sheet has no comparison, and a sheet with no reading has none.
#guard sides none [first] = [] && sides (some sheet) [] = []
-- A reading that is not well-formed takes no part in a comparison.
#guard sides (some sheet) [first, { second with units := [unit "v1" 0 99] }] = [("intent", "b1")]
#guard (wellFormed blocks [first, { second with units := [unit "v1" 0 99] }]).map (·.reader.id) =
  ["b1"]

/-! ## The kernel evaluates a comparison -/

example : both.rates = [("REF", 3, 2), ("CONN", 1, 0), ("ATTR", 1, 1), ("QUEST", 1, 0),
    ("SCOPE", 0, 0), ("MODAL", 0, 0), ("UNIT", 4, 3), ("STEP", 0, 0), ("THESIS", 1, 0)] := by
  decide +kernel
example : (withFirst.contested.map (·.topic)).length = 3 := by decide +kernel
example : both.findings.map (·.check) =
    ["DIFF-CONN", "DIFF-REF", "DIFF-QUEST", "DIFF-UNIT", "DIFF-THESIS"] := by decide +kernel
example : (liveFindings blocks obligations first).map (·.check) = ["DIFF-REF"] := by
  decide +kernel
example : (comparisonsOf blocks obligations (some sheet) [first, second]).length = 3 := by
  decide +kernel

end BarocoTest.Read.Comparison
