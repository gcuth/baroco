import Baroco.Read.Wf

/-!
# Tests for `Baroco.Read.Wf`
-/

namespace BarocoTest.Read.Wf

open Baroco
open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report

/-- The blocks of the tests: the paragraph of the worked example of the specification, which
has 34 words, and a paragraph of three words. -/
def blocks : List Block :=
  segment ("Every event has a cause. So there is something that caused every event. " ++
    "If something caused every event, it existed before anything else. " ++
    "Therefore something existed before anything else.\n\nIt follows.").toList

/-- A place of a paragraph. -/
def place (start stop : Nat) (para : Nat := 1) : Place := ⟨⟨para⟩, ⟨start, stop⟩⟩

/-- A unit that the author asserts in the root context. -/
def unit (id : String) (start stop : Nat) (para : Nat := 1) : TextUnit :=
  { id, place := place start stop para, force := .assert, holder := .author, ctx := .root }

/-- The reading of the worked example by the reader `b1`. -/
def reading : Reading :=
  { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text, .words] }
    chains := [{ id := "e1", label := "the first cause", kind := .abstract,
                 mentions := [place 16 17, place 21 22] }]
    units := [unit "u1" 0 5, unit "u2" 7 14, unit "u3" 15 26, unit "u4" 28 33]
    answers :=
      [(⟨⟨1⟩, .conn, 6⟩, .given (.inference ["u1"] "u2" .deductive)),
       (⟨⟨1⟩, .conn, 15⟩,
        .given (.relation .condition [.words (place 16 20)] (.words (place 21 26)))),
       (⟨⟨1⟩, .ref, 21⟩, .given (.reference (.bound (place 16 17)))),
       (⟨⟨1⟩, .conn, 27⟩, .given (.inference ["u2", "u3"] "u4" .deductive))]
    gist := some { thesis := some "u4", supports := ["u1", "u3"], unargued := ["u1", "u3"] } }

/-- The check, the place and the message of each finding of a reading. -/
def found (subject : Reading) : List (String × Option (Nat × Nat × Nat) × String) :=
  (validate blocks subject).map fun finding =>
    (finding.check,
     finding.place.map (fun at_ => (at_.para.number, at_.span.start, at_.span.stop)),
     finding.message)

/-! ## A reading with no fault -/

#guard validate blocks reading = []
#guard validate blocks { reader := reading.reader } = []
-- Each finding is an error, and it names the reader of the reading.
#guard (validate blocks { reading with units := [unit "u1" 0 5, unit "u1" 7 14] }).all
  fun finding => finding.severity == .error && finding.readers == ["b1"]

/-! ## An id names one thing -/

#guard found { reading with units := reading.units ++ [unit "u1" 0 3 2], answers := [] } =
  [("READ-WF-ID", some (1, 0, 5),
    "The id \"u1\" names 2 things of the reading. An id names one chain, one unit or one item of the map.")]
-- A chain and a unit do not share an id. A finding about a chain has no place.
#guard found { reader := reading.reader, units := [unit "e1" 0 5]
               chains := [{ id := "e1", label := "x", kind := .other, mentions := [] },
                          { id := "e1", label := "y", kind := .other, mentions := [] }] } =
  [("READ-WF-ID", some (1, 0, 5),
    "The id \"e1\" names 3 things of the reading. An id names one chain, one unit or one item of the map.")]
#guard ((validate blocks { reader := reading.reader, units := [unit "e1" 0 5, unit "e1" 6 9] }).map
    fun finding => (finding.evidence, finding.repairs)) =
  [([("id", .text "e1"), ("count", .count 2)],
    ["Give each chain, each unit and each item of the map an id of its own."])]

/-! ## Each id resolves -/

-- A context, an answer and the gist name units and chains that the reading has.
#guard found { reading with units := [unit "u1" 0 5, { unit "u2" 7 14 with ctx := .within "u9" },
                                      unit "u3" 15 26, unit "u4" 28 33] } =
  [("READ-WF-RESOLVE", some (1, 7, 14),
    "The unit \"u2\" has the context \"u9\", and the reading has no unit \"u9\".")]
#guard found { reading with
    answers := [(⟨⟨1⟩, .conn, 6⟩, .given (.inference ["u1", "u8"] "u9" .deductive)),
                (⟨⟨1⟩, .ref, 21⟩, .given (.reference (.chain "e7"))
                  [{ body := .reference (.chain "e8"), status := .live }]),
                (⟨⟨2⟩, .ref, 0⟩, .given (.reference (.chain "e1")))] } =
  [("READ-WF-RESOLVE", some (1, 6, 7),
    "The answer to O:p01:CONN:6 names the unit \"u8\", and the reading has no such unit."),
   ("READ-WF-RESOLVE", some (1, 6, 7),
    "The answer to O:p01:CONN:6 names the unit \"u9\", and the reading has no such unit."),
   ("READ-WF-RESOLVE", some (1, 21, 22),
    "The answer to O:p01:REF:21 names the chain \"e7\", and the reading has no such chain."),
   ("READ-WF-RESOLVE", some (1, 21, 22),
    "The answer to O:p01:REF:21 names the chain \"e8\", and the reading has no such chain.")]
#guard found { reading with gist := some { thesis := some "u7", supports := ["u1", "u8"],
                                           unargued := ["u8"] } } =
  [("READ-WF-RESOLVE", none,
    "The gist names the unit \"u7\", and the reading has no such unit."),
   ("READ-WF-RESOLVE", none,
    "The gist names the unit \"u8\", and the reading has no such unit.")]
-- Each form of answer can name a unit.
#guard ([Body.relation .contrast [.unit "x1", .words (place 0 2)] (.unit "x2"), .support ["x3"],
         .question (some "x4"), .rhetorical "x5", .promise "a proof" (.unit "x6"),
         .pointer (some (.unit "x7"))].map fun body => (body.units, body.chains)) =
  [(["x1", "x2"], []), (["x3"], []), (["x4"], []), (["x5"], []), (["x6"], []), (["x7"], [])]
#guard (Body.reference (.chain "e1")).chains = ["e1"] && (Body.inference ["u1"] "u2" .deductive).units = ["u1", "u2"]
-- An answer to an obligation of a paragraph that the document does not have has no place.
#guard found { reader := reading.reader
               answers := [(⟨⟨9⟩, .stance, 3⟩, .given (.support ["u1"]))] } =
  [("READ-WF-RESOLVE", none,
    "The answer to O:p09:STANCE:3 names the unit \"u1\", and the reading has no such unit.")]

/-! ## Each span is in its paragraph -/

#guard found { reading with units := [unit "u1" 0 5, unit "u2" 30 35, unit "u3" 0 3 9,
                                      unit "u4" 5 5, unit "u5" 2 4 2], answers := [],
                            gist := none } =
  [("READ-WF-SPAN", none,
    "The unit \"u2\" has the words [30, 35) of p01, and the paragraph has 34 words."),
   ("READ-WF-SPAN", none,
    "The unit \"u3\" has the words [0, 3) of p09, and the document has no such paragraph."),
   ("READ-WF-SPAN", none,
    "The unit \"u4\" has the span [5, 5), which has no word."),
   ("READ-WF-SPAN", none,
    "The unit \"u5\" has the words [2, 4) of p02, and the paragraph has 3 words.")]
#guard found { reading with chains := [{ id := "e1", label := "x", kind := .other,
                                         mentions := [place 16 17, place 33 35] }] } =
  [("READ-WF-SPAN", none,
    "The chain \"e1\" has the words [33, 35) of p01, and the paragraph has 34 words.")]
#guard found { reading with
    answers := [(⟨⟨1⟩, .ref, 21⟩, .given (.reference (.bound (place 40 41)))),
                (⟨⟨1⟩, .attr, 2⟩, .given (.attribution .common (place 0 1 3) .neutral))] } =
  [("READ-WF-SPAN", none,
    "The answer to O:p01:REF:21 has the words [40, 41) of p01, and the paragraph has 34 words."),
   ("READ-WF-SPAN", none,
    "The answer to O:p01:ATTR:2 has the words [0, 1) of p03, and the document has no such " ++
    "paragraph.")]
-- The words of each form of answer.
#guard ([Body.reference (.bound (place 1 2)), .reference (.discourse (place 3 4)),
         .relation .contrast [.unit "x1", .words (place 5 6)] (.words (place 7 8)),
         .attribution .author (place 9 10) .yes, .pointer (some (.words (place 11 12))),
         .unrelated].map fun body => body.places.map (·.span.start)) =
  [[1], [3], [5, 7], [9], [11], []]

/-! ## Contexts -/

/-- The worked example with a supposition: the third unit is a supposition, and the fourth
unit is in its context. -/
def supposed (opener : TextUnit) (inner : Ctx) : Reading :=
  { reading with units := [unit "u1" 0 5, unit "u2" 7 14, opener, { unit "u4" 28 33 with ctx := inner }] }

#guard found (supposed { unit "u3" 15 26 with force := .suppose } (.within "u3")) = []
-- Only a supposition opens a context.
#guard found (supposed (unit "u3" 15 26) (.within "u3")) =
  [("READ-WF-CTX", some (1, 28, 33),
    "The unit \"u4\" has the context \"u3\", and the unit \"u3\" has the force \"assert\". " ++
    "Only a unit with the force \"suppose\" opens a context.")]
-- A supposition opens a context for the units after it.
#guard found (supposed { unit "u3" 30 33 with force := .suppose } (.within "u3")) =
  [("READ-WF-CTX", some (1, 28, 33),
    "The unit \"u4\" has the context \"u3\", and the unit \"u3\" does not start before it. A " ++
    "supposition opens a context for the units after it.")]
#guard found { reader := reading.reader
               units := [{ unit "u1" 0 5 with force := .suppose, ctx := .within "u1" }] } =
  [("READ-WF-CTX", some (1, 0, 5),
    "The unit \"u1\" has the context \"u1\", and the unit \"u1\" does not start before it. A " ++
    "supposition opens a context for the units after it.")]
-- A supposition of an earlier paragraph can stay open: the order is the order of the text.
#guard found { reader := reading.reader
               units := [{ unit "u1" 28 33 with force := .suppose },
                         { unit "u2" 0 2 2 with ctx := .within "u1" }] } = []
#guard (found { reader := reading.reader
                units := [{ unit "u1" 0 2 2 with force := .suppose },
                          { unit "u2" 28 33 with ctx := .within "u1" }] }).map (·.1) =
  ["READ-WF-CTX"]

/-! ## The argument map -/

/-- The map of the worked example: two steps, each with the connective that signals it. -/
def map : Arg.ArgMap :=
  { props := [{ id := "P1", gloss := "Each event has some cause." },
              { id := "C1", gloss := "One thing caused each event." },
              { id := "P2", gloss := "What caused each event was before each other thing." },
              { id := "C2", gloss := "One thing was before each other thing." }]
    steps := [{ id := "s1", prems := ["P1"], concl := "C1", mode := .deductive
                marker := some ⟨⟨1⟩, .conn, 6⟩, ctx := .root },
              { id := "s2", prems := ["C1", "P2"], concl := "C2", mode := .deductive
                marker := some ⟨⟨1⟩, .conn, 27⟩, ctx := .root }]
    thesis := some "C2" }

/-- The reading of the worked example with its map: each unit expresses a proposition. -/
def mapped : Reading :=
  { reading with
    units := [{ unit "u1" 0 5 with props := ["P1"] }, { unit "u2" 7 14 with props := ["C1"] },
              { unit "u3" 15 26 with props := ["P2"] }, { unit "u4" 28 33 with props := ["C2"] }]
    map }

/-- The reading of the worked example with the attack `a1` of the first step on the second
one, with the way `how` and the premise `on`. -/
def attacked (how : Arg.How) (on : Option String) : Reading :=
  { mapped with
    map := { map with attacks := [{ id := "a1", src := "s1", tgt := "s2", how, on }] } }

/-- A step of the tests that the text does not signal, with the fields `step`. -/
def unmarked (id : String) (prems : List String) (concl : String) : Arg.Step :=
  { id, prems, concl, mode := .defeasible, marker := none, ctx := .root }

-- A reading with a map that names what the reading has is well-formed.
#guard validate blocks mapped = []
-- An id names one thing: a proposition with the id of a unit, and two steps with one id.
#guard (found { mapped with map := { map with props := map.props ++ [{ id := "u1", gloss := "x" }] } }).map
    (·.1) = ["READ-WF-ID"]
#guard (found { mapped with map := { map with steps := map.steps ++ [unmarked "s1" ["P1"] "C1"] } }).map
    (·.2.2) =
  ["The id \"s1\" names 2 things of the reading. An id names one chain, one unit or one item " ++
   "of the map."]
-- A unit, a step, an attack and the thesis name propositions and steps of the map.
#guard found { mapped with units := [{ unit "u1" 0 5 with props := ["P1", "P9"] }] ++ mapped.units.drop 1 } =
  [("READ-WF-RESOLVE", some (1, 0, 5),
    "The unit \"u1\" names the proposition \"P9\", and the reading has no such proposition.")]
#guard found { mapped with map := { map with steps := map.steps ++ [unmarked "s3" ["P7", "P1"] "C9"] } } =
  [("READ-WF-RESOLVE", none,
    "The step \"s3\" names the proposition \"P7\", and the reading has no such proposition."),
   ("READ-WF-RESOLVE", none,
    "The step \"s3\" names the proposition \"C9\", and the reading has no such proposition.")]
#guard found { mapped with map := { map with
    attacks := [{ id := "a1", src := "s2", tgt := "s9", how := .undermine, on := some "P8" }] } } =
  [("READ-WF-RESOLVE", none,
    "The attack \"a1\" names the step \"s9\", and the reading has no such step."),
   ("READ-WF-RESOLVE", none,
    "The attack \"a1\" names the proposition \"P8\", and the reading has no such proposition.")]
#guard found { mapped with map := { map with
    attacks := [{ id := "a1", src := "s2", tgt := "s1", how := .undermine, on := some "P1" }] } } = []
#guard found { mapped with map := { map with thesis := some "C7" } } =
  [("READ-WF-RESOLVE", none,
    "The map names the thesis \"C7\", and the reading has no such proposition.")]
-- The marker of a step is an obligation that the reading answers with an inference. The
-- finding is at the word of the marker.
#guard found { mapped with map := { map with steps := [{ map.steps.headD (unmarked "s1" [] "C1") with
    marker := some ⟨⟨1⟩, .conn, 15⟩ }] ++ map.steps.drop 1 } } =
  [("READ-WF-RESOLVE", some (1, 15, 16),
    "The step \"s1\" has the marker O:p01:CONN:15, and the reading has no answer of the type " ++
    "inference to this obligation.")]
#guard (found { mapped with answers := mapped.answers.filter (·.1 != ⟨⟨1⟩, .conn, 6⟩) }).map
    (fun item => (item.1, item.2.1)) = [("READ-WF-RESOLVE", some (1, 6, 7))]
-- A slot of a step is the slot of one of its premises.
#guard found { mapped with map := { map with steps := map.steps ++
    [{ unmarked "s3" ["P1"] "P2" with scheme := some .example
                                      slots := [("P1", .case), ("P2", .general), ("P9", .result)] }] } } =
  [("READ-WF-RESOLVE", none,
    "The step \"s3\" gives a slot to the proposition \"P2\", which is no premise of the step."),
   ("READ-WF-RESOLVE", none,
    "The step \"s3\" gives a slot to the proposition \"P9\", which is no premise of the step.")]
#guard found { mapped with map := { map with steps := map.steps ++
    [{ unmarked "s3" ["P1"] "P2" with scheme := some .example, slots := [("P1", .case)] }] } } = []
-- A critical question that a step raises is a question of the scheme of the step: the
-- scheme `expert` has six questions.
#guard found { mapped with map := { map with steps := map.steps ++
    [{ unmarked "s3" ["P1"] "P2" with scheme := some .expert, raised := [1, 6] }] } } = []
#guard found { mapped with map := { map with steps := map.steps ++
    [{ unmarked "s3" ["P1"] "P2" with scheme := some .expert, raised := [6, 7, 9, 7] }] } } =
  [("READ-WF-RESOLVE", none,
    "The step \"s3\" raises the critical question 7, and the scheme \"expert\" has 6 critical " ++
    "questions."),
   ("READ-WF-RESOLVE", none,
    "The step \"s3\" raises the critical question 9, and the scheme \"expert\" has 6 critical " ++
    "questions.")]
#guard found { mapped with map := { map with steps := map.steps ++
    [{ unmarked "s3" ["P1"] "P2" with scheme := some .deduction, raised := [1] }] } } =
  [("READ-WF-RESOLVE", none,
    "The step \"s3\" raises the critical question 1, and the scheme \"deduction\" has no " ++
    "critical question.")]
#guard found { mapped with map := { map with steps := map.steps ++
    [{ unmarked "s3" ["P1"] "P2" with raised := [1, 2] }] } } =
  [("READ-WF-RESOLVE", none,
    "The step \"s3\" raises a critical question, and it has no scheme: the critical questions " ++
    "are those of the scheme of a step.")]
-- A step that the text does not signal has no marker, and two steps can have one marker.
#guard found { mapped with map := { map with steps := map.steps ++
    [unmarked "s3" ["P1"] "P2",
     { unmarked "s4" ["P2"] "C1" with marker := some ⟨⟨1⟩, .conn, 6⟩ }] } } = []
-- The context of a step is the root, or a unit of the reading that is a supposition.
#guard found { mapped with map := { map with steps := map.steps ++
    [{ unmarked "s3" ["P1"] "P2" with ctx := .within "u9" }] } } =
  [("READ-WF-RESOLVE", none,
    "The step \"s3\" has the context \"u9\", and the reading has no unit \"u9\".")]
#guard found { mapped with map := { map with steps := map.steps ++
    [{ unmarked "s3" ["P1"] "P2" with ctx := .within "u3" }] } } =
  [("READ-WF-CTX", none,
    "The step \"s3\" has the context \"u3\", and the unit \"u3\" has the force \"assert\". Only " ++
    "a unit with the force \"suppose\" opens a context.")]
#guard found { mapped with
    units := mapped.units.map (fun unit => if unit.id == "u3" then { unit with force := .suppose } else unit)
    map := { map with steps := map.steps ++ [{ unmarked "s3" ["P1"] "P2" with ctx := .within "u3" }] } } = []
-- A map with no step and no unit that names it is a list of propositions: it is well-formed.
#guard validate blocks { reader := reading.reader, map := { props := map.props, thesis := some "C2" } } = []

/-! ## The form of an attack -/

-- An attack that rebuts or undercuts names no premise, and an attack that undermines names
-- a premise of its target that no step argues for: the second step has the premise `P2`.
#guard found (attacked .rebut none) = [] && found (attacked .undercut none) = []
#guard found (attacked .undermine (some "P2")) = []
-- An attack that undermines and names no premise.
#guard found (attacked .undermine none) =
  [("READ-WF-ATTACK", none,
    "The attack \"a1\" has the way \"undermine\", and it names no premise: an attack that " ++
    "undermines denies a premise of its target.")]
-- An attack that names a premise and does not undermine.
#guard found (attacked .rebut (some "P2")) =
  [("READ-WF-ATTACK", none,
    "The attack \"a1\" has the way \"rebut\", and it names the premise \"P2\": only an attack " ++
    "that undermines names a premise.")]
-- A proposition that is no premise of the target.
#guard found (attacked .undermine (some "P1")) =
  [("READ-WF-ATTACK", none,
    "The attack \"a1\" denies the premise \"P1\" of the step \"s2\", and the step has no such " ++
    "premise.")]
-- A premise that a step argues for: the first step concludes the premise `C1` of the second
-- one. An attack on such a premise is an attack on the step of its argument.
#guard found (attacked .undermine (some "C1")) =
  [("READ-WF-ATTACK", none,
    "The attack \"a1\" denies the premise \"C1\" of the step \"s2\", and the step \"s1\" " ++
    "argues for this premise: an attack on a premise with an argument is an attack on the " ++
    "step of the argument.")]
#guard ((validate blocks (attacked .undermine (some "C1"))).map fun finding =>
    (finding.evidence, finding.repairs)) =
  [([("attack", .text "a1"), ("id", .text "C1"), ("step", .text "s1")],
    ["Give the attack the target s1, with the way rebut and with no field on."])]
-- A position with no premise is no argument for the premise.
#guard found { attacked .undermine (some "P2") with
    map := { (attacked .undermine (some "P2")).map with
             steps := map.steps ++ [unmarked "s3" [] "P2"] } } = []
-- A target or a premise that the map does not have is a fault of the names only.
#guard (found { mapped with map := { map with
    attacks := [{ id := "a1", src := "s1", tgt := "s2", how := .undermine, on := some "P8" }] } }).map
    (·.1) = ["READ-WF-RESOLVE"]

/-! ## The forms of the propositions -/

/-- The signature of the worked example. -/
def sig : Logic.Signature :=
  { preds := [⟨"Before", 2, "{0} existed before {1}"⟩, ⟨"Causes", 2, "{0} caused {1}"⟩,
              ⟨"Event", 1, "{0} is an event"⟩] }

/-- An entry of a lexical map with words of the first paragraph. -/
def entry (sym : String) (start stop : Nat) : LexEntry := { sym, place := some (place start stop) }

/-- The form of the first proposition of the worked example. -/
def first : PropForm :=
  { prop := "P1", text := some "all e. Event(e) -> ex c. Causes(c, e)"
    lex := [entry "Event" 1 2, entry "Causes" 2 5] }

/-- The reading of the worked example with the signature `signature` and the forms `props`. -/
def formal (props : List PropForm := [first]) (signature : Logic.Signature := sig) : Reading :=
  { mapped with forms := { sig := signature, props } }

-- A reading with forms of the language, and with the words of each symbol.
#guard found (formal [{ prop := "C1", text := some "ex c. all e. Event(e) -> Causes(c, e)"
                        alts := [{ text := "all e. Event(e) -> ex c. Causes(c, e)", status := .remote }]
                        lex := [entry "Causes" 11 12, entry "Event" 12 14] }, first]) = []
-- A signature with no form, and a proposition that the reader cannot state in the language.
#guard found (formal []) = [] &&
  found (formal [{ prop := "P1", text := none, reason := "an attitude" }]) = []

-- A symbol is a predicate or a constant, and not the two.
#guard found (formal [first] { sig with consts := [⟨"Event", "the event"⟩, ⟨"god", "God"⟩] }) =
  [("READ-WF-SIG", none,
    "The signature has the symbol \"Event\" as a predicate and as a constant. A symbol names " ++
    "one thing.")]
-- The template of a predicate has a place for each argument, and no other place.
#guard found (formal [] { preds := [⟨"A", 2, "{0} caused"⟩, ⟨"B", 1, "{0} is before {1}"⟩,
                                    ⟨"C", 0, "{0} rains"⟩, ⟨"D", 3, "{0} gave {2} to {1}, and {0} is glad"⟩,
                                    ⟨"E", 0, "it rains"⟩, ⟨"F", 1, "an event"⟩] }) =
  [("READ-WF-SIG", none,
    "The template \"{0} caused\" of the predicate \"A\" must have a place for each of the 2 " ++
    "arguments of the predicate, from \"{0}\" to \"{1}\", and no other place."),
   ("READ-WF-SIG", none,
    "The template \"{0} is before {1}\" of the predicate \"B\" must have the place \"{0}\" for " ++
    "the argument of the predicate, and no other place."),
   ("READ-WF-SIG", none,
    "The template \"{0} rains\" of the predicate \"C\" must have no place such as \"{0}\": the " ++
    "predicate has no argument."),
   ("READ-WF-SIG", none,
    "The template \"an event\" of the predicate \"F\" must have the place \"{0}\" for the " ++
    "argument of the predicate, and no other place.")]
-- Each template of a modality has the place of the thing that is necessary or possible, and
-- no other place.
#guard found (formal [] { modals := [⟨"know", .s5, "the reader knows that {0}", "{0}, for all that the reader knows"⟩,
                                     ⟨"ought", .kd45, "it is a duty", "{0} is permitted by {1}"⟩] }) =
  [("READ-WF-SIG", none,
    "The template \"it is a duty\" of the field box of the modality \"ought\" must have the " ++
    "place \"{0}\" for the thing that is necessary, and no other place."),
   ("READ-WF-SIG", none,
    "The template \"{0} is permitted by {1}\" of the field dia of the modality \"ought\" must " ++
    "have the place \"{0}\" for the thing that is possible, and no other place.")]
#guard ((validate blocks (formal [] { modals := [⟨"may", .k, "it must be", "it may be that {0}"⟩] })).map
    fun finding => (finding.evidence, finding.repairs)) =
  [([("modality", .text "may"), ("field", .text "box")], ["Correct the template."])]
#guard ((validate blocks (formal [] { preds := [⟨"A", 2, "{0} caused"⟩]
                                      consts := [⟨"A", "the first thing"⟩] })).map
    fun finding => (finding.evidence, finding.repairs)) =
  [([("symbol", .text "A")], ["Give the predicate or the constant another symbol."]),
   ([("symbol", .text "A"), ("arity", .count 2)],
    ["Correct the template, or the number of the arguments of the predicate."])]

-- A form is the form of a proposition of the map. No unit expresses a proposition that the
-- map does not have, so the words of its lexical map have no finding of their own.
#guard found (formal [{ first with prop := "P9" }]) =
  [("READ-WF-RESOLVE", none,
    "The section forms has a form of the proposition \"P9\", and the reading has no such " ++
    "proposition.")]
#guard ((validate blocks (formal [{ prop := "P9", text := some "true" }])).map
    fun finding => (finding.evidence, finding.repairs)) =
  [([("id", .text "P9")], ["Give the proposition in the field map.props, or correct the id."])]
-- The other faults of such a form have their findings.
#guard (found (formal [{ prop := "P9", text := some "Evnt", lex := [entry "Event" 30 40] }])).map
    (·.1) = ["READ-WF-RESOLVE", "READ-WF-FORM", "READ-WF-SPAN"]
-- A text that is no form of the language for the signature. The finding is at the first unit
-- that expresses the proposition, and it has the fault of the parser with its place.
#guard found (formal [{ first with text := some "all e. Evnt(e) -> ex c. Causes(c, e)" }]) =
  [("READ-WF-FORM", some (1, 0, 5),
    "The form of the proposition \"P1\" is no form of the language. The signature has no " ++
    "predicate \"Evnt\". The fault is at the character 7 of \"all e. Evnt(e) -> ex c. " ++
    "Causes(c, e)\".")]
-- Each alternative is a form too: a free variable, and a predicate with one argument more.
#guard found (formal [{ first with alts := [{ text := "Event(e)", status := .live },
                                            { text := "true", status := .remote },
                                            { text := "all e. Event(e, e)", status := .remote }] }]) =
  [("READ-WF-FORM", some (1, 0, 5),
    "The alternative 1 of the form of the proposition \"P1\" is no form of the language. The " ++
    "name \"e\" is no variable of a quantifier around it and no constant of the signature. " ++
    "The fault is at the character 6 of \"Event(e)\"."),
   ("READ-WF-FORM", some (1, 0, 5),
    "The alternative 3 of the form of the proposition \"P1\" is no form of the language. The " ++
    "predicate \"Event\" has 1 argument in the signature, and 2 here. The fault is at the " ++
    "character 7 of \"all e. Event(e, e)\".")]
#guard ((validate blocks (formal [{ first with
    text := some "Event(", alts := [{ text := "Event)", status := .live }] }])).map
    fun finding => (finding.evidence, finding.repairs)) =
  [([("prop", .text "P1"), ("form", .text "Event("), ("at", .count 6)],
    ["Correct the text of the form, or the signature."]),
   ([("prop", .text "P1"), ("form", .text "Event)"), ("at", .count 0), ("alt", .count 1)],
    ["Correct the text of the form, or the signature."])]
-- The form of a proposition that no unit expresses has no place.
#guard found { formal [{ prop := "P1", text := some "Event" }] with units := reading.units } =
  [("READ-WF-FORM", none,
    "The form of the proposition \"P1\" is no form of the language. The predicate \"Event\" " ++
    "has 1 argument in the signature, and 0 here. The fault is at the character 0 of " ++
    "\"Event\".")]

-- Each symbol of a form has an entry in the lexical map: the symbols of the alternatives
-- too. A symbol of a text that is no form needs none.
#guard found (formal [{ first with
    lex := [entry "Event" 1 2]
    alts := [{ text := "all e. Before(e, e)", status := .remote },
             { text := "all e. Before(e)", status := .remote }] }]) =
  [("READ-WF-FORM", some (1, 0, 5),
    "The alternative 2 of the form of the proposition \"P1\" is no form of the language. The " ++
    "predicate \"Before\" has 2 arguments in the signature, and 1 here. The fault is at the " ++
    "character 7 of \"all e. Before(e)\"."),
   ("READ-WF-LEX", some (1, 0, 5),
    "A form of the proposition \"P1\" has the symbol \"Causes\", and the lexical map of the " ++
    "proposition has no entry for it."),
   ("READ-WF-LEX", some (1, 0, 5),
    "A form of the proposition \"P1\" has the symbol \"Before\", and the lexical map of the " ++
    "proposition has no entry for it.")]
-- An implicit symbol has an entry with no words.
#guard found (formal [{ first with lex := [entry "Event" 1 2, { sym := "Causes", place := none }] }]) = []
-- An entry names a symbol of the signature.
#guard found (formal [{ first with lex := first.lex ++ [{ sym := "Cause", place := none },
                                                        entry "Cause" 4 5] }]) =
  [("READ-WF-RESOLVE", some (1, 0, 5),
    "The lexical map of the proposition \"P1\" names the symbol \"Cause\", and the signature " ++
    "has no such symbol.")]
-- The words of an entry are words of the document. Words that are no words of the document
-- are in no unit, and they have the one finding.
#guard found (formal [{ first with lex := [entry "Event" 1 2, entry "Causes" 30 40,
                                          entry "Causes" 30 40] }]) =
  [("READ-WF-SPAN", none,
    "The lexical map of the proposition \"P1\" has the words [30, 40) of p01, and the " ++
    "paragraph has 34 words.")]
-- The words of an entry are in a unit that expresses the proposition: the unit `u2`
-- expresses another proposition, and the full stop after the unit `u1` is in no unit.
#guard found (formal [{ first with lex := [entry "Event" 12 14, entry "Causes" 2 6,
                                          entry "Event" 12 14] }]) =
  [("READ-WF-LEX", some (1, 12, 14),
    "The lexical map of the proposition \"P1\" gives the symbol \"Event\" the words [12, 14) " ++
    "of p01, and these words are in no unit that expresses the proposition."),
   ("READ-WF-LEX", some (1, 2, 6),
    "The lexical map of the proposition \"P1\" gives the symbol \"Causes\" the words [2, 6) " ++
    "of p01, and these words are in no unit that expresses the proposition.")]
#guard ((validate blocks (formal [{ first with lex := [entry "Event" 12 14, entry "Cause" 2 5] }])).map
    fun finding => (finding.check, finding.evidence, finding.repairs)) =
  [("READ-WF-RESOLVE", [("prop", .text "P1"), ("symbol", .text "Cause")],
    ["Give the symbol in the field forms.sig, or correct the name."]),
   ("READ-WF-LEX", [("prop", .text "P1"), ("symbol", .text "Causes")],
    ["Give the words that express the symbol in the field lex of the proposition, or give " ++
     "the symbol with \"implicit\": true."]),
   ("READ-WF-LEX", [("prop", .text "P1"), ("symbol", .text "Event"), ("para", .text "p01"),
                    ("start", .count 12), ("stop", .count 14)],
    ["Give words of a unit that expresses the proposition: a unit names the propositions " ++
     "that it expresses in its field props. Or give the symbol with \"implicit\": true."])]
-- Two units can express one proposition: the words of an entry are in one of them.
#guard found { formal [{ first with lex := [entry "Event" 12 14, entry "Causes" 2 5] }] with
    units := mapped.units.map fun unit =>
      if unit.id == "u2" then { unit with props := ["C1", "P1"] } else unit } = []

/-! ## The bridge premises of the steps -/

/-- The reading of the worked example with the form of its first proposition, and with the
bridge premises `bridges`. -/
def bridged (bridges : List (String × List String)) : Reading :=
  { formal with forms := { formal.forms with bridges } }

-- Bridge premises of a step of the map, each a form of the language. A symbol of a bridge
-- premise needs no entry of a lexical map: the text does not state the premise.
#guard found (bridged [("s1", ["ex c. all e. Event(e) -> Causes(c, e)", "all x. Before(x, x)"]),
                       ("s2", ["true"])]) = []
-- Bridge premises of a step that the map does not have.
#guard found (bridged [("s9", ["true"])]) =
  [("READ-WF-RESOLVE", none,
    "The section forms has bridge premises for the step \"s9\", and the reading has no such " ++
    "step.")]
#guard ((validate blocks (bridged [("s9", ["true"])])).map fun finding =>
    (finding.evidence, finding.repairs)) =
  [([("id", .text "s9")], ["Give the step in the field map.steps, or correct the id."])]
-- A text that is no form of the language: the finding is at the first word of the marker of
-- the step.
#guard found (bridged [("s1", ["true", "all e. Evnt(e)", "Event("])]) =
  [("READ-WF-FORM", some (1, 6, 7),
    "The bridge premise 2 of the step \"s1\" is no form of the language. The signature has " ++
    "no predicate \"Evnt\". The fault is at the character 7 of \"all e. Evnt(e)\"."),
   ("READ-WF-FORM", some (1, 6, 7),
    "The bridge premise 3 of the step \"s1\" is no form of the language. The form ends where " ++
    "the name of a term must come. The fault is at the character 6 of \"Event(\".")]
#guard ((validate blocks (bridged [("s2", ["Event(e)"])])).map fun finding =>
    (finding.place.map (·.span.start), finding.evidence, finding.repairs)) =
  [(some 27, [("step", .text "s2"), ("form", .text "Event(e)"), ("at", .count 6),
              ("bridge", .count 1)],
    ["Correct the text of the form, or the signature."])]
-- The two faults of the bridge premises of one step.
#guard (found (bridged [("s9", ["Event"])])).map (·.1) = ["READ-WF-RESOLVE", "READ-WF-FORM"]

/-! ## The record of the reader -/

#guard found { reader := { reading.reader with saw := [.text, .intent, .findings] } } =
  [("READ-WF-READER", none,
    "The record of the reader \"b1\" has the independence \"fresh\", and it says that the " ++
    "reader saw \"intent\", \"findings\". A fresh reader sees only a blind packet: the text, " ++
    "the words and the syntax annotations.")]
#guard found { reader := { reading.reader with independence := .shared,
                                               saw := [.text, .intent, .findings] } } = []

/-! ## The reviews -/

-- A reader does not review its own forms.
#guard found { reader := reading.reader
               reviews := [{ reader := "b1", prop := "P1", say := "a form", answer := .more },
                           { reader := "b2", prop := "P1", say := "a form", answer := .less }] } =
  [("READ-WF-RESOLVE", none,
    "The reading of the reader \"b1\" has a review of the form of the proposition \"P1\" of " ++
    "this reader. A review is about the form of another reader.")]
#guard found { reader := reading.reader
               reviews := [{ reader := "b2", prop := "P1", say := "a form", answer := .less }] } = []

/-! ## The kernel evaluates the checks -/

example : (found { reading with units := [unit "u1" 0 5, unit "u2" 30 35], answers := [],
                                gist := none }).map (·.1) = ["READ-WF-SPAN"] := by
  decide +kernel
example : (found (formal [{ first with text := some "all e. Event(e) -> Causes(e)"
                                       lex := [entry "Event" 1 2] }])).map (·.1) =
    ["READ-WF-FORM"] := by
  decide +kernel
example : (found (formal [{ first with lex := [entry "Event" 12 14] }])).map (·.1) =
    ["READ-WF-LEX", "READ-WF-LEX"] := by
  decide +kernel

end BarocoTest.Read.Wf
