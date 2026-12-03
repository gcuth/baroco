import Baroco.State.Step

/-!
# Tests for `Baroco.State.RState` and `Baroco.State.Step`
-/

namespace BarocoTest.State.Step

open Baroco
open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.State

/-- A place of a paragraph. -/
def place (start stop : Nat) (para : Nat := 1) : Place := ⟨⟨para⟩, ⟨start, stop⟩⟩

/-- A unit that the author asserts in the root context. -/
def unit (id : String) (start stop : Nat) (para : Nat := 1) : TextUnit :=
  { id, place := place start stop para, force := .assert, holder := .author, ctx := .root }

/-- An obligation of a kind at some words of the first paragraph. -/
def obligation (kind : Kind) (start stop : Nat) (origin : Origin := .sentence) : Obligation :=
  { kind, para := ⟨1⟩, span := ⟨start, stop⟩, question := "", origin }

/-- A step that the text does not signal, in the root context. -/
def step (id : String) (prems : List String) (concl : String) : Arg.Step :=
  { id, prems, concl, mode := .deductive, marker := none, ctx := .root }

/-- A reader of the tests. -/
def reader : Reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text] }

/-- A profile that accepts each ground but a supposition. -/
def profile : Profile :=
  { name := "specialist"
    grounds := ["background", "defined", "argued", "sourced", "exemplified", "bare"] }

/-- The frame of a reading of a document of two paragraphs, with the obligations
`obligations`. -/
def frame (reading : Reading) (obligations : List Obligation := []) : Frame :=
  { profile, reading, obligations, order := [⟨1⟩, ⟨2⟩] }

/-- The commitments of a state: the holder, the proposition, the polarity, the name of the
sort of the ground, and the unit. -/
def commits (state : RState) : List (String × String × Bool × String × String) :=
  state.commits.map fun commit =>
    (commit.holder.name, commit.prop, commit.polarity, commit.ground.name, commit.unit)

/-- The last state of the trace of a frame. -/
def last (subject : Frame) : RState := ((trace subject).getLast?.map (·.2)).getD {}

/-! ## The worked example -/

/-- The reading of the worked example of the specification, appendix C, with its map. -/
def worked : Reading :=
  { reader
    chains := [{ id := "e1", label := "the first cause", kind := .abstract
                 mentions := [place 16 17, place 21 22] }]
    units := [{ unit "u1" 0 5 with props := ["P1"] }, { unit "u2" 7 14 with props := ["C1"] },
              { unit "u3" 15 26 with props := ["P2"] }, { unit "u4" 28 33 with props := ["C2"] }]
    map := { props := ["P1", "C1", "P2", "C2"].map fun id => { id, gloss := id }
             steps := [{ step "s1" ["P1"] "C1" with marker := some ⟨⟨1⟩, .conn, 6⟩ },
                       { step "s2" ["C1", "P2"] "C2" with marker := some ⟨⟨1⟩, .conn, 27⟩ }]
             thesis := some "C2" } }

-- The trace has the state after each unit, in the order of the text.
#guard (trace (frame worked)).map (·.1) = ["u1", "u2", "u3", "u4"]
-- The author commits to the proposition of each unit. A proposition that a step concludes
-- has the step as its ground, and each other proposition rests on the word of the author.
#guard commits (last (frame worked)) =
  [("author", "P1", true, "bare", "u1"), ("author", "C1", true, "argued", "u2"),
   ("author", "P2", true, "bare", "u3"), ("author", "C2", true, "argued", "u4")]
#guard ((last (frame worked)).commits.map (·.ground)).filter (· != .bare) =
  [.argued "s1", .argued "s2"]
-- A chain is in the state from the first unit that has one of its mentions.
#guard (trace (frame worked)).map (·.2.chains) = [[], [], ["e1"], ["e1"]]
-- The worked example has no supposition, no question, no promise and no objection.
#guard (last (frame worked)).path = [] && (last (frame worked)).questions = [] &&
  (last (frame worked)).promises = [] && (last (frame worked)).objections = []
-- The units of a reading are in the order of the text, and not in the order of their list.
#guard (trace (frame { worked with units := worked.units.reverse })).map (·.1) =
  ["u1", "u2", "u3", "u4"]
#guard (trace { frame { reader, units := [unit "a" 0 2, unit "b" 0 2 2] } with order := [⟨2⟩, ⟨1⟩] }).map
    (·.1) = ["b", "a"]

/-! ## Grounds -/

/-- The commitments of the last state of a reading with one unit that expresses `P`, and
with the map `map`. -/
def grounds (subject : TextUnit) (map : Arg.ArgMap := {}) (answers : List (Key × Answer) := [])
    (more : List TextUnit := []) : List (String × String × Bool × String × String) :=
  commits (last (frame { reader, units := { subject with props := ["P"] } :: more, map, answers }))

-- A definition and a stipulation are their own ground.
#guard grounds { unit "u1" 0 5 with force := .define } = [("author", "P", true, "defined", "u1")]
#guard (grounds { unit "u1" 0 5 with force := .stipulate }).map (·.2.2.2.1) = ["defined"]
-- A supposition, and a unit in the context of a supposition, rest on the supposition.
#guard grounds { unit "u1" 0 5 with force := .suppose, holder := .hypothetical } =
  [("hypothetical", "P", true, "supposed", "u1")]
#guard (grounds { unit "u1" 6 9 with ctx := .within "u0" } {}
    [] [{ unit "u0" 0 5 with force := .suppose }]).map (·.2.2.2.1) = ["supposed"]
-- A step with a premise that concludes the proposition is its ground. In a supposition, the
-- supposition is the ground.
#guard (grounds (unit "u1" 0 5) { steps := [step "s1" ["Q"] "P"] }).map (·.2.2.2.1) = ["argued"]
#guard (grounds { unit "u1" 0 5 with force := .suppose } { steps := [step "s1" ["Q"] "P"] }).map
    (·.2.2.2.1) = ["supposed"]
-- A step with no premise is a position and no argument: it is no ground. The ground is the
-- first step with a premise.
#guard (grounds (unit "u1" 0 5) { steps := [step "s1" [] "P"] }).map (·.2.2.2.1) = ["bare"]
#guard ((last (frame { reader, units := [{ unit "u1" 0 5 with props := ["P"] }]
                       map := { steps := [step "s1" [] "P", step "s2" ["Q"] "P",
                                          step "s3" ["R"] "P"] } })).commits.map (·.ground)) =
  [.argued "s2"]
-- What people in general hold is background.
#guard grounds { unit "u1" 0 5 with holder := .common } = [("common", "P", true, "background", "u1")]
-- A denial is a commitment to the proposition with the polarity `false`.
#guard grounds { unit "u1" 0 5 with force := .deny } = [("author", "P", false, "bare", "u1")]
-- A reported view is a commitment of its holder. The author commits too, with the source as
-- the ground, if the author endorses the view; the author denies a view that the author
-- does not endorse; and with no side of the author, the author commits to nothing.
#guard grounds { unit "u1" 0 5 with force := .report, holder := .named "smith", endorse := some .yes } =
  [("smith", "P", true, "bare", "u1"), ("author", "P", true, "sourced", "u1")]
#guard grounds { unit "u1" 0 5 with force := .report, holder := .named "smith", endorse := some .no } =
  [("smith", "P", true, "bare", "u1"), ("author", "P", false, "bare", "u1")]
#guard grounds { unit "u1" 0 5 with force := .report, holder := .named "smith",
                                    endorse := some .neutral } =
  [("smith", "P", true, "bare", "u1")]
-- A proposition with an example has the example as its ground: a connective says that the
-- unit `u2` is an example of the unit `u1`. The relation goes from the example to the claim,
-- so the proposition of the example has no ground from it, and some words are no example of a
-- unit.
#guard grounds (unit "u1" 0 5) {}
    [(⟨⟨1⟩, .conn, 6⟩, .given (.relation .instance [.unit "u2"] (.unit "u1")))] [unit "u2" 7 9] =
  [("author", "P", true, "exemplified", "u1")]
#guard grounds (unit "u1" 0 5) {}
    [(⟨⟨1⟩, .conn, 6⟩, .given (.relation .instance [.unit "u1"] (.unit "u2")))] [unit "u2" 7 9] =
  [("author", "P", true, "bare", "u1")]
#guard grounds (unit "u1" 0 5) {}
    [(⟨⟨1⟩, .conn, 6⟩, .given (.relation .instance [.unit "u2"] (.words (place 0 5))))]
    [unit "u2" 7 9] =
  [("author", "P", true, "bare", "u1")]
-- A question, a direction, a promise, words about the text, an aside and a recall commit
-- the author to nothing.
#guard ([Force.question, .direct, .promise, .metatext, .aside, .recall].map fun force =>
    grounds { unit "u1" 0 5 with force }) = [[], [], [], [], [], []]
-- A unit that expresses no proposition commits nobody.
#guard commits (last (frame { reader, units := [unit "u1" 0 5] })) = []

/-! ## Suppositions -/

/-- A reading with a supposition, a unit in its context, and a unit after it in the root
context. With `inner`, a second supposition is in the context of the first one. -/
def supposing (inner : Bool) (after : Bool := true) : Reading :=
  { reader
    units := [unit "u0" 0 3, { unit "s1" 3 6 with force := .suppose },
              { unit "u2" 6 9 with ctx := .within "s1" }] ++
             (if inner then [{ unit "s2" 9 12 with force := .suppose, ctx := .within "s1" },
                             { unit "u4" 12 15 with ctx := .within "s2" },
                             { unit "u5" 15 18 with ctx := .within "s1" }] else []) ++
             (if after then [unit "u9" 20 24] else []) }

-- A supposition is open from its unit to the first unit of an outer context. The path has
-- the open suppositions, the innermost first.
#guard (trace (frame (supposing false))).map (fun item => (item.1, item.2.path)) =
  [("u0", []), ("s1", ["s1"]), ("u2", ["s1"]), ("u9", [])]
#guard (trace (frame (supposing true))).map (fun item => (item.1, item.2.path)) =
  [("u0", []), ("s1", ["s1"]), ("u2", ["s1"]), ("s2", ["s2", "s1"]), ("u4", ["s2", "s1"]),
   ("u5", ["s1"]), ("u9", [])]
-- A text that ends in a supposition leaves it open.
#guard (last (frame (supposing true false))).path = ["s1"]

/-! ## Questions and promises -/

/-- A reading with a question that the unit `u3` answers, a question with no answer, a
rhetorical question, a promise that the unit `u3` delivers, a promise that the text delivers
in another place, and a promise that the text does not deliver. -/
def asking : Reading :=
  { reader
    units := [{ unit "q1" 0 4 with force := .question }, { unit "q2" 4 8 with force := .question },
              { unit "q3" 8 12 with force := .question },
              { unit "p1" 12 20 with force := .promise }, unit "u3" 20 26]
    answers := [(⟨⟨1⟩, .quest, 0⟩, .given (.question (some "u3"))),
                (⟨⟨1⟩, .quest, 4⟩, .given (.question none)),
                (⟨⟨1⟩, .quest, 8⟩, .given (.rhetorical "u3")),
                (⟨⟨1⟩, .prom, 12⟩, .given (.promise "an answer" (.unit "u3"))),
                (⟨⟨1⟩, .prom, 15⟩, .given (.promise "a book" .outside)),
                (⟨⟨1⟩, .prom, 17⟩, .given (.promise "a proof" .missing))] }

/-- The obligations of that reading. -/
def asked : List Obligation :=
  [obligation .quest 0 4, obligation .quest 4 8, obligation .quest 8 12,
   obligation .prom 12 14 (.trigger "i will argue"), obligation .prom 15 16 (.trigger "below"),
   obligation .prom 17 18 (.trigger "later")]

-- A real question is open from the unit that asks it to the unit that answers it. A
-- rhetorical question is never open.
#guard (trace (frame asking asked)).map (fun item => (item.1, item.2.questions)) =
  [("q1", ["O:p01:QUEST:0"]), ("q2", ["O:p01:QUEST:0", "O:p01:QUEST:4"]),
   ("q3", ["O:p01:QUEST:0", "O:p01:QUEST:4"]), ("p1", ["O:p01:QUEST:0", "O:p01:QUEST:4"]),
   ("u3", ["O:p01:QUEST:4"])]
-- A promise is open from its unit to the unit that delivers it. A promise that the text
-- delivers in another place is never open, and a promise with no delivery stays open.
#guard (trace (frame asking asked)).map (fun item => (item.1, item.2.promises)) =
  [("q1", []), ("q2", []), ("q3", []), ("p1", ["O:p01:PROM:12", "O:p01:PROM:17"]),
   ("u3", ["O:p01:PROM:17"])]
-- The unit of an obligation is the innermost unit that has its first word. If no unit has
-- this word, it is the first unit that starts after the word in the same paragraph: here the
-- question starts one word before its unit, and a promise is after the last unit.
#guard (trace (frame
    { reader, units := [unit "u1" 0 4, { unit "q2" 5 8 with force := .question }, unit "u3" 0 4 2]
      answers := [(⟨⟨1⟩, .quest, 4⟩, .given (.question none)),
                  (⟨⟨1⟩, .prom, 9⟩, .given (.promise "more" .missing))] }
    [obligation .quest 4 8, obligation .prom 9 10 (.trigger "below")])).map
    (fun item => (item.1, item.2.questions, item.2.promises)) =
  [("u1", [], []), ("q2", ["O:p01:QUEST:4"], []), ("u3", ["O:p01:QUEST:4"], [])]
#guard (ownerOf [unit "u1" 0 4, unit "v1" 1 3, unit "u2" 6 9] (obligation .conn 2 3)).map (·.id) =
  some "v1"
#guard (ownerOf [unit "u1" 0 4, unit "u2" 6 9] (obligation .conn 5 6)).map (·.id) = some "u2"
#guard (ownerOf [unit "u1" 0 4, unit "u2" 0 9 2] (obligation .conn 5 6)).map (·.id) = none
-- A reader that gives no answer leaves the question and the promise out of the state: the
-- open obligation is a finding of its own.
#guard (last (frame { asking with answers := [] } asked)).questions = [] &&
  (last (frame { asking with answers := [] } asked)).promises = []

/-! ## Terms -/

/-- A reading where the unit `d1` defines the term `event`, and where the reader takes the
term `cause` as background. -/
def defining : Reading :=
  { reader
    units := [unit "u1" 0 5, { unit "d1" 5 10 with force := .define }, unit "u3" 10 15]
    answers := [(⟨⟨1⟩, .term, 1⟩, .given (.defined "d1")),
                (⟨⟨1⟩, .term, 3⟩, .given .background)] }

/-- The obligations of that reading: the first uses of two terms. -/
def terms : List Obligation :=
  [obligation .term 1 2 (.term "event"), obligation .term 3 4 (.term "cause")]

-- A term is defined from the unit that defines it. A background term is not defined by the
-- text.
#guard (trace (frame defining terms)).map (fun item => (item.1, item.2.defined)) =
  [("u1", []), ("d1", ["event"]), ("u3", ["event"])]
-- Two uses of one term with one definition unit give the term one time.
#guard (last (frame { defining with answers := defining.answers ++
    [(⟨⟨1⟩, .term, 12⟩, .given (.defined "d1"))] }
    (terms ++ [obligation .term 12 13 (.term "event")]))).defined = ["event"]

/-! ## Objections -/

/-- A reading with an objection: the step `o1` of the opponent `critic` attacks the step `s1`
of the author. With `reply`, a step of the author attacks the step of the opponent. With
`concede`, the author grants the point of the opponent. -/
def objecting (reply concede : Bool) : Reading :=
  { reader
    units := [{ unit "u1" 0 5 with props := ["C"] },
              { unit "u2" 5 10 with holder := .named "critic", props := ["N"] }] ++
             (if reply then [{ unit "u3" 10 15 with props := ["R"] }] else []) ++
             (if concede then [{ unit "u4" 15 20 with force := .concede, props := ["N"] }] else [])
    map := { props := ["C", "N", "R"].map fun id => { id, gloss := id }
             steps := [step "s1" [] "C", step "o1" [] "N"] ++
                      (if reply then [step "r1" [] "R"] else [])
             attacks := [{ id := "a1", src := "o1", tgt := "s1", how := .rebut }] ++
                        (if reply then [{ id := "a2", src := "r1", tgt := "o1", how := .undercut }]
                         else []) } }

-- An objection is open from the unit of the opponent that states it: the proposition that it
-- is against, and the unit.
#guard (trace (frame (objecting false false))).map (fun item => (item.1, item.2.objections)) =
  [("u1", []), ("u2", [("C", "u2")])]
-- A step of the author that attacks the step of the objection is a reply, and so is a
-- concession of its point.
#guard (trace (frame (objecting true false))).map (fun item => (item.1, item.2.objections)) =
  [("u1", []), ("u2", [("C", "u2")]), ("u3", [])]
#guard (trace (frame (objecting false true))).map (fun item => (item.1, item.2.objections)) =
  [("u1", []), ("u2", [("C", "u2")]), ("u4", [])]
-- An attack of the author on a step of the author is no objection.
#guard (last (frame { objecting false false with
    units := [{ unit "u1" 0 5 with props := ["C"] }, { unit "u2" 5 10 with props := ["N"] }] })).objections
  = []
-- Two attacks of one step on two steps with one conclusion are one objection: the unit
-- states it one time.
#guard (last (frame { objecting false false with
    map := { (objecting false false).map with
      steps := (objecting false false).map.steps ++ [step "s2" [] "C"]
      attacks := [{ id := "a1", src := "o1", tgt := "s1", how := .rebut },
                  { id := "a2", src := "o1", tgt := "s2", how := .rebut }] } })).objections
  = [("C", "u2")]
-- An attack that undermines is against the premise that it names.
#guard (last (frame { objecting false false with
    map := { (objecting false false).map with
      attacks := [{ id := "a1", src := "o1", tgt := "s1", how := .undermine, on := some "P0" }] } })).objections
  = [("P0", "u2")]

/-! ## What a unit changes -/

/-- The states of the trace of the reading with a question and promises. -/
def states : List RState := (trace (frame asking asked)).map (·.2)

-- What a unit added: the items of the state after it that the state before it does not have.
#guard ((states.getD 3 {}).without (states.getD 2 {})).promises = ["O:p01:PROM:12", "O:p01:PROM:17"]
#guard ((states.getD 3 {}).without (states.getD 2 {})).questions = []
-- What a unit removed: the items of the state before it that the state after it does not
-- have.
#guard ((states.getD 3 {}).without (states.getD 4 {})).promises = ["O:p01:PROM:12"]
#guard ((states.getD 3 {}).without (states.getD 4 {})).questions = ["O:p01:QUEST:0"]
-- A state without itself has no item, and a state without the empty state is the state.
#guard (last (frame worked)).without (last (frame worked)) = {}
#guard (last (frame worked)).without {} = last (frame worked)
#guard ((last (frame (supposing true false))).without {}).path = ["s1"]
#guard (({ objections := [("C", "u2"), ("D", "u3")] } : RState).without
    { objections := [("C", "u2")] }).objections = [("D", "u3")]

/-! ## The kernel evaluates the trace -/

example : (trace (frame worked)).map (fun item => (item.1, item.2.commits.length)) =
    [("u1", 1), ("u2", 2), ("u3", 3), ("u4", 4)] := by
  decide +kernel
example : (last (frame (supposing true false))).path = ["s1"] := by decide +kernel

end BarocoTest.State.Step
