import Baroco.Read.Reading

/-!
# Tests for `Baroco.Read.Reading`
-/

namespace BarocoTest.Read.Reading

open Baroco.Read
open Baroco.Oblig
open Baroco.Source

/-! ## The closed lists of a reading -/

-- The forces of the specification, section 7.4.
#guard Force.all.map (·.name) =
  ["assert", "suppose", "define", "stipulate", "question", "direct", "promise", "recall",
   "concede", "deny", "report", "exemplify", "quote", "meta", "aside"]
#guard Force.all.all fun force => Force.parse force.name == some force
#guard Force.parse "claim" = none
#guard ChainKind.all.map (·.name) =
  ["person", "group", "object", "place", "event", "abstract", "claim", "text", "other"]
#guard ChainKind.all.all fun kind => ChainKind.parse kind.name == some kind
-- A context is the root, or the supposition that opened it.
#guard [Ctx.root, .within "u3"].map (·.name) = ["root", "u3"]
#guard Ctx.parse "root" = .root && Ctx.parse "u3" = .within "u3"

/-! ## A reading -/

/-- The reader of the tests. -/
def reader : Reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text] }

/-- A unit of the first paragraph. -/
def unit (id : String) (start stop : Nat) (para : Nat := 1) : TextUnit :=
  { id, place := ⟨⟨para⟩, ⟨start, stop⟩⟩, force := .assert, holder := .author, ctx := .root }

/-- A chain with one mention in the first paragraph. -/
def chain (id : String) (start : Nat) : Chain :=
  { id, label := id, kind := .abstract, mentions := [⟨⟨1⟩, ⟨start, start + 1⟩⟩] }

/-- A reading whose sections are not in order. -/
def sent : Reading :=
  { reader
    chains := [chain "e2" 9, chain "e1" 16]
    units := [unit "u3" 15 26, unit "u1" 0 5, unit "u2" 7 14]
    answers := [(⟨⟨1⟩, .ref, 21⟩, .given (.reference (.chain "e1"))),
                (⟨⟨1⟩, .conn, 6⟩, .given (.inference ["u1"] "u2" .deductive))]
    gist := some { thesis := some "u3", supports := ["u1"], unargued := ["u1"] } }

/-- The ids of the chains, of the units and of the answers of a reading. -/
def ids (reading : Reading) : List String × List String × List String :=
  (reading.chains.map (·.id), reading.units.map (·.id), reading.answers.map (·.1.toString))

-- With no stored reading, the merge gives the sections that a call sends, in order: the
-- chains by id, the units by their words, the answers as the obligations are.
#guard ids (Reading.merge none sent) =
  (["e1", "e2"], ["u1", "u2", "u3"], ["O:p01:CONN:6", "O:p01:REF:21"])
#guard (Reading.merge none sent).gist = sent.gist && (Reading.merge none sent).reader = reader
-- A reading has the ids of its chains and of its units.
#guard (Reading.merge none sent).ids = ["e1", "e2", "u1", "u2", "u3"]

/-- The stored reading of the tests. -/
def stored : Reading := Reading.merge none sent

-- An item with the id of a stored item takes its place, and a new item is added.
#guard (fun reading : Reading => (ids reading, reading.units.map (·.place.span.stop)))
    (stored.merged { reader, units := [unit "u2" 7 15, unit "u4" 28 33] }) =
  ((["e1", "e2"], ["u1", "u2", "u3", "u4"], ["O:p01:CONN:6", "O:p01:REF:21"]),
   [5, 15, 26, 33])
#guard ((stored.merged { reader, chains := [{ chain "e1" 16 with label := "the first cause" }] }
    ).chains.map (·.label)) = ["the first cause", "e2"]
-- An answer to an obligation takes the place of the stored answer to it.
#guard (stored.merged { reader, answers := [(⟨⟨1⟩, .ref, 21⟩, .given (.reference .expletive)),
    (⟨⟨1⟩, .conn, 15⟩, .given .unrelated)] }).answers.map (fun (key, answer) =>
      (key.toString, answer.body.map (·.kind.name))) =
  [("O:p01:CONN:6", some "CONN"), ("O:p01:CONN:15", some "CONN"), ("O:p01:REF:21", some "REF")]
#guard ((stored.merged { reader, answers := [(⟨⟨1⟩, .ref, 21⟩, .given (.reference .expletive))] }
    ).answers.lookup ⟨⟨1⟩, .ref, 21⟩) = some (.given (.reference .expletive))

-- A call with no gist keeps the stored gist, and a call with a gist puts it in its place.
#guard (stored.merged { reader }).gist = sent.gist
#guard (stored.merged { reader, gist := some { thesis := none, supports := [], unargued := [] } }
    ).gist = some { thesis := none, supports := [], unargued := [] }
-- The record of the reader is that of the last call.
#guard (stored.merged { reader := { reader with independence := .shared } }).reader.independence =
  .shared

-- A call can remove items by their ids: a chain, a unit, or the answer to an obligation.
#guard ids (stored.merged { reader } ["u2", "e1", "O:p01:REF:21", "u9"]) =
  (["e2"], ["u1", "u3"], ["O:p01:CONN:6"])
-- An item that the same call sends stays.
#guard ids (stored.merged { reader, units := [unit "u2" 7 15] } ["u2", "u3"]) =
  (["e1", "e2"], ["u1", "u2"], ["O:p01:CONN:6", "O:p01:REF:21"])

-- The same call a second time changes nothing.
#guard stored.merged sent = stored
#guard (stored.merged { reader, units := [unit "u4" 28 33] }).merged
    { reader, units := [unit "u4" 28 33] } = stored.merged { reader, units := [unit "u4" 28 33] }

-- The units are in the order of their paragraphs and of their first words. Of two units that
-- start at one word, the longer one is first. Two units with one id stay two units, so a
-- check can see them.
#guard ((Reading.merge none { reader, units := [unit "u5" 0 3 2, unit "u4" 2 5, unit "u3" 0 2,
    unit "u2" 0 5, unit "u2" 0 5] }).units.map fun item => (item.id, item.place.para.number)) =
  [("u2", 1), ("u2", 1), ("u3", 1), ("u4", 1), ("u5", 2)]

/-! ## The map of a reading -/

/-- A step that the text does not signal. -/
def step (id : String) (prems : List String) (concl : String) : Baroco.Arg.Step :=
  { id, prems, concl, mode := .deductive, marker := none, ctx := .root }

/-- A call with a map whose sections are not in order. -/
def mapped : Reading :=
  { reader
    map := { props := [{ id := "P2", gloss := "second" }, { id := "P1", gloss := "first" }]
             steps := [step "s2" ["P2"] "P1", step "s1" ["P1"] "P2"]
             attacks := [{ id := "a2", src := "s1", tgt := "s2", how := .rebut },
                         { id := "a1", src := "s2", tgt := "s1", how := .undercut }]
             thesis := some "P1" } }

/-- The ids of the propositions, of the steps and of the attacks of a reading, and its
thesis. -/
def mapIds (reading : Reading) : List String × List String × List String × Option String :=
  (reading.map.props.map (·.id), reading.map.steps.map (·.id), reading.map.attacks.map (·.id),
   reading.map.thesis)

-- The items of a map are in the order of their ids, and the ids of a reading have them.
#guard mapIds (Reading.merge none mapped) =
  (["P1", "P2"], ["s1", "s2"], ["a1", "a2"], some "P1")
#guard (stored.merged mapped).ids =
  ["e1", "e2", "u1", "u2", "u3", "P1", "P2", "s1", "s2", "a1", "a2"]
-- An item of a call takes the place of the stored item with its id, and a new item is added.
-- The thesis of a call takes the place of the stored thesis; a call with no thesis keeps it.
#guard (fun reading : Reading => (mapIds reading, reading.map.props.map (·.gloss)))
    ((Reading.merge none mapped).merged
      { reader, map := { props := [{ id := "P1", gloss := "changed" }, { id := "P3", gloss := "third" }]
                         steps := [step "s3" ["P3"] "P1"], thesis := some "P3" } }) =
  ((["P1", "P2", "P3"], ["s1", "s2", "s3"], ["a1", "a2"], some "P3"),
   ["changed", "second", "third"])
#guard mapIds ((Reading.merge none mapped).merged { reader, units := [unit "u9" 0 2] }) =
  (["P1", "P2"], ["s1", "s2"], ["a1", "a2"], some "P1")
-- A call can remove items of the map by their ids.
#guard mapIds ((Reading.merge none mapped).merged { reader } ["P2", "s1", "a2"]) =
  (["P1"], ["s2"], ["a1"], some "P1")
-- A unit of a call has its propositions, in place of those of the stored unit.
#guard ((stored.merged { reader, units := [{ unit "u1" 0 5 with props := ["P1", "P2"] }] }).units.map
    (·.props)) = [["P1", "P2"], [], []]

/-! ## The reviews of a reading -/

/-- A review of the form of a proposition of the reader `b1`. -/
def review (prop : String) (answer : ReviewAnswer) (subject : String := "b1") : Review :=
  { reader := subject, prop, say := s!"{prop} in words", answer }

-- The reviews of a call are with the stored ones, in the order of the readers and then of
-- the propositions. A review of the call takes the place of the stored review of its form.
#guard (stored.merged { reader, reviews := [review "P2" .more, review "P1" .same] }).reviews =
  [review "P1" .same, review "P2" .more]
#guard (({ stored with reviews := [review "P1" .same, review "P2" .more] } : Reading).merged
    { reader, reviews := [review "P1" .less, review "P1" .different "a1"] }).reviews =
  [review "P1" .different "a1", review "P1" .less, review "P2" .more]
-- A call with no review keeps the stored reviews.
#guard (({ stored with reviews := [review "P1" .same] } : Reading).merged
    { reader, units := [unit "u4" 28 33] }).reviews = [review "P1" .same]
#guard ReviewAnswer.all.map (·.name) = ["same", "more", "less", "different"]
#guard ReviewAnswer.all.all fun answer => ReviewAnswer.parse answer.name == some answer

/-! ## The paragraphs that a reading reads -/

/-- A reading with units in two paragraphs and an answer in a third one. -/
def spread : Reading :=
  { reader
    units := [unit "u1" 0 3 4, unit "u2" 0 3 2]
    answers := [(⟨⟨7⟩, .ref, 0⟩, .given (.reference .generic))] }

/-- A reading with a mention of a chain in the first paragraph, and with an answer in the
fifth paragraph that names words of the second one. -/
def pointing : Reading :=
  { reader
    chains := [chain "e1" 3]
    answers := [(⟨⟨5⟩, .back, 0⟩, .given (.pointer (some (.words ⟨⟨2⟩, ⟨0, 3⟩⟩))))] }

-- A reading reads the paragraphs in which it has a unit or the answer to an obligation, in
-- the order of their numbers.
#guard stored.scope = [⟨1⟩] && spread.scope = [⟨2⟩, ⟨4⟩, ⟨7⟩]
-- A mention of a chain, and the words that an answer names, can be in a paragraph that the
-- reading does not read.
#guard pointing.scope = [⟨5⟩]
#guard ({ reader } : Reading).scope = []

/-! ## The kernel evaluates the merge -/

example : ids (stored.merged { reader, units := [unit "u4" 28 33] } ["e2"]) =
    (["e1"], ["u1", "u2", "u3", "u4"], ["O:p01:CONN:6", "O:p01:REF:21"]) := by
  decide +kernel

end BarocoTest.Read.Reading
