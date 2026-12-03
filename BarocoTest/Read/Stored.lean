import Baroco.Read.Stored

/-!
# Tests for `Baroco.Read.Stored`
-/

namespace BarocoTest.Read.Stored

open Baroco
open Baroco.Source
open Baroco.Oblig
open Baroco.Read

/-- A place of a paragraph. -/
def place (para start stop : Nat) : Place := ⟨⟨para⟩, ⟨start, stop⟩⟩

/-- A unit that the author asserts in the root context. -/
def unit (id : String) (para start stop : Nat) : TextUnit :=
  { id, place := place para start stop, force := .assert, holder := .author, ctx := .root }

/-- A reading of three paragraphs. The second paragraph has a supposition, and a unit of the
third paragraph is in its context. One chain has mentions in two paragraphs, and one chain
has its mention in the second paragraph only. -/
def reading : Reading :=
  { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text] }
    chains := [{ id := "e1", label := "x", kind := .abstract,
                 mentions := [place 1 0 1, place 2 4 5] },
               { id := "e2", label := "y", kind := .person, mentions := [place 2 0 1] },
               { id := "e3", label := "z", kind := .other, mentions := [] }]
    units := [unit "u1" 1 0 5, { unit "u2" 2 0 6 with force := .suppose },
              { unit "u3" 3 0 4 with ctx := .within "u2" }, unit "u4" 3 4 9]
    answers :=
      [(⟨⟨1⟩, .ref, 3⟩, .given (.reference (.chain "e1"))),
       (⟨⟨2⟩, .ref, 2⟩, .given (.reference (.chain "e1"))),
       (⟨⟨3⟩, .ref, 1⟩, .given (.reference (.chain "e2"))),
       (⟨⟨3⟩, .conn, 4⟩, .given (.inference ["u3"] "u4" .deductive)),
       (⟨⟨3⟩, .ref, 5⟩, .given (.reference (.chain "e1"))),
       (⟨⟨3⟩, .back, 6⟩, .given (.pointer (some (.words (place 2 0 3))))),
       (⟨⟨3⟩, .stance, 7⟩, .given (.support ["u1"])
          [{ body := .support ["u2"], status := .remote }]),
       (⟨⟨3⟩, .quest, 8⟩, .given (.question (some "u4")))]
    gist := some { thesis := some "u4", supports := ["u1", "u2"], unargued := ["u3"] } }

/-- The ids of the chains, of the units and of the answers of a reading. -/
def ids (subject : Reading) : List String × List String × List String :=
  (subject.chains.map (·.id), subject.units.map (·.id), subject.answers.map (·.1.toString))

/-! ## The paragraphs that a reading names -/

-- The paragraphs of the units, of the mentions, of the answers and of the words that an
-- answer names, in the order of their numbers.
#guard reading.namedParas = [⟨1⟩, ⟨2⟩, ⟨3⟩]
#guard ({ reader := reading.reader
          answers := [(⟨⟨5⟩, .back, 0⟩, .given (.pointer (some (.words (place 2 0 3)))))]
        } : Reading).namedParas = [⟨2⟩, ⟨5⟩]
#guard ({ reader := reading.reader } : Reading).namedParas = []

/-! ## A reading without the paragraphs that changed -/

-- With no paragraph to remove, the reading is the same.
#guard reading.without [] = reading
-- Without the first paragraph: its unit and its answer are removed, the chain keeps its
-- other mention, and the gist does not name the unit.
#guard ids (reading.without [⟨1⟩]) =
  (["e1", "e2", "e3"], ["u2", "u3", "u4"],
   ["O:p02:REF:2", "O:p03:REF:1", "O:p03:CONN:4", "O:p03:REF:5", "O:p03:BACK:6", "O:p03:QUEST:8"])
#guard (reading.without [⟨1⟩]).chains.map (·.mentions.length) = [1, 1, 0]
#guard (reading.without [⟨1⟩]).gist =
  some { thesis := some "u4", supports := ["u2"], unargued := ["u3"] }
-- Without the second paragraph, more goes: the chain whose mentions were all there, the unit
-- in the context of its supposition, and each answer that names one of these, or words of
-- the paragraph. An answer with an alternative that names such a thing goes too.
#guard ids (reading.without [⟨2⟩]) =
  (["e1", "e3"], ["u1", "u4"], ["O:p01:REF:3", "O:p03:REF:5", "O:p03:QUEST:8"])
#guard (reading.without [⟨2⟩]).gist =
  some { thesis := some "u4", supports := ["u1"], unargued := [] }
-- A gist whose thesis is removed is removed.
#guard (reading.without [⟨3⟩]).gist = none
#guard ids (reading.without [⟨3⟩]) =
  (["e1", "e2", "e3"], ["u1", "u2"], ["O:p01:REF:3", "O:p02:REF:2"])
#guard ids (reading.without [⟨1⟩, ⟨2⟩, ⟨3⟩]) = (["e3"], [], [])
-- The result is well-formed again: a second removal of the same paragraphs changes nothing.
#guard [[⟨1⟩], [⟨2⟩], [⟨3⟩], [⟨1⟩, ⟨3⟩]].all fun stale : List ParaId =>
  (reading.without stale).without stale == reading.without stale

/-- A chain of suppositions: each unit is in the context of the unit before it. -/
def nested : Reading :=
  { reader := reading.reader
    units := [{ unit "u1" 1 0 2 with force := .suppose },
              { unit "u2" 2 0 2 with force := .suppose, ctx := .within "u1" },
              { unit "u3" 3 0 2 with force := .suppose, ctx := .within "u2" },
              { unit "u4" 4 0 2 with ctx := .within "u3" }] }

-- The removal follows each context to its end.
#guard ids (nested.without [⟨1⟩]) = ([], [], [])
#guard ids (nested.without [⟨3⟩]) = ([], ["u1", "u2"], [])

/-! ## The map of a reading with stale paragraphs -/

/-- The reading of the tests with a map. One step has the connective of the third paragraph
as its marker, one step is in the context of the supposition of the second paragraph, and one
step has no marker. -/
def mapped : Reading :=
  { reading with
    units := reading.units.map fun unit => { unit with props := ["P1"] }
    map := { props := [{ id := "P1", gloss := "first" }, { id := "P2", gloss := "second" }]
             steps := [{ id := "s1", prems := ["P1"], concl := "P2", mode := .deductive
                         marker := some ⟨⟨3⟩, .conn, 4⟩, ctx := .root },
                       { id := "s2", prems := ["P2"], concl := "P1", mode := .defeasible
                         marker := none, ctx := .within "u2" },
                       { id := "s3", prems := ["P1"], concl := "P2", mode := .defeasible
                         marker := none, ctx := .root }]
             attacks := [{ id := "a1", src := "s3", tgt := "s1", how := .rebut },
                         { id := "a2", src := "s3", tgt := "s2", how := .undercut },
                         { id := "a3", src := "s3", tgt := "s3", how := .undercut }]
             thesis := some "P2" } }

/-- The ids of the steps and of the attacks of a reading. -/
def mapIds (subject : Reading) : List String × List String :=
  (subject.map.steps.map (·.id), subject.map.attacks.map (·.id))

-- With no stale paragraph, the map stays.
#guard (mapped.without []).map = mapped.map
-- A step goes if the answer to its marker is removed, and an attack goes with its step. A
-- proposition is in no paragraph: it stays, and the thesis stays.
#guard mapIds (mapped.without [⟨3⟩]) = (["s2", "s3"], ["a2", "a3"])
#guard (mapped.without [⟨3⟩]).map.props = mapped.map.props &&
  (mapped.without [⟨3⟩]).map.thesis = some "P2"
-- A step goes if the unit of its context is removed. The unit `u3` of the third paragraph is
-- in this context too: it goes, and the answer that names it goes, and so does the step with
-- the marker of this answer.
#guard mapIds (mapped.without [⟨2⟩]) = (["s3"], ["a3"])
-- A unit that stays keeps its propositions.
#guard ((mapped.without [⟨2⟩]).units.map (·.props)).eraseDups = [["P1"]]

/-! ## Stamps -/

/-- The stamp of a paragraph of a document of three paragraphs, of which the paragraphs with
the numbers `changed` have another text. -/
def stampOf (changed : List Nat) (para : ParaId) : Option String :=
  if para.number == 0 || para.number > 3 then none
  else some (if changed.contains para.number then s!"new-{para.number}" else s!"sha-{para.number}")

-- A stored reading has the stamp of each paragraph that it reads.
#guard (stamp (stampOf []) reading).stamps = [(⟨1⟩, "sha-1"), (⟨2⟩, "sha-2"), (⟨3⟩, "sha-3")]
#guard (stamp (stampOf []) reading).reading = reading
#guard (stamp (stampOf []) { reader := reading.reader }).stamps = []

-- With the same stamps, the stored reading is current. A paragraph with another stamp is
-- stale: the current part of the reading is the reading without this paragraph.
#guard (stamp (stampOf []) reading).current (stampOf []) = (reading, [])
#guard (stamp (stampOf []) reading).current (stampOf [2]) = (reading.without [⟨2⟩], [⟨2⟩])
#guard ((stamp (stampOf []) reading).current (stampOf [1, 3])).2 = [⟨1⟩, ⟨3⟩]
-- A paragraph that the document does not have, and a paragraph with no stamp, are stale.
#guard ((stamp (stampOf []) reading).current fun para =>
    if para.number == 3 then none else stampOf [] para).2 = [⟨3⟩]
#guard ({ reading, stamps := [(⟨1⟩, "sha-1")] } : Stored).current (stampOf []) =
  (reading.without [⟨2⟩, ⟨3⟩], [⟨2⟩, ⟨3⟩])

/-! ## The kernel evaluates the removal -/

example : ids (reading.without [⟨2⟩]) =
    (["e1", "e3"], ["u1", "u4"], ["O:p01:REF:3", "O:p03:REF:5", "O:p03:QUEST:8"]) := by
  decide +kernel

end BarocoTest.Read.Stored
