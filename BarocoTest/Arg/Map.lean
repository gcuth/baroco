import Baroco.Arg.Map

/-!
# Tests for `Baroco.Arg.Map`
-/

namespace BarocoTest.Arg.Map

open Baroco.Arg
open Baroco.Oblig
open Baroco.Read

/-! ## The closed lists -/

-- The kinds of a proposition and the ways of an attack, with their names on the wire.
#guard PropKind.all.map (·.name) = ["claim", "definition", "observation", "value", "other"]
#guard PropKind.all.all fun kind => PropKind.parse kind.name == some kind
#guard PropKind.parse "fact" = none
#guard How.all.map (·.name) = ["rebut", "undercut", "undermine"]
#guard How.all.all fun how => How.parse how.name == some how
#guard How.parse "attack" = none

/-! ## A map -/

/-- The map of the worked example of the specification, appendix C: the first step has the
marker `So`, and the second one has the marker `Therefore`. A third step is not signalled,
and it attacks the first one. -/
def worked : ArgMap :=
  { props := [{ id := "P1", gloss := "Each event has some cause." },
              { id := "C1", gloss := "One thing caused each event." },
              { id := "P2", gloss := "What caused each event was before each other thing." },
              { id := "C2", gloss := "One thing was before each other thing.", kind := .claim },
              { id := "D1", gloss := "An event is a change.", kind := .definition }]
    steps := [{ id := "s1", prems := ["P1"], concl := "C1", mode := .deductive
                marker := some ⟨⟨1⟩, .conn, 6⟩, ctx := .root },
              { id := "s2", prems := ["C1", "P2"], concl := "C2", mode := .deductive
                marker := some ⟨⟨1⟩, .conn, 27⟩, ctx := .root },
              { id := "s3", prems := ["D1"], concl := "P1", mode := .defeasible
                marker := none, ctx := .within "u2" }]
    attacks := [{ id := "a1", src := "s3", tgt := "s1", how := .undermine, on := some "P1" }]
    thesis := some "C2" }

-- A proposition has the kind `claim` if the reader gives no kind.
#guard (worked.props.map (·.kind.name)).eraseDups = ["claim", "definition"]
-- The ids of a map are those of its propositions, of its steps and of its attacks.
#guard worked.ids = ["P1", "C1", "P2", "C2", "D1", "s1", "s2", "s3", "a1"]
#guard (worked.prop? "C1").map (·.gloss) = some "One thing caused each event." &&
  worked.prop? "C9" = none
#guard (worked.step? "s2").map (·.prems) = some ["C1", "P2"] && worked.step? "P1" = none
-- The steps that a connective signals: a step that the text does not signal has no marker.
#guard (worked.markedBy ⟨⟨1⟩, .conn, 6⟩).map (·.id) = ["s1"]
#guard worked.markedBy ⟨⟨1⟩, .conn, 15⟩ = []
-- A reading with no item of a map and no thesis has no layer L5.
#guard ({} : ArgMap).isEmpty && !worked.isEmpty && !({ thesis := some "C2" } : ArgMap).isEmpty

/-! ## The arguments of a map -/

/-- A defeasible step that the text does not signal. -/
def step (id : String) (prems : List String) (concl : String) : Step :=
  { id, prems, concl, mode := .defeasible, marker := none, ctx := .root }

-- The steps that argue for a proposition are the steps with a premise that conclude it.
#guard (worked.arguing "C1").map (·.id) = ["s1"] && (worked.arguing "P1").map (·.id) = ["s3"]
#guard worked.arguing "P2" = [] && worked.arguing "X" = []
-- A step with no premise is a position of a holder, and no argument.
#guard ({ steps := [step "o" [] "Q", step "a" ["P"] "Q", step "b" ["R"] "Q"] } : ArgMap).arguing
    "Q" = [step "a" ["P"] "Q", step "b" ["R"] "Q"]
-- The leaves under a step: its premises with no argument, and the leaves under each step
-- that argues for one of its premises.
#guard (worked.steps.map worked.leaves) = [["D1"], ["D1", "P2"], ["D1"]]
#guard ({} : ArgMap).leaves (step "a" ["P", "Q", "P"] "R") = ["P", "Q"]
#guard ({} : ArgMap).leaves (step "a" [] "R") = []
-- A premise with two arguments has the leaves of each.
#guard ({ steps := [step "a" ["P"] "Q", step "b" ["R", "S"] "Q", step "c" ["Q", "T"] "U"] } :
    ArgMap).leaves (step "c" ["Q", "T"] "U") = ["P", "R", "S", "T"]
-- The steps of a circle have no leaf, and a leaf of a step that argues for a proposition of
-- the circle is a leaf of each of them.
#guard ({ steps := [step "a" ["P"] "Q", step "b" ["Q"] "P"] } : ArgMap).leaves
    (step "a" ["P"] "Q") = []
#guard ({ steps := [step "a" ["P"] "Q", step "b" ["Q"] "P", step "d" ["U"] "P"] } :
    ArgMap).leaves (step "a" ["P"] "Q") = ["U"]

/-- A map of `2 * depth` steps: two steps argue for each proposition `P0`, `P1`, and so on,
and each of the two has the next proposition as its premise. -/
def doubled (depth : Nat) : ArgMap :=
  { steps := (List.range depth).flatMap fun level =>
      [step s!"a{level}" [s!"P{level + 1}"] s!"P{level}",
       step s!"b{level}" [s!"P{level + 1}"] s!"P{level}"] }

-- The search for the leaves takes each proposition one time: a map with 2 to the power 60
-- paths from a step to its leaf has an answer at once.
#guard (doubled 60).leaves (step "top" ["P0"] "T") = ["P60"]

/-! ## The kernel evaluates the lists of a map -/

example : (worked.ids.length, (worked.markedBy ⟨⟨1⟩, .conn, 27⟩).map (·.concl)) =
    (9, ["C2"]) := by
  decide +kernel
example : worked.steps.map worked.leaves = [["D1"], ["D1", "P2"], ["D1"]] := by decide +kernel

end BarocoTest.Arg.Map
