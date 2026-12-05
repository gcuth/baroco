import Baroco.Report.Argdown

/-!
# Tests for the argument maps in Argdown syntax
-/

namespace BarocoTest.Report.Argdown

open Baroco
open Baroco.Report
open Baroco.Read

/-- A step of the root context with no marker. -/
def step (id : String) (prems : List String) (concl : String) (mode : Mode := .deductive) :
    Arg.Step :=
  { id, prems, concl, mode, marker := none, ctx := .root }

/-- A reading of the reader `reader` with the map `map`. -/
def reading (reader : String) (map : Arg.ArgMap) : Reading :=
  { reader := { id := reader, role := .blind, independence := .fresh, saw := [.text] }, map }

/-- A map with two steps of the author, a step of an opponent that attacks them in three
ways, and a step with no premise. -/
def map : Arg.ArgMap :=
  { props := [{ id := "P1", gloss := "Each event has a cause." },
              { id := "C1", gloss := "One thing caused each event." },
              { id := "P2", gloss := "The first cause was before each other thing." },
              { id := "C2", gloss := "One thing was first." },
              { id := "N1", gloss := "No thing caused each event." }]
    steps := [step "s1" ["P1"] "C1", step "s2" ["C1", "P2"] "C2" .defeasible,
              step "s3" [] "N1"]
    attacks := [{ id := "a1", src := "s3", tgt := "s1", how := .rebut },
                { id := "a2", src := "s3", tgt := "s2", how := .undermine, on := some "P2" },
                { id := "a3", src := "s3", tgt := "s2", how := .undercut }]
    thesis := some "C2" }

-- A text of a reader is one line, and it starts no comment.
#guard argdownText "One\nthing\tcaused it." == "One thing caused it."
#guard argdownText "see http://x and a//b" == "see http:/ /x and a/ /b"
#guard argdownText "a///b" == "a/ / /b" && argdownText "a/b" == "a/b"

-- Each proposition is a statement, the thesis has a tag, each step is an argument with its
-- premises, its mode and its conclusion, and the attacks are below the step that attacks.
#guard argdownBlocks (reading "b1" map) ==
  ["[b1 P1]: Each event has a cause.",
   "[b1 C1]: One thing caused each event.",
   "[b1 P2]: The first cause was before each other thing.",
   "[b1 C2]: One thing was first.",
   "[b1 N1]: No thing caused each event.",
   "[b1 C2] #thesis",
   "<b1 s1>",
   "(1) [b1 P1]\n--\ndeductive\n--\n(2) [b1 C1]",
   "<b1 s2>",
   "(1) [b1 C1]\n(2) [b1 P2]\n--\ndefeasible\n--\n(3) [b1 C2]",
   "<b1 s3>\n    +> [b1 N1]",
   "<b1 s3>\n    -> [b1 C1]\n    -> [b1 P2]\n    _> <b1 s2>"]

-- An attack that undermines with no premise, and an attack on a step that the map does not
-- have, point at the step.
#guard (argdownBlocks (reading "b1"
  { map with attacks := [{ id := "a1", src := "s3", tgt := "s2", how := .undermine },
                         { id := "a2", src := "s3", tgt := "s9", how := .rebut }] })).getLast? ==
  some "<b1 s3>\n    -> <b1 s2>\n    -> <b1 s9>"

-- The document has a section for each reading with a map, with an empty line between each
-- two elements.
#guard renderArgdown "essay-3f9a@v001"
    [reading "a1" { props := [{ id := "P1", gloss := "It is so." }] }, reading "b1" {},
     reading "b2" { props := [{ id := "P1", gloss := "It is not so." }], thesis := some "P1" }] ==
  "# Argument maps of essay-3f9a@v001\n\n## Reader a1\n\n[a1 P1]: It is so.\n\n" ++
  "## Reader b2\n\n[b2 P1]: It is not so.\n\n[b2 P1] #thesis\n"

-- A version with no map says so in a comment.
#guard renderArgdown "essay-3f9a@v001" [reading "b1" {}] ==
  "# Argument maps of essay-3f9a@v001\n\n// No reading of this version has an argument map.\n"

end BarocoTest.Report.Argdown
