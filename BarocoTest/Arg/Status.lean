import Baroco.Arg.Status

/-!
# Tests for `Baroco.Arg.Status`
-/

namespace BarocoTest.Arg.Status

open Baroco.Arg

/-- A defeasible step that the text does not signal. -/
def step (id : String) (prems : List String) (concl : String) : Step :=
  { id, prems, concl, mode := .defeasible, marker := none, ctx := .root }

/-- An attack that rebuts. -/
def attack (src tgt : String) : Attack := { id := s!"{src}-{tgt}", src, tgt, how := .rebut }

/-- The propositions that a map establishes under its own attacks, if a reader accepts the
propositions `accepted` as they are. -/
def known (map : ArgMap) (accepted : List String) : List String :=
  map.established map.labels accepted.contains

/-- A chain of two steps, and a second argument for the conclusion of the first one. -/
def chain (attacks : List Attack := []) : ArgMap :=
  { steps := [step "a" ["P"] "Q", step "b" ["Q", "S"] "T", step "d" ["U"] "Q",
              step "x" ["N"] "M", step "y" ["V"] "W"]
    attacks }

-- A premise with no argument is established if the reader accepts it, and a conclusion is
-- established if a step that is in has it, with each premise established.
#guard known (chain) ["P", "S"] = ["P", "S", "Q", "T"]
#guard known (chain) ["P", "S", "U", "N"] = ["P", "S", "U", "N", "Q", "M", "T"]
-- A premise that the reader does not accept establishes nothing.
#guard known (chain) ["P"] = ["P", "Q"]
#guard known (chain) ["S"] = ["S"]
#guard known (chain) [] = []
-- One of the two arguments for a proposition is enough.
#guard known (chain) ["U", "S"] = ["S", "U", "Q", "T"]
-- A step that is out establishes nothing: the text does not get its claim for free.
#guard known (chain [attack "x" "a"]) ["P", "S", "N"] = ["P", "S", "N", "M"]
#guard known (chain [attack "x" "a"]) ["P", "S", "U", "N"] = ["P", "S", "U", "N", "Q", "M", "T"]
#guard known (chain [attack "x" "a", attack "y" "d"]) ["P", "S", "U", "N", "V"] =
  ["P", "S", "U", "N", "V", "M", "W"]
-- A proposition with an argument is not established because the reader accepts it: the
-- function of the reader is for the propositions with no argument.
#guard known (chain [attack "x" "a", attack "y" "d"]) ["Q", "S", "N", "V"] =
  ["S", "N", "V", "M", "W"]
-- A step with no premise is a position: it establishes nothing, and its conclusion is a
-- proposition with no argument.
#guard known { steps := [step "o" [] "Q", step "b" ["Q"] "T"] } [] = []
#guard known { steps := [step "o" [] "Q", step "b" ["Q"] "T"] } ["Q"] = ["Q", "T"]
-- The steps of a circle establish nothing, and an argument from outside establishes each of
-- their conclusions.
#guard known { steps := [step "a" ["P"] "Q", step "b" ["Q"] "P"] } ["P", "Q"] = []
#guard known { steps := [step "a" ["P"] "Q", step "b" ["Q"] "P", step "d" ["U"] "P"] } ["U"] =
  ["U", "P", "Q"]

/-- A chain of 30 steps: each step has the conclusion of the step before it as its premise. -/
def long : ArgMap :=
  { steps := (List.range 30).map fun level => step s!"s{level}" [s!"P{level}"] s!"P{level + 1}" }

-- Each round adds one conclusion of a long chain.
#guard (known long ["P0"]).length = 31 && (known long ["P0"]).getLast? = some "P30"
#guard known long ["P1"] = []
-- A step establishes its conclusion if it is in and each premise is known.
#guard ArgMap.standsOn [("a", .accepted)] ["P"] (step "a" ["P"] "Q")
#guard !ArgMap.standsOn [("a", .out)] ["P"] (step "a" ["P"] "Q")
#guard !ArgMap.standsOn [("a", .accepted)] [] (step "a" ["P"] "Q")
#guard !ArgMap.standsOn [] ["P"] (step "a" ["P"] "Q")

/-! ## The kernel evaluates the status -/

example : known (chain [attack "x" "a"]) ["P", "S", "N"] = ["P", "S", "N", "M"] := by
  decide +kernel

end BarocoTest.Arg.Status
