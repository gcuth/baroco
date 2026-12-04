import Baroco.State.Render
import BarocoTest.State.Step

/-!
# Tests for `Baroco.State.Render`
-/

namespace BarocoTest.State.Render

open Baroco
open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.State
open BarocoTest.State.Step (frame worked unit obligation reader step profile)

/-- The blocks of a document with one paragraph. -/
def blocks : List Block :=
  segment "Every event has a cause. So one thing caused it. I will show this below.".toList

/-! ## A list -/

-- A list has its title with the number of its items, and then a line for each item. A list
-- with no item says so.
#guard listed "Chains" ["e1", "e2"] = ["Chains: 2.", "- e1", "- e2"]
#guard listed "Chains" [] = ["Chains: none."]
-- A list with more items than the text shows has its last items, and says so.
#guard (listed "Commitments" ((List.range 30).map toString)).length = 31
#guard (listed "Commitments" ((List.range 31).map toString)).take 2 =
  ["Commitments: 31. The last 30:", "- 1"]
#guard (listed "Commitments" ((List.range 31).map toString)).getLast? = some "- 30"
#guard shownItems = 30

/-! ## A commitment -/

-- A commitment has its unit, its holder, its proposition with the gloss of the map, and its
-- ground.
#guard commitText (frame worked) profile
    { holder := .author, prop := "P1", polarity := true, ground := .bare, unit := "u1" } =
  "u1 author: P1 \"P1\" (bare)"
-- A ground that an argument gives names its step, a denial has the word `not`, and a
-- proposition that the map does not have has its id only.
#guard commitText (frame worked) profile
    { holder := .named "smith", prop := "X", polarity := false, ground := .argued "s1"
      unit := "u2" } =
  "u2 smith: not X (argued by s1)"
-- A ground that the profile does not accept says so.
#guard commitText (frame worked) { name := "sceptic", grounds := ["argued"] }
    { holder := .author, prop := "P1", polarity := true, ground := .bare, unit := "u1" } =
  "u1 author: P1 \"P1\" (bare, not accepted)"
#guard propText (frame worked) "C2" = "C2 \"C2\"" && propText (frame worked) "Z" = "Z"

/-! ## A state -/

/-- A reading with a supposition, a promise and an objection. -/
def reading : Reading :=
  { reader
    chains := [{ id := "e1", label := "the cause", kind := .abstract, mentions := [] }]
    units := [{ unit "s1" 0 5 with force := .suppose }, unit "u2" 6 10]
    answers := [(⟨⟨1⟩, .prom, 12⟩, .given (.promise "a proof" .missing)),
                (⟨⟨1⟩, .quest, 0⟩, .given (.question none))]
    map := { props := [{ id := "C", gloss := "One thing caused it." }] } }

/-- The obligations of that reading. -/
def asked : List Obligation :=
  [obligation .quest 0 6, obligation .prom 12 14 (.trigger "i will")]

/-- A state with an item of each field. -/
def state : RState :=
  { defined := ["event"], chains := ["e1"], path := ["s1"]
    commits := [{ holder := .author, prop := "C", polarity := true, ground := .supposed
                  unit := "s1" }]
    questions := ["O:p01:QUEST:0"], promises := ["O:p01:PROM:12"]
    objections := [("C", "u2")] }

-- A state has the list of each field, in the order of the fields. A chain has its label, a
-- supposition and an obligation have their words, a promise has what the text promises, and
-- an objection has the proposition that it is against and its unit.
#guard stateLines blocks (frame reading asked) profile state =
  ["Defined terms: 1.", "- event",
   "Chains: 1.", "- e1 \"the cause\"",
   "Commitments: 1.", "- s1 author: C \"One thing caused it.\" (supposed, not accepted)",
   "Open suppositions: 1.", "- s1 p01 [0, 5) \"Every event has a cause\"",
   "Open questions: 1.", "- O:p01:QUEST:0 p01 [0, 6) \"Every event has a cause.\"",
   "Open promises: 1.", "- O:p01:PROM:12 p01 [12, 14) \"I will\": a proof",
   "Objections with no reply: 1.", "- to C \"One thing caused it.\" from u2"]
#guard stateLines blocks (frame reading asked) profile {} =
  ["Defined terms: none.", "Chains: none.", "Commitments: none.", "Open suppositions: none.",
   "Open questions: none.", "Open promises: none.", "Objections with no reply: none."]
-- What a unit changed is one list. Each item has the name of its sort.
#guard changeLines "Added by the unit" blocks (frame reading asked) profile state =
  ["Added by the unit: 7.", "- term event", "- chain e1 \"the cause\"",
   "- commitment s1 author: C \"One thing caused it.\" (supposed, not accepted)",
   "- supposition s1 p01 [0, 5) \"Every event has a cause\"",
   "- question O:p01:QUEST:0 p01 [0, 6) \"Every event has a cause.\"",
   "- promise O:p01:PROM:12 p01 [12, 14) \"I will\": a proof",
   "- objection to C \"One thing caused it.\" from u2"]
#guard changeLines "Removed by the unit" blocks (frame reading asked) profile {} =
  ["Removed by the unit: none."]
-- A promise with no gloss has its words only, and an item that the reading does not have
-- has its id only.
#guard stateLines blocks
    (frame { reading with answers := [(⟨⟨1⟩, .prom, 12⟩, .given (.promise "" .missing))] } asked)
    profile
    { promises := ["O:p01:PROM:12", "O:p09:PROM:1"], chains := ["e9"], path := ["s9"] } =
  ["Defined terms: none.", "Chains: 1.", "- e9", "Commitments: none.",
   "Open suppositions: 1.", "- s9", "Open questions: none.",
   "Open promises: 2.", "- O:p01:PROM:12 p01 [12, 14) \"I will\"", "- O:p09:PROM:1",
   "Objections with no reply: none."]

/-! ## The kernel evaluates the text of a state -/

example : listed "Chains" ["e1"] = ["Chains: 1.", "- e1"] := by decide +kernel
example : (stateLines [] (frame reading asked) profile state).length = 14 := by decide +kernel

end BarocoTest.State.Render
