import Baroco.Logic.Say

/-!
# Tests for `Baroco.Logic.Say`
-/

namespace BarocoTest.Logic.Say

open Baroco.Logic

/-- The signature of the worked example of the specification, with a predicate with no
argument and a constant. -/
def sig : Signature :=
  { preds := [⟨"Event", 1, "{0} is an event"⟩, ⟨"Causes", 2, "{0} caused {1}"⟩,
              ⟨"Before", 2, "{0} existed before {1}"⟩, ⟨"Rain", 0, "it rains"⟩]
    consts := [⟨"socrates", "Socrates"⟩]
    modals := [⟨"know", .s5, "the reader knows that {0}", "for all that the reader knows, {0}"⟩,
               ⟨"ought", .kd45, "it is a duty that {0}", "it is permitted that {0}"⟩] }

/-- `all e. Event(e) -> ex c. Causes(c, e)`: each event has some cause. -/
def eachHasACause : Form := .all (.imp (.atom 0 [.var 0]) (.ex (.atom 1 [.var 0, .var 1])))

/-- `ex c. all e. Event(e) -> Causes(c, e)`: one thing caused each event. -/
def oneCausedEach : Form := .ex (.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 1, .var 0])))

/-- `all c. (all e. Event(e) -> Causes(c, e)) -> all y. y != c -> Before(c, y)`. -/
def causeIsFirst : Form :=
  .all (.imp (.all (.imp (.atom 0 [.var 0]) (.atom 1 [.var 1, .var 0])))
    (.all (.imp (Form.ne (.var 0) (.var 1)) (.atom 2 [.var 1, .var 0]))))

/-- `ex x. all y. y != x -> Before(x, y)`: one thing existed before each other thing. -/
def oneIsFirst : Form := .ex (.all (.imp (Form.ne (.var 0) (.var 1)) (.atom 2 [.var 1, .var 0])))

/-! ## The forms of the worked example -/

#guard say sig eachHasACause =
  "for each thing x: if x is an event, then (for some thing y: y caused x)"
#guard say sig oneCausedEach = "for some thing x: for each thing y: if y is an event, then x caused y"
#guard say sig causeIsFirst =
  "for each thing x: if (for each thing y: if y is an event, then x caused y), then " ++
  "(for each thing y: if y is not x, then x existed before y)"
#guard say sig oneIsFirst = "for some thing x: for each thing y: if y is not x, then x existed before y"
-- The two readings of the first sentence have two texts.
#guard say sig eachHasACause != say sig oneCausedEach

/-! ## The rules of the text -/

-- A predicate is its template, a constant has its words, and a variable has the name of its
-- quantifier.
#guard say sig (.atom 0 [.const 0]) = "Socrates is an event" && say sig (.atom 3 []) = "it rains"
#guard say sig (.all (.all (.all (.atom 1 [.var 2, .var 0])))) =
  "for each thing x: for each thing y: for each thing z: x caused z"
#guard variableName 5 = "w" && variableName 6 = "x7"
-- The connectives. A part with a connective or a quantifier of its own is in brackets.
#guard say sig (.and (.atom 3 []) (.atom 0 [.const 0])) = "it rains and Socrates is an event"
#guard say sig (.or (.and (.atom 3 []) (.atom 3 [])) (.atom 3 [])) = "(it rains and it rains) or it rains"
#guard say sig (.iff (.atom 3 []) (.imp (.atom 3 []) (.atom 3 []))) =
  "it rains if and only if (if it rains, then it rains)"
#guard say sig (.imp (.ex (.atom 0 [.var 0])) (.atom 3 [])) =
  "if (for some thing x: x is an event), then it rains"
-- The denial of a form, of an equation and of a part in brackets.
#guard say sig (.not (.atom 3 [])) = "it is not so that it rains"
#guard say sig (.not (.or (.atom 3 []) (.atom 3 []))) = "it is not so that (it rains or it rains)"
#guard say sig (.all (.eq (.var 0) (.const 0))) = "for each thing x: x is Socrates"
#guard say sig (.ex (Form.ne (.var 0) (.const 0))) = "for some thing x: x is not Socrates"
#guard say sig (.not (.not (.atom 3 []))) = "it is not so that it is not so that it rains"
#guard say sig .fls = "a contradiction is true" && say sig Form.tru = "no contradiction is true"
-- The modal operators.
#guard say sig (.box 0 (.atom 3 [])) = "the reader knows that it rains"
#guard say sig (.dia 0 (.and (.atom 3 []) (.atom 3 []))) =
  "for all that the reader knows, (it rains and it rains)"
#guard say sig (.box 1 (.dia 1 (.atom 3 []))) = "it is a duty that it is permitted that it rains"
#guard say sig (.dia 4 (.atom 3 [])) = "it is possible for the modality 4 that it rains"
#guard say sig (.box 4 (.atom 3 [])) = "it is necessary for the modality 4 that it rains"
-- A part that the signature does not have gets a text with its number.
#guard say sig (.atom 9 [.const 3]) = "the predicate 9 is true of the constant 3"
#guard say sig (.atom 9 []) = "the predicate 9 is true"
#guard say sig (.atom 0 [.var 0]) = "the free variable 0 is an event"
-- The places of a template, in the order of the text.
#guard placesOf "{0} caused {1}" = [0, 1] && placesOf "{1} is after {0}, and {0} is first" = [1, 0, 0]
#guard placesOf "it rains" = [] && placesOf "{12} and {} and {x} and {3" = [12]
#guard placesOf "{{2}} and {0}{1}" = [2, 0, 1]
-- A place has its number as `fill` writes it: with no zero before the first digit.
#guard placesOf "{00} and {01} and {10} and {0}" = [10, 0]
#guard fill "{00} and {0}" ["a"] = "{00} and a"
-- A template with a place for no argument keeps the place.
#guard fill "{0} gave {1} to {2}" ["a", "b"] = "a gave b to {2}"
#guard fill "{1} is before {0}, and {0} is after {1}" ["a", "b"] = "b is before a, and a is after b"

/-! ## Models in words -/

/-- The countermodel of the first step of the worked example: two events, and each caused
the other one. The constant is the second thing. -/
def twoEvents : FinModel :=
  { n := 1, pred := [(0, [[0], [1]]), (1, [[0, 1], [1, 0]])], const := [1] }

#guard sayModel sig twoEvents =
  ["The situation has 2 things: a and b.", "Socrates is b.", "a is an event.", "b is an event.",
   "a caused b.", "b caused a.", "Each other atomic statement is false."]
-- A model with one thing, with a fact of a predicate with no argument, and with no fact.
#guard sayModel sig { n := 0, pred := [(3, [[]])] } =
  ["The situation has one thing: a.", "Socrates is a.", "it rains.",
   "Each other atomic statement is false."]
#guard sayModel { preds := [⟨"Event", 1, "{0} is an event"⟩] } { n := 2 } =
  ["The situation has 3 things: a, b and c.", "Each other atomic statement is false."]
-- A row of a table with a number that is no thing of the model, or with a wrong number of
-- things, is no fact. A table of a predicate that the signature does not have is not listed.
#guard sayModel { preds := [⟨"Event", 1, "{0} is an event"⟩] }
    { n := 0, pred := [(0, [[0], [3], [0, 0]]), (5, [[0]])] } =
  ["The situation has one thing: a.", "a is an event.", "Each other atomic statement is false."]
-- The facts of a predicate are in the order of their things, each one time: the order of
-- the rows of a table does not change the text.
#guard sayModel sig { n := 1, pred := [(1, [[1, 1], [1, 0], [0, 1], [1, 0]]), (0, [[1], [0]])] } =
  ["The situation has 2 things: a and b.", "Socrates is a.", "a is an event.", "b is an event.",
   "a caused b.", "b caused a.", "b caused b.", "Each other atomic statement is false."]
#guard listed [] = "nothing" && listed ["a"] = "a" && listed ["a", "b", "c"] = "a, b and c"
#guard thingName 0 = "a" && thingName 7 = "h" && thingName 8 = "a9"

/-! ## The kernel -/

-- The texts are for a reader, and no verdict rests on them: the kernel does not compute a
-- text. It computes which parts of a form get brackets.
example : eachHasACause.isCompound = true ∧ (Form.not eachHasACause).isCompound = false := by
  decide +kernel

/-! ## Kripke models in words -/

-- The model of a modal step: the predicate 4 is the relation of the modality `know`, the
-- predicate 5 that of `ought`, and the constant 1 is the world of the step.
#guard sayKripke sig { n := 1, pred := [(3, [[1], [0], [1]]), (4, [[1, 0], [0, 0]]), (5, [[0, 1]])]
                       const := [0, 1] } =
  ["The situation has 2 possible worlds: w1 and w2.", "The step is about the world w2.",
   "In the world w1, it rains.", "In the world w2, it rains.",
   "For the modality know, the world w1 is possible from the world w1.",
   "For the modality know, the world w1 is possible from the world w2.",
   "For the modality ought, the world w2 is possible from the world w1.",
   "Each other letter is false in each world, and no other world is possible from a world."]
-- One world with no possible world. A predicate with an argument is no letter, and a row
-- with a wrong number of things or with a number that is no world is no fact.
#guard sayKripke sig { n := 0, pred := [(0, [[0]]), (3, [[], [4]]), (4, [[0, 3], [0]])] } =
  ["The situation has one possible world: w1.", "The step is about the world w1.",
   "Each other letter is false in each world, and no other world is possible from a world."]

end BarocoTest.Logic.Say
