import Baroco.Logic.Modal
import Baroco.Logic.Prop
import Baroco.Logic.Search
import Baroco.Logic.Tactic

/-!
# Tests for `Baroco.Logic.Modal`

The letters `p` and `q` are the predicates 0 and 1. The relation of the
modality `m` is the predicate `2 + m`, and the world of a step is the
constant 0.
-/

namespace BarocoTest.Logic.Modal

open Baroco.Logic

/-- The letter `p`. -/
def p : Form := .atom 0 []

/-- The letter `q`. -/
def q : Form := .atom 1 []

/-- The first-order step of a modal step of the tests. -/
def stepOf (frames : List Frame) (Γ : List Form) (φ : Form) : List Form × Form :=
  modalStep 2 0 frames Γ φ

/-! ## Frame conditions and modal forms -/

#guard Frame.all.map (·.name) = ["K", "T", "S4", "S5", "KD45"]
#guard Frame.all.all fun frame => Frame.parse frame.name == some frame
#guard Frame.parse "S3" = none && Frame.parse "s5" = none

-- A propositional modal form has letters, connectives and modal operators only.
#guard (Form.box 0 (.imp p (.dia 1 q))).isModalProp && Form.fls.isModalProp
#guard !(Form.box 0 (.atom 0 [.const 0])).isModalProp && !(Form.all p).isModalProp &&
  !(Form.and p (.eq (.const 0) (.const 0))).isModalProp

/-! ## The translation -/

-- A letter is a predicate of the world of a term. A connective stays.
#guard p.world 2 (.var 0) = .atom 0 [.var 0] && p.world 2 (.const 4) = .atom 0 [.const 4]
#guard (Form.imp p (.not q)).world 2 (.const 0) =
  .imp (.atom 0 [.const 0]) (.not (.atom 1 [.const 0]))
-- `box` is about each world that the relation joins to this world, and `dia` about one. The
-- world of the term is under one quantifier more.
#guard Term.lift (.var 0) = .var 1 && Term.lift (.const 3) = .const 3
#guard (Form.box 0 p).world 2 (.var 0) =
  .all (.imp (.atom 2 [.var 1, .var 0]) (.atom 0 [.var 0]))
#guard (Form.dia 1 p).world 2 (.const 0) =
  .ex (.and (.atom 3 [.const 0, .var 0]) (.atom 0 [.var 0]))
#guard (Form.box 0 (.dia 0 p)).world 2 (.const 0) =
  .all (.imp (.atom 2 [.const 0, .var 0]) (.ex (.and (.atom 2 [.var 1, .var 0]) (.atom 0 [.var 0]))))
-- The translation turns a quantifier or an equality into falsehood.
#guard (Form.all p).world 2 (.const 0) = .fls &&
  (Form.eq (.const 0) (.const 1)).world 2 (.const 0) = .fls
-- The form of a step is about the world of a constant. A form with no modal operator has no
-- quantifier, and each connective of a modal form stays at its place.
#guard p.atHere 2 0 = .atom 0 [.const 0]
#guard (Form.or (.box 0 p) q).atHere 2 0 =
  .or (.all (.imp (.atom 2 [.const 0, .var 0]) (.atom 0 [.var 0]))) (.atom 1 [.const 0])

-- The conditions of the frames are premises, for the relation of each modality.
#guard (Frame.axioms 2 .k) = [] && (Frame.axioms 2 .t) = [Frame.reflexive 2]
#guard (Frame.axioms 2 .s4) = [Frame.reflexive 2, Frame.transitive 2]
#guard (Frame.axioms 2 .s5) = [Frame.reflexive 2, Frame.symmetric 2, Frame.transitive 2]
#guard (Frame.axioms 2 .kd45) = [Frame.serial 2, Frame.transitive 2, Frame.euclidean 2]
#guard frameAxioms 2 0 [.t, .k, .s4] =
  [Frame.reflexive 2, Frame.reflexive 4, Frame.transitive 4]
#guard stepOf [.t] [.box 0 p] p =
  ([Frame.reflexive 2, (Form.box 0 p).atHere 2 0], p.atHere 2 0)
-- The forms of a translation are closed, and they have no modal operator.
#guard ((stepOf [.s5, .kd45] [.box 0 (.dia 1 p)] (.dia 0 q)).1.all fun form =>
  form.isClosed && !form.isModal)

/-! ## Steps that are valid for their frame conditions -/

/-- Prove a modal step of the tests: the first-order step, with the tactic set. -/
macro "modal_step" : tactic =>
  `(tactic| (
    apply modalEntails_of_entails (base := 2) (here := 0)
    simp only [modalStep, frameAxioms, Frame.axioms, Frame.reflexive, Frame.transitive,
      Frame.symmetric, Frame.serial, Frame.euclidean, Form.atHere, Form.world, Term.lift,
      List.map_cons,
      List.map_nil, List.append_nil, List.nil_append, List.cons_append, Nat.add_zero, p, q]
    baroco_fo))

-- `K`: what is necessary of a conditional and of its condition is necessary of its result.
example : ModalEntails [] [.box 0 (.imp p q), .box 0 p] (.box 0 q) := by modal_step
example : ModalEntails [] [.not (.box 0 p)] (.dia 0 (.not p)) := by modal_step
-- `T`: what is necessary is true.
example : ModalEntails [.t] [.box 0 p] p := by modal_step
-- `S4`: what is necessary is necessary of necessity.
example : ModalEntails [.s4] [.box 0 p] (.box 0 (.box 0 p)) := by modal_step
-- `S5`: what is possible is necessary to be possible, and what is true is too.
example : ModalEntails [.s5] [.dia 0 p] (.box 0 (.dia 0 p)) := by modal_step
example : ModalEntails [.s5] [p] (.box 0 (.dia 0 p)) := by modal_step
example : ModalEntails [.s5] [.dia 0 (.box 0 p)] p := by modal_step
-- `KD45`: what is necessary is possible. The step needs the thing of the constant.
example : ModalEntails [.kd45] [.box 0 p] (.dia 0 p) := by modal_step
example : ModalEntails [.kd45] [.box 0 p] (.box 0 (.box 0 p)) := by modal_step
-- Two modalities, each with its condition.
example : ModalEntails [.s4, .s5] [.box 0 (.box 1 p)] (.box 1 p) := by modal_step

-- The truth table reads the connectives of a modal step: a modal operator with its body is
-- one letter.
#guard propValid (stepOf [] [.imp (.box 0 p) q, .box 0 p] q).1 (stepOf [] [.imp (.box 0 p) q, .box 0 p] q).2
#guard propValid (stepOf [.s5] [.box 0 p] (.or (.box 0 p) q)).1 (stepOf [.s5] [.box 0 p] (.or (.box 0 p) q)).2
#guard !propValid (stepOf [.t] [.box 0 p] p).1 (stepOf [.t] [.box 0 p] p).2
example : ModalEntails [.kd45] [.imp (.box 0 p) (.dia 0 q), .box 0 p] (.dia 0 q) :=
  modalEntails_of_entails (base := 2) (here := 0) (propValid_sound (by decide +kernel))

/-! ## Steps that are not valid: a countermodel on a finite frame -/

/-- Does the search find a countermodel of the first-order step of a modal step? The model
is a countermodel by computation. -/
def refuted (frames : List Frame) (Γ : List Form) (φ : Form) : Bool :=
  match Search.countermodel (stepOf frames Γ φ).1 (stepOf frames Γ φ).2 with
  | .found model =>
    (stepOf frames Γ φ).1.all (·.evalFin model []) && !(stepOf frames Γ φ).2.evalFin model []
  | .absent | .stopped => false

-- With no condition, what is necessary is possibly not true: a world with no possible world.
#guard refuted [] [.box 0 p] p
#guard refuted [] [.box 0 p] (.dia 0 p)
-- In `S5`, what is possible is possibly not necessary, and in `S4` it is possibly not
-- necessary to be possible.
#guard refuted [.s5] [.dia 0 p] (.box 0 p)
#guard refuted [.s4] [.dia 0 p] (.box 0 (.dia 0 p))
#guard refuted [.t] [p] (.box 0 p)
-- A valid step has no countermodel.
#guard !refuted [.t] [.box 0 p] p && !refuted [.s5] [.dia 0 p] (.box 0 (.dia 0 p))

-- A countermodel of the first-order step refutes the modal step. One world with no possible
-- world: each form is necessary there, and the letter is false.
example : ¬ ModalEntails [] [.box 0 p] p :=
  countermodel_refutes_modal (base := 2) (here := 0) { n := 0, pred := [], const := [0] }
    (by decide)
-- Two worlds, each possible from each: the letter is true at the first world only.
example : ¬ ModalEntails [.s5] [.dia 0 p] (.box 0 p) :=
  countermodel_refutes_modal (base := 2) (here := 0)
    { n := 1, pred := [(0, [[0]]), (2, [[1, 0], [0, 1], [1, 1], [0, 0]])], const := [0] }
    (by decide)

/-! ## The step as the checks read it -/

/-- A signature with two letters, a constant and two modalities. -/
def sig : Signature :=
  { preds := [⟨"P", 0, "it rains"⟩, ⟨"Q", 0, "the street is wet"⟩]
    consts := [⟨"here", "this place"⟩]
    modals := [⟨"know", .s5, "the reader knows that {0}", "for all that the reader knows, {0}"⟩,
               ⟨"ought", .kd45, "it is a duty that {0}", "it is permitted that {0}"⟩] }

#guard sig.frames = [.s5, .kd45]
#guard sig.modalIndex? "ought" = some 1 && sig.modalIndex? "may" = none
-- A modal step has at least one modal operator, and every form in it is a propositional
-- modal form.
#guard isModalStep [p] (.box 0 q) && isModalStep [.dia 1 p, q] p
#guard !isModalStep [p] q && !isModalStep [.box 0 p] (.all q) &&
  !isModalStep [.box 0 (.atom 0 [.const 0])] p
-- A modal step is its first-order step: the relations are the predicates 2 and 3, and the
-- world of the step is the constant 1.
-- The frame conditions are those of the modalities of the step.
#guard sig.framesFor [.box 0 p, q] = [.s5, .k] && sig.framesFor [.dia 1 (.box 1 p)] = [.k, .kd45]
#guard sig.framesFor [p] = [.k, .k] && sig.framesFor [.box 1 (.dia 0 p)] = [.s5, .kd45]
#guard sig.pose [.box 0 p] p = modalStep 2 1 [.s5, .k] [.box 0 p] p
#guard (sig.pose [.box 0 p] p).1.length = 4 && (sig.pose [.box 1 p] (.dia 1 p)).1.length = 4
#guard (sig.pose [.box 1 p] (.dia 0 p)).1.length = 7
-- Each other step is as it is.
#guard sig.pose [p, .imp p q] q = ([p, .imp p q], q)
#guard sig.pose [.box 0 p] (.all q) = ([.box 0 p], .all q)

end BarocoTest.Logic.Modal
