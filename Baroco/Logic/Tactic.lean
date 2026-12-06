import Lean.Elab.Tactic
import Baroco.Logic.Den

/-!
# Tactic set

`baroco_fo` proves a statement `Entails Γ φ` whose forms are literals. The
server writes such a statement for a step, and Lean checks the proof. A
client never supplies Lean code.

The macro tries a fixed list of scripts in order and uses the first that
succeeds. Every script first unfolds the statement into a claim about a model
(`baroco_unfold`): if the premises are true in the model, so is the
conclusion.

1. `grind`.
2. `simp_all`, but only if it closes the goal: a script that merely
   simplifies the statement is not a proof.
3. `grind` with more case splits.
4. Assume the negated conclusion, name every element that a hypothesis says
   exists, instantiate every universal hypothesis at every named element
   (`baroco_instantiate`, twice), then run `grind`. This proves steps where
   an element from a premise is the witness the conclusion needs. The element
   a constant denotes also counts as named, since a step can need a universal
   hypothesis instantiated at a constant.

No module of the executable imports this one, because the executable does not
include Lean's elaborator. The proof runner and the tests import it.
-/

namespace Baroco.Logic

/-- Unfolds a goal `Entails Γ φ` with literal forms into a statement about a model: the
premises become a conjunction before an arrow, and every form becomes a statement about the
model's relations. -/
macro "baroco_unfold" : tactic =>
  `(tactic| (
    intro D _ M
    set_option linter.unusedSimpArgs false in
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      false_imp_iff, implies_true, and_true, true_imp_iff, Form.den, Term.den, Form.tru, Form.ne,
      List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]))

open Lean Elab Tactic Meta in
/-- The constants of the model that the hypotheses mention: every closed term `M.const c` in
a hypothesis, without duplicates. -/
private def namedConstants (context : LocalContext) : MetaM (Array Expr) := do
  let found ← IO.mkRef (#[] : Array Expr)
  for hypothesis in context do
    if hypothesis.isImplementationDetail then continue
    let statement ← instantiateMVars hypothesis.type
    statement.forEachWhere (fun e => e.isAppOfArity ``Model.const 3 && !e.hasLooseBVars)
      fun e => found.modify fun known => if known.contains e then known else known.push e
  found.get

open Lean Elab Tactic Meta in
/-- Instantiates every universal hypothesis over a type at every named element of that type,
and adds the instances as hypotheses. A named element is a local of the context, or a
constant of the model that a hypothesis mentions. The tactic adds at most 200 instances. -/
elab "baroco_instantiate" : tactic => withMainContext do
  let context ← getLCtx
  let constants ← namedConstants context
  let mut instances : Array (Expr × Expr) := #[]
  for hypothesis in context do
    if hypothesis.isImplementationDetail then continue
    let statement ← instantiateMVars hypothesis.type
    unless ← isProp statement do continue
    let .forallE _ domain body _ := statement | continue
    unless body.hasLooseBVars do continue
    if ← isProp domain then continue
    for thing in context do
      if thing.isImplementationDetail then continue
      if instances.size ≥ 200 then break
      if ← isDefEq thing.type domain then
        instances := instances.push
          (body.instantiate1 thing.toExpr, mkApp hypothesis.toExpr thing.toExpr)
    for thing in constants do
      if instances.size ≥ 200 then break
      if ← isDefEq (← inferType thing) domain then
        instances := instances.push (body.instantiate1 thing, mkApp hypothesis.toExpr thing)
  let mut goal ← getMainGoal
  for (statement, proof) in instances do
    let asserted ← goal.assert `instance statement proof
    let (_, next) ← asserted.intro1P
    goal := next
  replaceMainGoal [goal]

/-- Assumes the negated conclusion and names every element that a hypothesis says exists.
The goal becomes `False`. -/
macro "baroco_refute" : tactic =>
  `(tactic| (
    intro premises
    apply Classical.byContradiction
    intro denied
    revert premises denied
    set_option linter.unusedSimpArgs false in
    simp only [and_imp, forall_exists_index, not_exists, Classical.not_forall, Classical.not_imp,
      Classical.not_not, not_and, not_or, exists_imp, not_true_eq_false, not_false_eq_true]
    intros))

/-- Proves a statement `Entails Γ φ` with literal forms by the first script in the fixed list
that succeeds. -/
macro "baroco_fo" : tactic =>
  `(tactic| first
    | (baroco_unfold; grind)
    | (baroco_unfold; simp_all; done)
    | (baroco_unfold; grind (splits := 30))
    | (baroco_unfold; baroco_refute; baroco_instantiate; baroco_instantiate; grind))

end Baroco.Logic
