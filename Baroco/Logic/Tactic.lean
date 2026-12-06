import Lean.Elab.Tactic
import Baroco.Logic.Den

/-!
# The tactic set of the logic

`baroco_fo` proves a statement `Entails Γ φ` whose forms are literals (the
specification, section 11.6). The server writes such a statement for a step,
and Lean checks the proof. A client gives no Lean code.

The macro tries a fixed list of scripts in order, and the first script that
proves the statement gives the proof. Each script first writes the statement
as a statement about a model (`baroco_unfold`): the premises are true in the
model, so the conclusion is true in it.

1. `grind`.
2. `simp_all`, if it proves the statement: a script that only makes the
   statement smaller is no proof.
3. `grind` with more case splits.
4. The denial of the conclusion is a hypothesis, each thing that a
   hypothesis says exists gets a name, each hypothesis about each thing gets
   an instance for each thing with a name (`baroco_instantiate`, two times),
   and then `grind`. This script proves a step in which a thing of a premise
   is the thing that the conclusion needs. The thing of a constant is a thing
   with a name too: a step can need a hypothesis about each thing for the
   thing of a constant.

No module of the executable imports this module: the executable does not
have the elaborator of Lean. The proof runner and the tests import it.
-/

namespace Baroco.Logic

/-- Write a goal `Entails Γ φ` with literal forms as a statement about a model: the premises
are a conjunction before an arrow, and each form is a statement about the relations of the
model. -/
macro "baroco_unfold" : tactic =>
  `(tactic| (
    intro D _ M
    set_option linter.unusedSimpArgs false in
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      false_imp_iff, implies_true, and_true, true_imp_iff, Form.den, Term.den, Form.tru, Form.ne,
      List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]))

open Lean Elab Tactic Meta in
/-- The things of the constants of a model that the hypotheses of a goal name: each term
`M.const c` of a hypothesis, one time. -/
private def namedConstants (context : LocalContext) : MetaM (Array Expr) := do
  let found ← IO.mkRef (#[] : Array Expr)
  for hypothesis in context do
    if hypothesis.isImplementationDetail then continue
    let statement ← instantiateMVars hypothesis.type
    statement.forEachWhere (fun e => e.isAppOfArity ``Model.const 3 && !e.hasLooseBVars)
      fun e => found.modify fun known => if known.contains e then known else known.push e
  found.get

open Lean Elab Tactic Meta in
/-- For each hypothesis of the goal that is a statement about each thing of a type, and for
each thing of this type with a name, add the instance of the hypothesis for this thing. A
thing with a name is a thing of the context, or the thing of a constant of the model in a
hypothesis. The tactic adds 200 instances at most. -/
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

/-- Make the denial of the conclusion a hypothesis, and give a name to each thing that a
hypothesis says exists. The goal is then `False`. -/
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

/-- Prove a statement `Entails Γ φ` with literal forms: the first script of the fixed list
that proves it. -/
macro "baroco_fo" : tactic =>
  `(tactic| first
    | (baroco_unfold; grind)
    | (baroco_unfold; simp_all; done)
    | (baroco_unfold; grind (splits := 30))
    | (baroco_unfold; baroco_refute; baroco_instantiate; baroco_instantiate; grind))

end Baroco.Logic
