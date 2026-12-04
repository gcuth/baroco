import Lean
import Baroco
import Baroco.Logic.Tactic

/-!
# Audit of the compiled library

`scripts/forbidden.sh` reads the text of the sources. This module reads the
compiled environment, so it also finds a fault that a macro or an imported
tactic hides. The environment has each module of the executable (`Baroco`),
and the tactic set of the logic, which no module of the executable imports.

For each declaration in a module of `Baroco`, the audit rejects:

* a declaration that is an axiom;
* a use of an axiom outside `propext`, `Classical.choice` and `Quot.sound`.

On the checking path (each module of `Baroco` outside `Baroco.Wire`), the audit
also rejects a declaration that the kernel cannot evaluate, or that the compiler
replaces with different code: unsafe and opaque declarations (a partial
definition is opaque), `implemented_by`, `extern`, well-founded recursion and
partial fixpoints.

Lean generates helper declarations for the compiler, such as `f._unsafe_rec`
for a recursive definition `f` and `T.ctorIdx` for an inductive type `T`. The
audit does not look at a generated declaration. A fault of an author is in a
declaration that is not generated: a partial definition is opaque itself, and
a theorem that trusts the compiler uses an axiom itself.
-/

namespace BarocoTest.Audit

open Lean

/-- The axioms that a declaration of the library can use. -/
def permittedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Is `module` a module of the library? -/
def inLibrary (module : Name) : Bool := (`Baroco).isPrefixOf module

/-- Is `module` on the checking path? -/
def onCheckingPath (module : Name) : Bool :=
  inLibrary module && !(`Baroco.Wire).isPrefixOf module

/-- The faults that each declaration of the library can have. -/
def axiomFaults (info : ConstantInfo) (axioms : Array Name) : List String :=
  if info matches .axiomInfo _ then ["is an axiom"]
  else (axioms.toList.filter (!permittedAxioms.contains ·)).map (s!"uses the axiom {·}")

/-- The faults that a declaration on the checking path can have. -/
def pathFaults (env : Environment) (declName : Name) (info : ConstantInfo) : List String :=
  [(info.isUnsafe, "is unsafe"),
   (info matches .opaqueInfo _, "is opaque"),
   ((Compiler.getImplementedBy? env declName).isSome, "has implemented_by"),
   (isExtern env declName, "is extern"),
   ((Elab.WF.eqnInfoExt.find? env declName).isSome, "uses well-founded recursion"),
   ((Elab.PartialFixpoint.eqnInfoExt.find? env declName).isSome, "uses a partial fixpoint")]
    |>.filterMap fun (found, fault) => if found then some fault else none

/-- The faults of one declaration. `checkingPath` adds the rules of the checking path. -/
def faultsOf (checkingPath : Bool) (declName : Name) : CoreM (List String) := do
  let env ← getEnv
  let some info := env.find? declName | return ["is not in the environment"]
  let axioms ← collectAxioms declName
  return axiomFaults info axioms ++ (if checkingPath then pathFaults env declName info else [])

/--
Did Lean generate the declaration?

The test of Lean takes each private name as generated, so the name of a private
declaration is read without its private prefix: a private declaration of an
author is not taken as generated. But then the test does not find a private
type or a private constructor under its public name. For a helper of one of
them, the question is put for the same helper of a public type or constructor.
-/
def isGenerated (declName : Name) : CoreM Bool := do
  if ← isAutoDeclOrPrivate_Internal (privateToUserName declName) then return true
  let .str parent helper := declName | return false
  match (← getEnv).find? parent with
  | some (.inductInfo _) => isAutoDeclOrPrivate_Internal (.str ``Bool helper)
  | some (.ctorInfo _) => isAutoDeclOrPrivate_Internal (.str ``Bool.true helper)
  | _ => return false

/-- The declarations of the library, each with the flag "on the checking path", in name order. -/
def libraryDecls (env : Environment) : Array (Name × Bool) :=
  let modules := env.header.moduleNames
  let decls := env.constants.map₁.fold (init := #[]) fun decls declName _ =>
    match (env.getModuleIdxFor? declName).bind (modules[·]?) with
    | some module => if inLibrary module then decls.push (declName, onCheckingPath module) else decls
    | none => decls
  decls.qsort fun a b => a.1.lt b.1

/-- The faults of the library: one line for each fault. -/
def libraryFaults : CoreM (List String) := do
  let mut lines := []
  for (declName, checkingPath) in libraryDecls (← getEnv) do
    unless ← isGenerated declName do
      for fault in ← faultsOf checkingPath declName do
        lines := s!"{declName} {fault}" :: lines
  return lines.reverse

/-! ## The audit finds each kind of fault -/

namespace Fixture

/-- A total function. -/
def double (n : Nat) : Nat := n + n

/-- A total function with structural recursion. -/
def count : List Nat → Nat
  | [] => 0
  | _ :: rest => 1 + count rest

/-- An inductive type: Lean generates helpers for it. -/
inductive Colour where
  /-- The first value. -/
  | red
  /-- The second value. -/
  | green

/-- A private function that is not total. -/
private partial def hidden (n : Nat) : Nat := hidden (n + 1)

/-- A private inductive type: Lean generates helpers for it under its private name. -/
private inductive Secret where
  /-- The first value. -/
  | one
  /-- A value with a field: Lean generates helpers for the constructor. -/
  | two (n : Nat)

/-- A private function on the private type. -/
private def Secret.twice (_ : Secret) (n : Nat) : Nat := n + n

/-- A private function on the private type, with different compiled code. -/
@[implemented_by Secret.twice] private def Secret.size (_ : Secret) (n : Nat) : Nat := n

/-- A theorem that the kernel proves by evaluation. -/
theorem double_two : double 2 = 4 := by decide

/-- A theorem that uses a permitted axiom. -/
theorem classical (p : Prop) : p ∨ ¬p := Classical.em p

/-- An assumption. -/
axiom assumed : double 1 = 2

/-- A theorem that uses the assumption. -/
theorem usesAssumed : double 1 = 2 := assumed

/-- A theorem that trusts the compiler. -/
theorem trustsCompiler : double 3 = 6 := by native_decide

/-- A function that is not total. -/
partial def loop (n : Nat) : Nat := loop (n + 1)

/-- A function outside the logic. -/
unsafe def outside (n : Nat) : Nat := n

/-- A function with different compiled code. -/
@[implemented_by double] def replaced (n : Nat) : Nat := n

/-- A function with compiled code from C. -/
@[extern "baroco_test_foreign"] def foreign (n : Nat) : Nat := n

/-- A function that is not structurally recursive. -/
def halve (n : Nat) : Nat := if n < 2 then 0 else 1 + halve (n / 2)
termination_by n
decreasing_by omega

end Fixture

/-- Fail unless the faults of `declName` on the checking path are `expected`. -/
def expectFaults (declName : Name) (expected : List String) : CoreM Unit := do
  let found ← faultsOf (checkingPath := true) declName
  unless found == expected do
    throwError "{declName}: expected the faults {expected}, found {found}"

run_cmd Elab.Command.liftCoreM do
  expectFaults ``Fixture.double []
  expectFaults ``Fixture.count []
  expectFaults ``Fixture.double_two []
  expectFaults ``Fixture.classical []
  expectFaults ``Fixture.assumed ["is an axiom"]
  expectFaults ``Fixture.usesAssumed [s!"uses the axiom {``Fixture.assumed}"]
  expectFaults ``Fixture.loop ["is opaque"]
  expectFaults ``Fixture.outside ["is unsafe"]
  expectFaults ``Fixture.replaced ["has implemented_by"]
  expectFaults ``Fixture.foreign ["is extern"]
  expectFaults ``Fixture.halve ["uses well-founded recursion"]

-- Lean generates helpers; the declarations of an author are not generated, private or not.
run_cmd Elab.Command.liftCoreM do
  for declName in [``Fixture.Colour.ctorIdx, ``Fixture.Colour.casesOn,
      (``Fixture.count).str "_unsafe_rec"] do
    unless ← isGenerated declName do throwError "{declName} is generated"
  for declName in [``Fixture.double, ``Fixture.count, ``Fixture.Colour, ``Fixture.loop,
      ``Fixture.hidden, ``Fixture.assumed] do
    if ← isGenerated declName then throwError "{declName} is not generated"
  expectFaults ``Fixture.hidden ["is opaque"]

-- The helpers of a private type and of its constructors are generated. The private type, its
-- constructors and a private function in its namespace are not.
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let secret := ``Fixture.Secret
  for helper in ["ctorIdx", "casesOn", "recOn", "noConfusion"] do
    unless env.contains (secret.str helper) do throwError "{secret}.{helper} does not exist"
    unless ← isGenerated (secret.str helper) do throwError "{secret}.{helper} is generated"
  unless ← isGenerated ((``Fixture.Secret.two).str "injEq") do
    throwError "the helper injEq of a private constructor is generated"
  for declName in [secret, ``Fixture.Secret.one, ``Fixture.Secret.two, ``Fixture.Secret.size] do
    if ← isGenerated declName then throwError "{declName} is not generated"
  expectFaults ``Fixture.Secret.size ["has implemented_by"]

-- A theorem by `native_decide` uses at least one axiom outside the permitted set.
run_cmd Elab.Command.liftCoreM do
  let found ← faultsOf (checkingPath := false) ``Fixture.trustsCompiler
  if found.isEmpty then throwError "the audit accepted a theorem that trusts the compiler"

-- Off the checking path, only the axiom rules apply.
run_cmd Elab.Command.liftCoreM do
  let found ← faultsOf (checkingPath := false) ``Fixture.loop
  unless found.isEmpty do throwError "expected no fault off the checking path, found {found}"

-- Module names decide what the audit covers.
#guard inLibrary `Baroco && inLibrary `Baroco.Source.Token && !inLibrary `BarocoTest.Audit
#guard !inLibrary `Main
#guard onCheckingPath `Baroco.Source.Token && onCheckingPath `Baroco
#guard !onCheckingPath `Baroco.Wire && !onCheckingPath `Baroco.Wire.Words
#guard onCheckingPath `Baroco.Wireless

/-! ## The audit of the library -/

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  if (libraryDecls env).isEmpty then throwError "the audit found no declaration of the library"
  let faults ← libraryFaults
  unless faults.isEmpty do
    throwError "the library has faults:\n{"\n".intercalate faults}"

end BarocoTest.Audit
