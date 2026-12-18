-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Batteries.Lean.NameMapAttribute
import Consts.Quote
import Consts.Derived
/- Copies of definitions in which functions give way to equal ones that the kernel evaluates faster. -/
open Lean Elab Meta Command
namespace Consts
initialize copies : NameMapExtension (Name × Name) ← registerNameMapExtension _
initialize registerBuiltinAttribute {
  name := `swift, descr := "@f = @g", add n _ _ := do
    let some (_, .const f _, .const g _) := (← getConstInfo n).type.eq? | throwError "@f = @g"
    modifyEnv (copies.addEntry · (f, g, n)) }
abbrev M := StateRefT NameSet MetaM
def ours (c : Name) : MetaM Bool := do
  let env ← getEnv
  let some i := env.getModuleIdxFor? c | return true
  return env.header.modules[i.toNat]!.module.getRoot ∉ [`Mathlib, `Init, `Std, `Lean, `Batteries, `Consts, `Sets]
noncomputable section
def size (a : Int) : Int := most a (neg a)
example : @Int.add = add ∧ @Int.mul = mul ∧ @Int.decLe = decLe ∧ @Int.decLt = decLt ∧ (max : Int → _) = most ∧ (min : Int → _) = least ∧ (abs : Int → _) = size := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> kern
end
/-- Arithmetic on numbers without its instances. -/
def plainly (x : Expr) : Option Expr := do
  guard !x.hasLooseBVars
  let .const f _ := x.getAppFn | none
  if x.isConst then return mkConst (← [(``Int.decLe, ``decLe), (``Int.decLt, ``decLt)].lookup f)
  let a := x.getAppArgs
  let .const t _ := a[0]! | none
  guard (t = ``Int ∨ t = ``Nat); let z : Bool := t = ``Int
  if f = ``OfNat.ofNat ∧ a.size = 3 ∧ a[1]!.isRawNatLit then return if z then mkApp (mkConst ``Int.ofNat) a[1]! else a[1]!
  let (n, i, j) ← [(``HAdd.hAdd, 4, ``add, ``Nat.add), (``HMul.hMul, 4, ``mul, ``Nat.mul), (``HSub.hSub, 4, ``sub, ``Nat.sub), (``HDiv.hDiv, 4, ``Int.ediv, ``Nat.div), (``HMod.hMod, 4, ``Int.emod, ``Nat.mod),
    (``HPow.hPow, 4, ``Int.pow, ``Nat.pow), (``HOr.hOr, 4, .anonymous, ``Nat.lor), (``Neg.neg, 2, ``neg, .anonymous), (``Max.max, 2, ``most, .anonymous), (``Min.min, 2, ``least, .anonymous),
    (``abs, 3, ``size, .anonymous), (``Nat.cast, 2, ``Int.ofNat, .anonymous)].lookup f
  let g := if z then i else j
  guard (g ≠ .anonymous ∧ n = a.size ∧ (n = 4 → a[2]! == a[0]! ∧ (a[1]! == a[0]! ∨ f = ``HPow.hPow)))
  return mkConst g
mutual
/-- The term with copies, and a proof of equality. -/
partial def swifter (e : Expr) (plain := true) : M (Option (Expr × Expr)) := do
  for c in e.getUsedConstants do copy c
  let table := (copies.getState (← getEnv)).get
  let new (x : Expr) : Option Expr := (if plain then plainly x else none) <|> do let .const c l := x | none
                                                                                 return mkConst (← table.find? c).1 l
  let rec gather (e : Expr) : StateRefT (Array (Expr × Expr)) MetaM Unit := e.forEach' fun x => do
    let some y := new x | return true
    unless (← get).any (·.2 == y) do
      if x.isConst then gather (← inferType x)
      modify (·.push (x, y))
    return false
  let found := (← (gather e).run #[]).2
  if found.isEmpty then return none
  let rec close (i : Nat) (xs : Array Expr) : MetaM Expr := do
    let put (t : Expr) := t.replace fun x => (new x).bind fun y => (found.findIdx? (·.2 == y)).bind (xs[·]?)
    if h : i < found.size then withLocalDeclD `x (put ((← inferType found[i].1).replace fun x => if x.isAppOfArity ``optParam 2 then some x.appFn!.appArg! else none)) fun x => close (i + 1) (xs.push x) else mkLambdaFVars xs (put e)
  let F ← close 0 #[]
  let congr ← mkHCongrWithArity F found.size
  let pf ← found.foldlM (init := congr.proof) fun p (a, b) => return mkApp3 p a b (← match table.find? (a.constName?.getD .anonymous) with | some q => pure (mkConst q.2 a.constLevels!) | none => mkEqRefl a)
  let e' := F.beta (found.map (·.2)); let t ← inferType e
  return some (e', mkApp4 (mkConst ``eq_of_heq [← getLevel t]) t e e' pf)
partial def copy (c : Name) : M Unit := do
  if (← get).contains c || (copies.getState (← getEnv)).get.contains c then return
  modify (·.insert c)
  let .defnInfo d ← getConstInfo c | return
  unless ← ours c do return
  let c' := (← getMainModule) ++ c ++ `swift; let ls := d.levelParams.map mkLevelParam; let l ← getLevel d.type
  let add (type value stmt pf : Expr) : MetaM Unit := withOptions (Elab.async.set · false) do
    let env ← getEnv
    let env ← ofExceptKernelException (env.addDeclCore 20000000 3000 (.defnDecl { d with name := c', all := [c'], type, value }) none)
    let env ← ofExceptKernelException (env.addDeclCore 20000000 3000 (.thmDecl { name := c' ++ `eq, levelParams := d.levelParams, type := stmt, value := pf }) none)
    setEnv (copies.addEntry env (c, c', c' ++ `eq))
  try
    if let some (type, h) ← swifter d.type false then
      let value ← forallTelescope type fun xs b => do
        unless b.isAppOfArity ``Decidable 1 do throwError "no instance"
        let some p ← unfoldDefinition? b.appArg! | throwError "no instance"
        let i ← synthInstance (mkApp b.appFn! (← zetaReduce p)); mkLambdaFVars xs (((← swifter i).map (·.1)).getD i)
      add type value (mkApp4 (mkConst ``HEq [l]) d.type (mkConst c ls) type (mkConst c' ls))
        (mkApp6 (mkConst ``Subsingleton.helim [l]) d.type type (← synthInstance (mkApp (mkConst ``Subsingleton [l]) d.type)) h (mkConst c ls) (mkConst c' ls))
      setReducibleAttribute c'; addInstance c' .global 1000
    else
      let by' (plain : Bool) : M Unit := do if let some (value, h) ← swifter d.value plain then add d.type value (mkApp3 (mkConst ``Eq [l]) d.type (mkConst c ls) (mkConst c' ls)) h
      tryCatch (by' true) fun _ => by' false
  catch _ => pure ()
end
elab "#copy " cs:ident* : command => liftTermElabM do
  let cs ← cs.mapM (realizeGlobalConstNoOverload ·); (cs.forM copy).run' {}
/-- kern, on the copies. -/
elab "swift" : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal; let t ← instantiateMVars (← g.getType)
  let g ← if t.isEq then pure g else do
    let d ← mkDecide t; let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq d (mkConst ``true))
    g.assign (mkApp3 (mkConst ``of_decide_eq_true) t d.appArg! m); pure m.mvarId!
  let g ← match ← (swifter (← instantiateMVars (← g.getType))).run' {} with | some (t', h) => g.replaceTargetEq t' h | none => pure g
  Tactic.replaceMainGoal [g]; Tactic.evalTactic (← `(tactic| kern))
end Consts
