-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Rec
/- Copies as in Consts/Copy, also of proofs, matchers and strings. -/
open Lean Elab Meta Command
namespace Consts.Class
def alsoOurs := [``Nat.repr, ``Int.repr, ``instToStringNat, ``instToStringInt, ``String.join]
def mine (c : Name) : MetaM Bool := do
  let env ← getEnv; pure (alsoOurs.contains c || (← ours c) || c.getRoot != `Raised && (env.getModuleIdxFor? c).any fun i => let m := env.header.modules[i.toNat]!.module; m == `Consts.Reach || m.getPrefix == `Consts.Class)
/-- Propositions, types and abbreviations stand unfolded. -/
partial def opened (e : Expr) : MetaM Expr := do
  let mut table : NameMap (ConstantInfo × Expr) := {}
  for c in e.getUsedConstants do
    if let d@(.defnInfo v) ← getConstInfo c then if (v.type.getForallBody.isSort || (← isReducible c) && !(← isMatcher c) && !(← isProjectionFn c) && !isAuxRecursor (← getEnv) c && !isNoConfusion (← getEnv) c) && !(`below).isSuffixOf c && (← mine c) then
      table := table.insert c (d, ← opened v.value)
  pure <| e.replace fun
    | .lit (.strVal s) => some (mkApp (mkConst ``String.ofList) (toExpr s.toList))
    | .const c ls => (table.find? c).map fun (d, v) => v.instantiateLevelParams d.levelParams ls
    | _ => none
mutual
/-- The term with copies, and a proof of HEq. -/
partial def quicker (e : Expr) : M (Option (Expr × Expr)) := do
  let e ← opened e
  for c in e.getUsedConstants do lift c
  let table := (copies.getState (← getEnv)).get
  let rec gather (e : Expr) : StateRefT (Array (Expr × Expr)) MetaM Unit := e.forEach fun x => do
    if let .const c _ := x then if table.contains c ∧ !(← get).any (·.1 == x) then
      let t ← opened (← inferType x); gather t; modify (·.push (x, t))
  let (found, types) := (← (gather e).run #[]).2.unzip
  if found.isEmpty then return none
  let rec close (i : Nat) (xs : Array Expr) : MetaM Expr := do
    let put (t : Expr) := t.replace fun x => if x.isConst then (found.idxOf? x).bind (xs[·]?) else none
    if i < found.size then withLocalDeclD `x (put types[i]!) fun x => close (i + 1) (xs.push x) else mkLambdaFVars xs (put e)
  let F ← close 0 #[]
  let new := found.map fun x => let q := table.find? x.constName! |>.get!; (mkConst q.1 x.constLevels!, mkConst q.2 x.constLevels!)
  let congr ← withLocalDeclD `F (← inferType F) fun f => do mkLambdaFVars #[f] (← mkHCongrWithArity f found.size).proof
  return some (F.beta (new.map (·.1)), (found.zip new).foldl (fun p (a, b, h) => mkApp3 p a b h) (mkApp congr F))
partial def lift (c : Name) : M Unit := do
  if (← get).contains c || (copies.getState (← getEnv)).get.contains c then return
  modify (·.insert c)
  let d ← getConstInfo c
  let proof ← match d with | .thmInfo _ => pure true | .defnInfo _ => isProp d.type | _ => return
  unless proof || (← mine c) do return
  let c' := `Raised ++ c; let ls := d.levelParams.map mkLevelParam; let l ← getLevel d.type; let x := mkConst c ls; let y := mkConst c' ls
  let add (type value stmt pf : Expr) : MetaM Unit := do
    let env ← ofExceptKernelException ((← getEnv).addDeclCore 0 100000 (if proof then .thmDecl { name := c', levelParams := d.levelParams, type, value } else
      .defnDecl { name := c', levelParams := d.levelParams, type, value, hints := d.hints, safety := .safe }) none)
    let env ← ofExceptKernelException (env.addDeclCore 0 100000 (.thmDecl { name := c' ++ `eq, levelParams := d.levelParams, type := stmt, value := pf }) none)
    setEnv (copies.addEntry env (c, c', c' ++ `eq))
  try
    match ← quicker d.type with
    | some (type, h) =>
      let stmt := mkApp4 (mkConst ``HEq [l]) d.type x type y
      if proof then add type (mkApp4 (mkConst ``cast [0]) d.type type (mkApp4 (mkConst ``eq_of_heq [1]) (.sort 0) d.type type h) x) stmt (mkApp4 (mkConst ``proof_irrel_heq) d.type type x y)
      else if let some (value, h) ← quicker d.value! then add type value stmt h
    | none => unless proof do if let some (value, h) ← quicker d.value! then add d.type value (mkApp3 (mkConst ``Eq [l]) d.type x y) (mkApp4 (mkConst ``eq_of_heq [l]) d.type x y h)
  catch x => logInfo m!"{c} stays: {((← x.toMessageData.toString).take 150).toString.replace "\n" " "}"
end
elab "#raise " cs:ident* : command => liftTermElabM do
  let cs ← cs.mapM (realizeGlobalConstNoOverload ·); (cs.forM lift).run' {}
/-- From @f = @g: the copy of g stands for f. -/
elab "#refold " cs:ident* : command => liftTermElabM do
  for c in ← cs.mapM (realizeGlobalConstNoOverload ·) do
    let some (_, x@(.const f _), .const g _) := (← getConstInfo c).type.eq? | throwError "@f = @g"
    (lift g).run' {}
    let some (g', h) := (copies.getState (← getEnv)).get.find? g | modifyEnv (copies.addEntry · (f, g, c))
    addDecl (.thmDecl { name := c ++ `copy, levelParams := [], type := ← mkEq x (mkConst g'), value := ← mkEqTrans (mkConst c) (mkConst h) })
    modifyEnv (copies.addEntry · (f, g', c ++ `copy))
/-- kern, on the copies. -/
elab "brisk" : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal; let t ← instantiateMVars (← g.getType)
  let g ← if t.isEq then pure g else do
    let d ← mkDecide t; let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq d (mkConst ``true))
    g.assign (mkApp3 (mkConst ``of_decide_eq_true) t d.appArg! m); pure m.mvarId!
  let t ← instantiateMVars (← g.getType)
  let g ← match ← (quicker t).run' {} with | some (t', h) => g.replaceTargetEq t' (mkApp4 (mkConst ``eq_of_heq [1]) (.sort 0) t t' h) | none => pure g
  Tactic.replaceMainGoal [g]; Tactic.evalTactic (← `(tactic| kern))
end Consts.Class
