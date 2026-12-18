-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Str
/- Copies as in Consts/Copy, also of proofs, matchers and strings. -/
open Lean Elab Meta Command
namespace Consts
open KL.Ends in
def lengthy : Lineup → Bool | .ten S => !(S.cos.toList.drop 65599).isEmpty | .far .. | .every .. => true | .exact Z .. | .hybrid Z .. => 1024 < Z.turns | .menu P _ => P.reach.long
@[swift] theorem lengthy_eq : @KL.Ends.Lineup.lengthy = @lengthy := by
  funext U; cases U <;> try rfl
  simp only [lengthy, KL.Ends.Lineup.lengthy, KL.Ten.Settings.rows]; rw [Bool.eq_iff_iff]; refine decide_eq_true_iff.trans ?_; simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff, Array.length_toList]; constructor <;> intro _ <;> omega
def range (n : ℕ) : Array ℕ := ⟨List.range' 0 n⟩
@[swift] theorem range_eq : @Array.range = @range := funext fun _ => Array.ext' (Array.toList_range.trans List.range_eq_range')
open KL.Dsl KL.Dsl.Value in
noncomputable def onto (v : Value) : List Value → List Value := Value.rec (motive_2 := fun _ => List Value → List Value) (motive_3 := fun _ => List Value → List Value) (motive_4 := fun _ => List Value → List Value)
  (fun a => (atom a :: ·)) (fun n f ih l => node n f :: ih l) (fun f ih l => list f :: ih l) (fun e ih l => byLayer e :: ih l) (fun a b c d => (Value.size a b c d :: ·)) (fun a b c => (upTo a b c :: ·)) (secret :: ·)
  (fun n b ih l => once n b :: ih l) (fun a b => (automaton a b :: ·)) (fun a b x y l => choice a b :: x (y l)) (fun a b c d e ih l => times a b c d e :: ih l)
  (fun l => l) (fun _ _ x y l => x (y l)) (fun l => l) (fun _ _ x y l => x (y l)) (fun _ _ x => x) v
noncomputable def parts (v : KL.Dsl.Value) := onto v []
open KL.Dsl KL.Dsl.Value in
@[swift] theorem parts_eq : @Value.parts = @parts := funext fun v => by
  suffices ∀ l, onto v l = v.parts ++ l by rw [parts, this, List.append_nil]
  refine Value.rec (motive_1 := fun v => ∀ l, onto v l = v.parts ++ l) (motive_2 := fun f => ∀ l, (onto (node "" f) l).tail = partsOfFields f ++ l) (motive_3 := fun f => ∀ l, (onto (list f) l).tail = partsOfItems f ++ l) (motive_4 := fun q => ∀ l, onto q.2 l = q.2.parts ++ l)
    (fun _ _ => rfl) (fun _ _ h l => congrArg _ (h l)) (fun _ h l => congrArg _ (h l)) (fun _ h l => congrArg _ (h l)) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ h l => congrArg _ (h l)) (fun _ _ _ => rfl)
    (fun _ _ x y l => congrArg _ ((x _).trans ((congrArg _ (y l)).trans (List.append_assoc ..).symm))) (fun _ _ _ _ _ h l => congrArg _ (h l)) (fun _ => rfl) (fun ⟨_, _⟩ _ x y l => (x _).trans ((congrArg _ (y l)).trans (List.append_assoc ..).symm))
    (fun _ => rfl) (fun _ _ x y l => (x _).trans ((congrArg _ (y l)).trans (List.append_assoc ..).symm)) (fun _ _ h => h) v
def alsoOurs := [``Nat.repr, ``Int.repr, ``instToStringNat, ``instToStringInt, ``String.join]
def mine (c : Name) : MetaM Bool := do pure (alsoOurs.contains c || (← ours c) || c.getRoot != `Consts && ((← getEnv).getModuleIdxFor? c).any ((← getEnv).header.modules[·.toNat]!.module.getRoot ∈ [`Consts, `Sets]))
partial def noDefault (e : Expr) : Expr := e.replace fun x => if x.isAppOfArity ``optParam 2 then some (noDefault x.appFn!.appArg!) else none
partial def opened (e : Expr) : MetaM Expr := do
  let e := noDefault e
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
  let c' := (← getMainModule) ++ c; let ls := d.levelParams.map mkLevelParam; let l ← getLevel d.type; let x := mkConst c ls; let y := mkConst c' ls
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
  catch _ => pure ()
end
elab "#lift " cs:ident* : command => liftTermElabM do
  let cs ← cs.mapM (realizeGlobalConstNoOverload ·); (cs.forM lift).run' {}
partial def below (f : Name) (c : Name) : StateRefT (NameMap Bool) M Bool := do
  if c == f then return true
  if let some b := (← get).find? c then return b
  modify (·.insert c false)
  let d ← getConstInfo c
  let cs := d.type.getUsedConstants ++ if d matches .defnInfo _ && (← mine c) then d.value!.getUsedConstants else #[]
  let b := (← cs.mapM (below f)).any id
  modify (·.insert c b); unless b do (lift c : M Unit)
  return b
/-- All under the roots but what reads f. -/
elab "#lift_but " f:ident cs:ident* : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload f; let cs ← cs.mapM (realizeGlobalConstNoOverload ·); ((cs.forM (discard <| below f ·)).run' {}).run' {}
/-- From here on f gives way to the copy of g, by @f = @g. -/
elab "#memo " h:ident : command => liftTermElabM do
  let h ← realizeGlobalConstNoOverload h
  let some (_, f, g) := (← getConstInfo h).type.eq? | throwError "@f = @g"
  (lift g.constName!).run' {}
  let some (g', e) := (copies.getState (← getEnv)).get.find? g.constName! | throwError "no copy"
  addDecl (.thmDecl { name := (← getMainModule) ++ h, levelParams := [], type := ← mkEq f (mkConst g'), value := ← mkEqTrans (mkConst h) (mkConst e) })
  let n := (← getMainModule) ++ h; modifyEnv (copies.addEntry · (f.constName!, g', n))
/-- kern, on the copies. -/
elab "quick" : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal; let t ← instantiateMVars (← g.getType)
  let g ← if t.isEq then pure g else do
    let d ← mkDecide t; let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq d (mkConst ``true))
    g.assign (mkApp3 (mkConst ``of_decide_eq_true) t d.appArg! m); pure m.mvarId!
  let t ← instantiateMVars (← g.getType)
  let g ← match ← (quicker t).run' {} with | some (t', h) => g.replaceTargetEq t' (mkApp4 (mkConst ``eq_of_heq [1]) (.sort 0) t t' h) | none => pure g
  Tactic.replaceMainGoal [g]; Tactic.evalTactic (← `(tactic| kern))
end Consts
