-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Forms of definitions that the kernel runs faster, made from the definitions themselves. -/
import Lean
open Lean Meta Elab Command
namespace Quick
universe u v w
/-- A loop that calls itself through this name takes no stack. -/
def later {α : Sort u} (a : α) : α := a
/-- f n, with n evaluated first. -/
noncomputable def force {α : Type u} (f : Nat → α) (n : Nat) : α := Nat.rec (f 0) (fun k _ => f k.succ) n
theorem force_eq {α : Type u} (f : Nat → α) (n) : force f n = f n := by cases n <;> rfl
theorem unforced : (fun _ f n => f n) = @force.{u} := by funext _ f n; rw [force_eq]
theorem List.flat {α : Type u} {M : List α → Sort v} {B : List α → Sort w} (n c) (c' : ∀ a l, M l → M (a :: l)) (h : ∀ a l x, (c a l x).1 = c' a l x.1) (l) :
    (List.rec (motive := fun l => M l ×' B l) n c l).1 = List.rec n.1 c' l := by induction l; rfl; exact (h ..).trans (congrArg _ ‹_›)
theorem Nat.flat {M : Nat → Sort v} {B : Nat → Sort w} (n c) (c' : ∀ k, M k → M k.succ) (h : ∀ k x, (c k x).1 = c' k x.1) (k) :
    (Nat.rec (motive := fun k => M k ×' B k) n c k).1 = Nat.rec n.1 c' k := by induction k; rfl; exact (h ..).trans (congrArg _ ‹_›)
/-- Cases, recursions and instances are opened down to recursors. -/
def bare (e : Expr) : MetaM Expr := Meta.transform e (skipConstInApp := true) (pre := fun e => return if (← isProof e) then .done e else .continue) (post := fun e => do
  let env ← getEnv
  if e.isHeadBetaTarget then return .visit e.headBeta
  if let .letE _ _ v b _ := e then return .visit (b.instantiate1 v)
  if let .proj _ i x := e then return ((← projectCore? x i).map .visit).getD (.done e)
  let .const c ls := e.getAppFn | return .done e
  if let some p := env.getProjectionFnInfo? c then
    if let some x := e.getAppArgs[p.numParams]? then
      let y ← projectCore? (← if p.fromClass then withTransparency .instances (whnf x) else pure x) p.i
      return (if y.isSome then TransformStep.visit else .done) (mkAppN (y.getD (.proj p.ctorName.getPrefix p.i x)) (e.getAppArgs.extract (p.numParams + 1)))
  if isRecCore env c then return ((← withReducible (reduceRecMatcher? e)).map .visit).getD (.done e)
  if isMatcherCore env c ∨ isAuxRecursor env c ∨ isSparseCasesOn env c ∨ isBRecOnRecursor env c.getPrefix ∨ c matches .str _ "_f" ∨ c ∈ [``ite, ``cond, ``and, ``or, ``Nat.cast, ``Nat.blt, ``maxOfLe, ``minOfLe] then
    return .visit ((← instantiateValueLevelParams (← getConstInfo c) ls).beta e.getAppArgs)
  return .done e)
/-- The function in front is unfolded until a recursor or one of these shows. -/
partial def front (stay : Array Name) (e : Expr) : MetaM Expr := lambdaTelescope e fun xs b => do
  let b ← bare b
  if let .const c ls := b.getAppFn then if let .defnInfo d ← getConstInfo c then unless stay.contains c do
    return ← front stay (← mkLambdaFVars xs ((d.value.instantiateLevelParams d.levelParams ls).beta b.getAppArgs))
  if b.isLambda then front stay (← mkLambdaFVars xs b) else mkLambdaFVars xs b
/-- Cases that are handed x take it inside. -/
def inside (x e : Expr) : MetaM Expr := Meta.transform e (skipConstInApp := true) (pre := fun e => do
  let some (.recInfo r) := e.getAppFn.constName?.bind (← getEnv).find? | return .continue
  let a := e.getAppArgs; let more := a.extract (r.getMajorIdx + 1)
  unless more.any x.occurs do return .continue
  let type ← inferType e
  let mut f := mkApp (mkAppN (mkConst r.name ((← getLevel type) :: e.getAppFn.constLevels!.tail)) (a.extract 0 r.numParams)) (.lam `y (← inferType a[r.getMajorIdx]!) type .default)
  for c in a.extract (r.numParams + 1) r.getMajorIdx do
    f := mkApp f (← forallBoundedTelescope (← whnf (← inferType f)).bindingDomain! (← whnf (← inferType f)).bindingDomain!.getNumHeadForalls fun zs _ => do mkLambdaFVars zs (← bare (c.beta (zs ++ more))))
  return .visit (← Core.betaReduce (mkApp f a[r.getMajorIdx]!)))
partial def byCases (g : MVarId) : MetaM Unit := g.withContext do
  let t ← Core.betaReduce (← instantiateMVars (← g.getType)); let env ← getEnv
  if Kernel.isDefEq env (← getLCtx) t.appFn!.appArg! t.appArg! matches .ok true then return ← g.assign (← mkEqRefl t.appArg!)
  if t.appArg!.isLambda then let [g] ← g.apply (← mkConstWithFreshMVarLevels ``funext) | failure
                             return ← byCases (← g.intro1).2
  let y ← whnfCore t.appArg!
  (← g.cases (y.getArg! (← getConstInfoRec y.getAppFn.constName!).getMajorIdx).fvarId!).forM (byCases ·.mvarId)
/-- A recursion that reads only the last result drops the others. call rewrites the calls. -/
def flat (e : Expr) (call : Expr → Array Expr → MetaM Expr) : MetaM (Expr × Expr × Expr) := lambdaTelescope e fun xs b => do
  let .proj _ 0 r := b.getAppFn | pure (e, e, ← mkEqRefl e)
  let a := r.getAppArgs; let k := a.size
  let (plain, called, same) ← lambdaTelescope a[k - 2]! fun ys pair => do
    let first := Expr.proj ``PProd 0 ys.back!
    withLocalDeclD `r (← instantiateMVars (← inferType first)).headBeta fun v => do
      let step ← inside ys.back! (pair.getArg! 2); let same ← mkFreshExprMVar (← mkEq (pair.getArg! 2) step); byCases same.mvarId!
      let body := step.replace fun x => if x == first then v else none
      let called ← Meta.transform body (skipConstInApp := true) (pre := fun x => if x.getAppFn == v then .done <$> call v x.getAppArgs else pure .continue)
      pure (← mkLambdaFVars (ys.pop.push v) body, ← mkLambdaFVars (ys.pop.push v) called, ← mkLambdaFVars ys (← instantiateMVars same))
  let part (i : Nat) := lambdaTelescope a[k - 4]! fun ys t => mkLambdaFVars ys (t.getArg! i)
  let h ← mkAppOptM (`Quick ++ r.getAppFn.constName!.getPrefix ++ `flat) ((a.extract 0 (k - 4) ++ #[← part 0, ← part 1, a[k - 3]!, a[k - 2]!, plain, same, a[k - 1]!]).map some)
  let new := (← inferType h).appArg!; let by' (c : Expr) := mkLambdaFVars xs (mkAppN (mkAppN new.getAppFn ((new.getAppArgs.set! (k - 3) (a[k - 3]!.getArg! 2)).set! (k - 2) c)) b.getAppArgs)
  pure (← by' plain, ← by' called, ← xs.foldrM (fun x h => do mkFunExt (← mkLambdaFVars #[x] h)) (← b.getAppArgs.foldlM mkCongrFun h))
/-- e with the right side of h : c = d for the constant c. -/
def swap (x : Expr × Expr) (h : Name) : MetaM (Expr × Expr) := do
  let i ← getConstInfo h; let c := i.type.appFn!.appArg!
  let some a := x.1.find? (·.isConstOf c.constName!) | pure x
  let h := mkConst h (i.levelParams.map fun u => ((c.constLevels!.zip a.constLevels!).lookup (.param u)).getD 0); let d := (← inferType h).appArg!
  let new := x.1.replace fun y => if y == a then d else none
  if Kernel.isDefEq (← getEnv) {} a d matches .ok true then return (new, x.2)
  pure (new, ← mkEqTrans x.2 (← mkCongrArg (.lam `c (← inferType a) (← kabstract x.1 a) .default) h))
/-- Adds NAME and NAME.eq : term = NAME. With strict, calls evaluate a number first; with late, they take no stack. -/
elab "#derive " mode:(&"strict" <|> &"late")? n:ident " := " t:term:max hs:ident* : command => liftTermElabM do
  let e ← Term.levelMVarToParam (← instantiateMVars (← Term.elabTermAndSynthesize t none)); let hs ← hs.mapM (realizeGlobalConstNoOverload ·)
  let mode := mode.map (·.raw[0].getAtomVal)
  let (plain, called, h) ← flat (← front (← hs.mapM fun h => return (← getConstInfo h).type.appFn!.appArg!.constName!) e) fun r a => do
    if mode == "late" then return mkAppN (← mkAppM ``later #[r]) a
    if mode.isNone then return mkAppN r a
    let i := (a.findIdx? (·.isApp)).getD (a.size - 1)
    mkAppM ``force #[(Expr.lam `n (mkConst ``Nat) (mkAppN r (a.set! i (.bvar 0))) .default).eta, a[i]!]
  let h ← if let some f := called.find? (·.isConstOf ``force) then
    pure (mkApp6 (mkConst ``Eq.trans [← getLevel (← inferType e)]) (← inferType e) e plain called h
      (← mkCongrArg (.lam `c (← inferType f) (← kabstract called f) .default) (mkConst ``unforced f.constLevels!))) else mkExpectedTypeHint h (← mkEq e called)
  let (value, h) ← hs.foldlM (swap · ·) (called, h)
  let name := (← getCurrNamespace) ++ n.getId; let levelParams := (collectLevelParams {} e).params.toList
  addDecl (.defnDecl { name, levelParams, type := ← inferType e, value, hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  modifyEnv (addNoncomputable · name)
  addDecl (.thmDecl { name := name ++ `eq, levelParams, type := ← mkEq e (mkConst name (levelParams.map .param)), value := h })
end Quick
