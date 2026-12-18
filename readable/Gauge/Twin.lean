-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Twins: from a definition of the text, the same on plain values and the proof that it means this. -/
import Gauge.Freeze
import Gauge.Rule
open Lean Meta Elab Command Term
namespace Readable.Gauge
section
variable [Setting] {α β α' β' : Type} [Sem α β] [Sem α' β'] {ω : World}
theorem den_app {f : α → α'} {g : β → β'} {a b} (h : den ω f g) (h' : den ω a b) : den ω (f a) (g b) := h ω le_rfl a b h'
theorem den_lam {f : α → α'} {g : β → β'} (h : ∀ ω', ω ≤ ω' → ∀ a b, den ω' a b → den ω' (f a) (g b)) : den ω f g := h
theorem den_later {ω' : World} {a : α} {b} (le : ω' ≤ ω) (h : den ω' a b) : den ω a b := Sem.mono le h
theorem den_lam_same {α} [Sem α α] [Same α] {f : α → α'} {g : α → β'} (h : ∀ a, den ω (f a) (g a)) : den ω f g :=
  fun _ le a _ e => Same.iff.1 e ▸ Sem.mono le (h a)
theorem den_refl {α} [Sem α α] [Same α] (ω : World) (a : α) : den ω a a := Same.iff.2 rfl
theorem den_eq {α} [Sem α α] [Same α] {a b : α} (h : den ω a b) : a = b := Same.iff.1 h
theorem den_of_eq {a a' : α} {b : β} (e : a = a') (h : den ω a' b) : den ω a b := e ▸ h
theorem den_dite {c} [Decidable c] {a a' b b'} (h : ∀ u, den ω (a u : α) (b u)) (g : ∀ u, den ω (a' u : α) (b' u)) :
    den ω (dite c a a') (dite c b b') := by split; exacts [h _, g _]
@[denG] theorem den_ndrec {ι : Type} {i j : ι} {e : i = j} {a : α} {b} (h : den ω a b) : den ω (Eq.ndrec (motive := fun _ => α) a e) b := by cases e; exact h
end
instance : Plain Prop := {}
def Ball {α : Type} (l : List α) (p : α → Prop) : Prop := ∀ x ∈ l, p x
def Every {α : Type} (p : α → Prop) : Prop := ∀ x, p x
/-- Twins have their names in this namespace. -/
def here (n : Name) : Name := if (`Readable.Gauge).isPrefixOf n then n else n.replacePrefix `Readable `Readable.Gauge

structure Scope where
  (setting ω : Expr)
  /-- Variables with their meanings and the proofs. -/
  known : List (FVarId × Expr × Expr) := []
partial def bare (e : Expr) : Expr := e.replace fun x => if x.isOptParam || x.isAutoParam then some (bare x.appFn!.appArg!) else if x.isHeadBetaTarget then some (bare x.headBeta) else none
def Scope.sem (c : Scope) (α : Expr) : MetaM (Option (Expr × Expr)) := do
  let α := bare α
  unless (← whnfR (← inferType α)) == .sort 1 do return none
  let β ← mkFreshExprMVar (mkSort 1)
  let .some i ← trySynthInstance (mkApp3 (mkConst ``Sem) c.setting α β) | return none
  return some (← instantiateMVars β, i)
def Scope.same (c : Scope) (α : Expr) : MetaM Bool := do
  let α := bare α
  let some (β, i) ← c.sem α | return false
  unless ← withReducible (isDefEq α β) do return false
  return (← trySynthInstance (mkApp3 (mkConst ``Same) c.setting α i)) matches .some _
def Scope.reads (c : Scope) (e : Expr) : Bool := e.hasAnyFVar fun x => c.known.any (·.1 == x)
/-- A lemma on values of these types, applied without checks. The kernel checks the whole. -/
def Scope.by (c : Scope) (rule : Name) (types args : Array Expr) : MetaM Expr := do
  let all ← types.mapM fun α => do
    let some (β, i) ← c.sem α | throwError "no meaning for the type{indentExpr α}"
    pure (bare α, β, i)
  return mkAppN (mkConst rule) (#[c.setting] ++ all.flatMap (fun q => #[q.1, q.2.1]) ++ all.map (·.2.2) ++ #[c.ω] ++ args)
def Scope.claim (c : Scope) (e v : Expr) : MetaM Expr := do
  let α := bare (← inferType e)
  let some (β, i) ← c.sem α | throwError "no meaning for the type{indentExpr α}"
  return mkApp7 (mkConst ``Sem.den) c.setting α β i c.ω e v
/-- It has a meaning other than itself. -/
def Scope.deep (c : Scope) (e : Expr) : MetaM Bool := do let α ← inferType e; return (← c.sem α).isSome && !(← c.same α)
/-- The plain parts that read values with a meaning. -/
partial def Scope.atoms (c : Scope) (e : Expr) : MetaM (Array Expr) := do
  unless c.reads e do return #[]
  match e with
  | .lam .. | .forallE .. | .letE .. =>
    let inner (xs : Array Expr) (b : Expr) : MetaM (Array Expr) := do
      let mut l ← c.atoms b
      for x in xs do
        let d ← x.fvarId!.getDecl; l := l ++ (← c.atoms d.type); if let some v := d.value? (allowNondep := true) then l := l ++ (← c.atoms v)
      return if l.any (·.hasAnyFVar fun y => xs.contains (.fvar y)) then #[e] else l
    if e.isForall then forallBoundedTelescope e (some 1) inner else if e.isLet then pure #[e] else lambdaBoundedTelescope e 1 inner
  | .mdata _ x => c.atoms x
  | .proj _ _ x => if ← c.deep x then pure #[e] else c.atoms x
  | .fvar _ => pure #[e]
  | _ =>
    let args := e.getAppArgs
    if c.reads e.getAppFn || (← args.anyM fun a => pure (c.reads a) <&&> c.deep a) then return #[e]
    let l ← args.flatMapM c.atoms
    if (← c.same (← inferType e)) && (← l.anyM fun t => return !(← c.same (← inferType t))) then pure #[e] else pure l

def structureCases? (e : Expr) : MetaM (Option Expr) := do
  let .const n _ := e.getAppFn | return none
  unless isCasesOnRecursor (← getEnv) n && isStructure (← getEnv) n.getPrefix do return none
  let .inductInfo i ← getConstInfo n.getPrefix | return none
  let args := e.getAppArgs; let x := args[i.numParams + 1]!
  let fields ← (getStructureFields (← getEnv) i.name).mapM (mkProjection x)
  return some ((args[i.numParams + 2]!.beta fields).beta args[i.numParams + 3:])
/-- A case distinction that names some constructors, as one that names all. -/
def fullCases (e : Expr) : MetaM (Expr × Expr) := do
  let place ← forallTelescope (← inferType e.getAppFn) fun xs _ => xs.findIdxM? fun x => return (← x.fvarId!.getUserName).eraseMacroScopes.getString!.startsWith "motive"
  let x := e.getArg! (place.get! + 1); let t ← whnf (← inferType x); let α := bare (← inferType e)
  let f := Expr.lam `z t (← kabstract e x) .default
  let cases (motive major : Expr) (minor : Expr → MetaM Expr) : MetaM Expr := do
    let head ← mkAppOptM (t.getAppFn.constName! ++ `casesOn) (t.getAppArgs.map some ++ #[some motive, some major])
    let minors ← (← getConstInfoInduct t.getAppFn.constName!).ctors.toArray.mapM fun k => do
      let k := mkAppN (mkConst k t.getAppFn.constLevels!) t.getAppArgs
      forallTelescope (← inferType k) fun xs _ => do mkLambdaFVars xs (← minor (mkAppN k xs))
    return mkAppN head minors
  let full (z : Expr) := cases (.lam `z t α .default) z fun y => withTransparency .all do
    let some u ← delta? (f.beta #[y]) | throwError "cases"
    let some u ← reduceRecMatcher? u.headBeta | throwError "cases{indentExpr u}"
    return u.headBeta.headBeta.headBeta
  let motive ← withLocalDeclD `z t fun z => do mkLambdaFVars #[z] (← mkEq (f.beta #[z]) (← full z))
  let y ← full x
  return (y, ← cases motive x fun y => mkEqRefl (f.beta #[y]))
def tidy (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  let .const n _ := e.getAppFn | return e
  let some p ← getProjectionFnInfo? n | return e
  if p.fromClass || e.getAppNumArgs ≤ p.numParams then return e
  let x := (e.getArg! p.numParams).consumeMData
  if x.isAppOf p.ctorName then return (x.getArg! (p.numParams + p.i)).beta e.getAppArgs[p.numParams + 1:] else return e

partial def unlift (e : Expr) : MetaM Expr := do
  if e.isAppOfArity ``StateT.lift 5 then return .app e.appFn! (← unlift e.appArg!)
  if e.isAppOfArity ``id 2 then return e.appArg!
  unless e.isAppOf `Readable.Gauge.LiftSem.lift || e.isAppOf `Readable.Gauge.ThrowSem.fail do return e
  unlift (← unfoldProjInst? e).get!.headBeta
/-- A function that goes into data becomes a table. -/
def Scope.frozen (c : Scope) (head : Name) (a : Expr) (x : Expr × Expr) : MetaM (Expr × Expr) := do
  let a ← tidy a; let α := bare (← inferType a)
  let kept := match a with | .proj s .. => s == head.getPrefix | _ => a.isApp && a.appFn!.constName?.any (·.getPrefix == head.getPrefix)
  unless (← whnfR α).isForall && !kept && head != ``Arr.mk && (head ∈ [``Array.push, ``pure] || (← getConstInfo head).isCtor) do return x
  let (ms, _, goal) ← forallMetaTelescope (← inferType (mkConst ``Freezes.ok))
  unless ← isDefEq (← inferType ms.back!) (← c.claim a x.1) do return x
  let .some i ← trySynthInstance (← inferType ms[6]!) | return x
  ms[6]!.mvarId!.assign i; ms.back!.mvarId!.assign x.2
  return (← instantiateMVars (goal.getArg! 6), ← instantiateMVars (mkAppN (mkConst ``Freezes.ok) ms))
partial def apart (why : Expr) : MetaM Expr := do
  if why.isAppOfArity ``HAppend.hAppend 6 then return mkApp3 (mkConst ``Apart.append) (why.getArg! 4) (← apart (why.getArg! 4)) why.appArg!
  guard (!why.hasFVar); withAtLeastTransparency .default do guard ((← whnf (← mkDecide (mkApp (mkConst ``Apart) why))).isConstOf ``true)
  mkDecideProof (mkApp (mkConst ``Apart) why)
/-- The gauge skips what the text requires. -/
def other (why : Expr) : MetaM (Option Expr) := observing? do
  let .lit (.strVal s) := why | return mkApp2 (mkConst ``Apart.other) why (← apart why)
  guard (s ∉ tests); mkDecideProof (mkNot (← mkAppM ``Membership.mem #[mkConst ``tests, why]))
/-- The meaning of e, with the proof. -/
partial def Scope.twin (c : Scope) (e₀ : Expr) : MetaM (Expr × Expr) := withIncRecDepth do
  let e ← tidy e₀
  if e != e₀ then return ← c.twin e
  let α := bare (← inferType e); let same ← c.same α
  if α.isConstOf ``Ix || α.isConstOf ``KL.Aff then return (mkConst ``Unit.unit, mkConst ``trivial)
  if e.isAppOfArity ``require 2 then if let some h ← other e.appArg! then
    let h := mkApp5 (mkConst ``den_unasked) c.setting c.ω (e.getArg! 0) e.appArg! h; return ((← inferType h).getArg! 6, h)
  if same && !c.reads e then return (e, ← mkAppOptM ``den_refl #[c.setting, α, none, none, c.ω, e])
  let app (f : Expr) (x : Expr × Expr) (args : Array Expr) : MetaM (Expr × Expr) := Prod.snd <$> args.foldlM (init := (f, x)) fun (f, v, h) a => do
    let (w, g) ← c.twin a
    let .forallE _ t r _ ← whnfR (← inferType f) | throwError "not a function:{indentExpr f}"
    return (mkApp f a, (mkApp v w).headBeta, ← c.by ``den_app #[t, r.instantiate1 a] #[f, v, a, w, h, g])
  let under (n : Name) (t : Expr) (body : Expr) : MetaM (Expr × Expr) := do
    if ← c.same t then withLocalDeclD n t fun x => do
      let b := body.instantiate1 x; let (v, h) ← c.twin b; let g ← mkLambdaFVars #[x] v; let i := (← c.sem t).get!.2
      return (g, ← c.by ``den_lam_same #[← inferType b] #[t, i, ← synthInstance (mkApp3 (mkConst ``Same) c.setting t i),
        .lam n t body .default, g, ← mkLambdaFVars #[x] h])
    else
      let some (β, _) ← c.sem t | throwError "no meaning for the type{indentExpr t}"
      withLocalDeclD `ω (← inferType c.ω) fun ω => do withLocalDeclD `le (← mkAppM ``LE.le #[c.ω, ω]) fun le => do
      withLocalDeclD n t fun x => withLocalDeclD n β fun y => do withLocalDeclD `h (← { c with ω }.claim x y) fun hx => do
        let b := body.instantiate1 x
        let known ← (c.known.filter (b.containsFVar ·.1)).mapM fun (z, v, h) => return (z, v, ← { c with ω }.by ``den_later #[← z.getType] #[c.ω, .fvar z, v, le, h])
        let (v, h) ← { c with ω, known := (x.fvarId!, y, hx) :: known }.twin b; let g ← mkLambdaFVars #[y] v
        return (g, ← c.by ``den_lam #[t, ← inferType b] #[.lam n t body .default, g,
          ← mkLambdaFVars #[ω, le, x, y, hx] h])
  let plainly (t : Expr) : MetaM (Expr × Expr) := do
    unless ← c.same (← inferType t) do throwError "can't make this plain:{indentExpr t}\nin{indentExpr e}"
    let (w, g) ← c.twin t; let motive := Expr.lam `z (← inferType t) (← kabstract e t) .default
    let (v, h) ← c.twin (motive.beta #[w])
    return (v, ← c.by ``den_of_eq #[α] #[e, motive.beta #[w], v, ← mkCongrArg motive (← mkAppM ``den_eq #[g]), h])
  match e with
  | .forallE n t b _ =>
    let a := (← c.atoms e)[0]!
    if a != e then return ← plainly a
    if let .forallE _ (.app (.app _ l) (.bvar 0)) p _ := b then if !l.hasLooseBVars && !p.hasLooseBVar 0 && (← c.deep l) then
      return ← c.twin (mkApp3 (mkConst ``Ball) t l (.lam n t (p.lowerLooseBVars 1 1) .default))
    c.twin (mkApp2 (mkConst ``Every) t (.lam n t b .default))
  | .lam n t b _ => under n (bare t) b
  | .letE n t x b free =>
    if (← c.sem t).isNone || (t.isForall && t.bindingDomain!.isConstOf ``Reduced) || !(← pure free <||> isTypeCorrect (.lam n t b .default)) then return ← c.twin (← Core.betaReduce (b.instantiate1 x))
    let (f@(.lam _ β v _), h) ← under n (bare t) b | unreachable!
    let (w, g) ← c.twin x; return (.letE n β w v true, ← c.by ``den_app #[t, α] #[.lam n t b .default, f, x, w, h, g])
  | .proj s i x => c.twin (← mkProjection x (getStructureFields (← getEnv) s)[i]!)
  | _ =>
  let args := e.getAppArgs
  match e.getAppFn with
  | .fvar x => match c.known.lookup x with
    | some f => app (.fvar x) f args
    | none => if args.isEmpty then throwError "no meaning for {e}" else app (.fvar x) (← c.twin (.fvar x)) args
  | .const n _ =>
    if let some x ← structureCases? e then return ← c.twin x
    if n.isStr && n.getString!.startsWith "_sparseCasesOn" then
      let (x, h) ← fullCases e; let (v, g) ← c.twin x; return (v, ← c.by ``den_of_eq #[α] #[e, x, v, h, g])
    if (← isMatcher n) || (n.isInternalDetail && !isCasesOnRecursor (← getEnv) n) then
      if let some x ← delta? e then return ← c.twin (← Core.betaReduce x)
    for r in (denRules.getState (← getEnv)).getD n #[] do
      let rule ← mkConstWithFreshMVarLevels r
      let (ms, kinds, goal) ← withReducible (forallMetaTelescope (← inferType rule))
      let left := goal.getArg! 5; let k := left.getAppNumArgs
      if k > args.size || (goal.getArg! 1).isConstOf ``ExE && α.isConstOf ``Ex then continue
      let saved ← saveState
      unless (← isDefEq (goal.getArg! 0) c.setting) && (← isDefEq (goal.getArg! 4) c.ω) &&
        (← withReducibleAndInstances (isDefEq left (mkAppN e.getAppFn args[:k]))) && !c.reads (← instantiateMVars (goal.getArg! 6)) do saved.restore; continue
      for _ in [0:2] do for m in ms, kind in kinds do if kind.isInstImplicit && !(← m.mvarId!.isAssigned) then
        if let .some i ← trySynthInstance (← inferType m) then m.mvarId!.assign i
      for m in ms, kind in kinds do
        let t ← instantiateMVars (← inferType m)
        if kind.isInstImplicit then
          unless ← m.mvarId!.isAssigned do
            if let .some i ← trySynthInstance t then m.mvarId!.assign i
            else throwError "rule {r} lacks an instance of{indentExpr t}\nfor{indentExpr e}"
        else if t.isAppOfArity ``Sem.den 7 then
          let (v, h) ← c.frozen n (t.getArg! 5) (← c.twin (t.getArg! 5))
          unless ← isDefEq (t.getArg! 6) v do throwError "rule {r} doesn't take{indentExpr v}"
          m.mvarId!.assign h
      return ← app (mkAppN e.getAppFn args[:k]) (← unlift (← instantiateMVars (goal.getArg! 6)), ← instantiateMVars (mkAppN rule ms)) args[k:]
    if let some t := (← args.flatMapM fun a => do if (← c.deep a) then pure #[] else c.atoms a).find? (!·.isAppOf ``Leaf.id) then
      return ← plainly t
    let branch (x : Expr) (fields : ℕ) : MetaM (Expr × Expr) := do forallBoundedTelescope (← inferType x) fields fun xs _ => do
      let (v, h) ← c.twin (x.beta xs); return (← mkLambdaFVars xs v, ← mkLambdaFVars xs h)
    if e.isAppOfArity ``dite 5 then
      let (v, h) ← branch args[3]! 1; let (w, g) ← branch args[4]! 1
      return (← mkAppOptM ``dite #[(← c.sem α).get!.1, args[1]!, args[2]!, v, w], ← c.by ``den_dite #[α] (args[1:] ++ #[v, w, h, g]))
    if isCasesOnRecursor (← getEnv) n then
      let i ← getConstInfoInduct n.getPrefix; let x := args[i.numParams + 1]!; let t ← inferType x
      if i.numIndices = 0 && args.size = i.numParams + 2 + i.numCtors && (← c.same t) then
        let minors := args[i.numParams + 2:].toArray
        let twins ← (minors.zip i.ctors.toArray).mapM fun (m, k) => do branch m (← getConstInfoCtor k).numFields
        let cases (u : Level) (motive z : Expr) (ms : Array Expr) :=
          mkAppN (mkConst n (u :: e.getAppFn.constLevels!.tail)) (args[:i.numParams] ++ #[motive, z] ++ ms)
        let value := (cases 1 (.lam `z t (← c.sem α).get!.1 .default) · (twins.map (·.1)))
        let motive ← withLocalDeclD `z t fun z => do mkLambdaFVars #[z] (← c.claim (cases 1 args[i.numParams]! z minors) (value z))
        return (value x, cases 0 motive x (twins.map (·.2)))
    if let .forallE x t _ _ ← whnfR α then return ← c.twin (.lam x t (.app e (.bvar 0)) .default)
    if [``modify, ``modifyThe, ``modifyGetThe, ``getThe, ``getModify, ``liftM, ``flip].contains n then return ← c.twin (← delta? e).get!
    if let some x ← withReducibleAndInstances (unfoldDefinition? e) then unless x.getAppFn.isProj do return ← c.twin x
    if let some x ← unfoldProjInst? e then return ← c.twin x
    throwError "no rule for {n} in{indentExpr e}"
  | f => app f (← c.twin f) args

def shared (env : Environment) : Expr → ℕ
  | .lam _ t b .instImplicit => if env.contains (here t.getAppFn.constName ++ `V) then 0 else shared env b + 1 | _ => 0
def withScope {α} (k : Scope → MetaM α) : MetaM α := withLocalDecl `setting .instImplicit (mkConst ``Setting) fun setting =>
  withLocalDecl `ω .implicit (mkApp (mkConst ``World) setting) fun ω => k { setting, ω }
/-- twinG f defines f.V and proves f.den. Leading instances and types are shared. -/
elab "twinG " fs:ident+ : command => liftTermElabM do for f in fs do withRef f <| withLogging do
  let n ← realizeGlobalConstNoOverloadWithInfo f; let info ← getConstInfoDefn n
  let env ← getEnv
  withScope fun c => lambdaBoundedTelescope (bare info.value) (shared env info.value) fun xs body => do
    let (v, h) ← c.twin body; let ys := #[c.setting] ++ xs
    let some (β, _) ← c.sem (← inferType body) | unreachable!
    let value ← instantiateMVars (← mkLambdaFVars ys v)
    addAndCompile (.defnDecl (mkDefinitionValEx (here n ++ `V) [] (← mkForallFVars ys β) value (.regular (getMaxHeight (← getEnv) value + 1)) .safe [here n ++ `V]))
    let claim ← c.claim (mkAppN (mkConst n) xs) (mkAppN (mkConst (here n ++ `V)) ys)
    addDecl (.thmDecl ⟨⟨here n ++ `den, [], ← instantiateMVars (← mkForallFVars (ys.push c.ω) claim)⟩, ← instantiateMVars (← mkLambdaFVars (ys.push c.ω) h), [here n ++ `den]⟩)
    denRules.add (n, here n ++ `den)
/-- Closes a goal den ω e v with the rules and the hypotheses on variables at ω. -/
elab "twinG" : tactic => Tactic.withMainContext do
  let goal ← instantiateMVars (← Tactic.getMainTarget); let ω := goal.getArg! 4
  let known ← (← getLCtx).foldlM (init := []) fun l d => do
    let t ← instantiateMVars d.type
    return if t.isAppOfArity ``Sem.den 7 && t.getArg! 4 == ω && (t.getArg! 5).isFVar then ((t.getArg! 5).fvarId!, t.getArg! 6, d.toExpr) :: l else l
  let (v, h) ← Scope.twin ⟨goal.getArg! 0, ω, known⟩ (goal.getArg! 5)
  unless ← isDefEq (goal.getArg! 6) v do throwError "the twinG is{indentExpr v}"
  Tactic.closeMainGoal `twinG h (checkUnassigned := false)
elab "unfold_defaultG" : tactic => do
  Tactic.closeMainGoal `twinG (← whnfD (← mkAppOptM ``default #[← Tactic.getMainTarget, none]))
/-- twin_structureG S defines S.V with the fields' meanings, and the rules for constructor and fields. -/
elab "twin_structureG " fs:ident+ : command => do for f in fs do
  let n ← liftCoreM (realizeGlobalConstNoOverload f); let fields := getStructureFields (← getEnv) n
  let types ← liftTermElabM <| withScope fun c => withLocalDeclD `x (mkConst n) fun x => fields.mapM fun a => do
    let t := (← inferType (← mkProjection x a)).cleanupAnnotations
    let some (β, _) ← c.sem t | throwError "no meaning for the type{indentExpr t}"
    return toString (← withOptions (fun o => (o.setBool `pp.fullNames true).set `format.width 10000) (ppExpr β))
  let run (s : String) := do match Parser.runParserCategory (← getEnv) `command s with | .ok x => elabCommand x | .error e => throwError "{e}\n{s}"
  let all (g : ℕ → Name → String) (sep : String) := sep.intercalate (fields.toList.mapIdx g)
  let part (i : ℕ) := "h" ++ String.join (List.replicate i ".2") ++ ".1"
  run s!"structure _root_.{here n}.V where{String.join ((fields.zip types).toList.map fun (a, t) => s!" ({a} : {t})")}"
  run s!"instance _root_.{here n}.sem [Setting] : Sem _root_.{n} {here n}.V := ⟨fun ω a b => {all (fun _ a => s!"den ω a.{a} b.{a}") " ∧ "} ∧ True, fun le h => ⟨{all (fun i _ => s!"Sem.mono le {part i}") ", "}, trivial⟩⟩"
  run s!"@[denG] theorem _root_.{here n}.mk.den [Setting] \{ω} \{{all (fun i _ => s!"a{i} b{i}") " "}} : {all (fun i _ => s!"den ω (_root_.{n}.mk {all (fun i _ => s!"a{i}") " "}).{i + 1} b{i}") " → "} → den ω (_root_.{n}.mk {all (fun i _ => s!"a{i}") " "}) ({here n}.V.mk {all (fun i _ => s!"b{i}") " "}) := fun {all (fun i _ => s!"h{i}") " "} => ⟨{all (fun i _ => s!"h{i}") ", "}, trivial⟩"
  if (← liftTermElabM do synthInstance? (← mkAppM ``Inhabited #[mkConst n])).isSome then
    run s!"def _root_.{here n}.blank : _root_.{n} := by unfold_defaultG"
    run s!"twinG {here n}.blank"
    run s!"instance _root_.{here n}.V.inhabited [Setting] : Inhabited {here n}.V := ⟨{here n}.blank.V⟩"
    run s!"instance _root_.{here n}.defaults [Setting] : Defaults _root_.{n} := ⟨fun _ => {here n}.blank.den⟩"
  for (a, i) in fields.zipIdx do
    run s!"@[denG] theorem _root_.{here n}.{a}.den [Setting] \{ω} \{a : _root_.{n}} \{b : {here n}.V} (h : den ω a b) : den ω a.{a} b.{a} := {part i}"
/-- twin_pageG M does so for all types and definitions of the module M that need a twinG and have none. It warns of failures. -/
elab "twin_pageG " m:ident : command => do
  let env ← getEnv
  let some i := env.getModuleIdx? m.getId | throwError "no such module"
  let named ← env.header.moduleData[i.toNat]!.constNames.filterMapM fun n => return (← findDeclarationRanges? n).map (n, ·.range.pos.line)
  for (n, _) in named.qsort (·.2 < ·.2) do
    let x := mkIdent (`_root_ ++ n); let old := (← get).messages
    try match ← getConstInfo n with
      | .inductInfo t =>
        if t.type != .sort 1 || isClass env n || (← liftTermElabM (withScope (·.sem (mkConst n)))).isSome then continue
        let plain ← liftTermElabM <| withScope fun c => t.ctors.allM fun k => do
          forallTelescope (← getConstInfo k).type fun xs _ => xs.allM fun y => do c.same (← inferType y)
        elabCommand (← if plain then `(instance $(mkIdent (`_root_ ++ here n ++ `plain)):ident : Plain $x := {}) else `(twin_structureG $x))
      | .defnInfo d =>
        if n.isInternalDetail || n.components.any (·.toString.startsWith "inst") || env.isProjectionFn n || isAuxRecursor env n || isNoConfusion env n || (← liftCoreM (isInstance n)) ||
          (denRules.getState (← getEnv)).contains n || d.type.getForallBody.isSort || (isStructure env n.getPrefix.getPrefix && (env.isProjectionFn n.getPrefix || n.getPrefix.getString! == "mk")) ||
          [`ctorIdx, `toCtorIdx, `ctorElim].contains n.componentsRev.head! || (← liftTermElabM <| withScope fun c =>
            forallBoundedTelescope d.type (shared env d.value) fun _ t => return (← c.sem t).isNone || (← c.same t)) then continue
        elabCommand (← `(command| twinG $x))
      | _ => pure ()
    catch e => logError e.toMessageData
    if (← get).messages.hasErrors then
      let new := (← get).messages.toList.drop old.toList.length
      modify ({ · with messages := old }); logWarning m!"no twinG of {n}: {new.head!.data}"
/-- As twinG, for f of instances, one argument and then a type α. In f.V its meaning takes the place of α. -/
elab "twin_overG " f:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo f; let info ← getConstInfoDefn n; let k := shared (← getEnv) info.value
  withScope fun c => lambdaBoundedTelescope (bare info.value) (k + 2) fun all body => do
  let x := all[k]!; let α := all[k + 1]!; let xs := #[c.setting] ++ all[:k]
  withLocalDecl `β .implicit (mkSort 1) fun β => withLocalDecl `sem .instImplicit (mkApp3 (mkConst ``Sem) c.setting α β) fun i => do
  let same ← c.same (← inferType x)
  withLocalDeclD `y (← c.sem (← inferType x)).get!.1 fun y => do withLocalDeclD `h (← c.claim x y) fun h => do
    let y := if same then x else y
    let (v, p) ← (if same then c else { c with known := [(x.fvarId!, y, h)] }).twin body; let ys := xs ++ #[y, β]
    let some (t, _) ← c.sem (← inferType body) | unreachable!
    let value ← instantiateMVars (← mkLambdaFVars ys v)
    addAndCompile (.defnDecl (mkDefinitionValEx (here n ++ `V) [] (← mkForallFVars ys t) value (.regular (getMaxHeight (← getEnv) value + 1)) .safe [here n ++ `V]))
    let zs := xs ++ #[α, β, i, c.ω, x] ++ if same then #[] else #[y, h]
    let claim ← c.claim (mkAppN (mkConst n) all) (mkAppN (mkConst (here n ++ `V)) ys)
    addDecl (.thmDecl ⟨⟨here n ++ `den, [], ← instantiateMVars (← mkForallFVars zs claim)⟩, ← instantiateMVars (← mkLambdaFVars zs p), [here n ++ `den]⟩)
    denRules.add (n, here n ++ `den)
end Readable.Gauge
