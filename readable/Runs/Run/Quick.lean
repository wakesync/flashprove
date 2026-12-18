-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.List.Infix
import Mathlib.Data.Rat.Defs
import Consts.Derived
import Mathlib.Tactic.Eval
import Mathlib.Util.TermReduce
/-! Copies of definitions that the kernel evaluates faster, each with a proof that it equals the original. -/
register_option quick.log : String := { defValue := "" }
namespace Quick
open Lean Meta Elab Command
/-- With -Dweak.quick.log=FILE, progress is written there. -/
def note (s : String) : CoreM Unit := do if let some (f : String) := (← getOptions).get? `quick.log then (← IO.FS.Handle.mk f .append).putStrLn s
def builtIn : List Name := [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.gcd, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
  ``Nat.shiftLeft, ``Nat.shiftRight, ``Nat.pow]
def inlined : List Name := [``ite, ``dite, ``cond, ``and, ``or, ``not, ``Decidable.decide, ``id, ``Function.comp, ``liftM, ``getThe, ``modifyGetThe, ``modifyThe, ``modify,
  ``bne, ``EStateM.pure, ``EStateM.get, ``EStateM.modifyGet, ``inferInstance, `Readable.Kernel.attempt, ``Id.run]
/-- A record update reads the old record once. -/
def update? (e : Expr) : MetaM (Option Expr) := do
  let .const c ls := e.getAppFn | return none
  let some (.ctorInfo k) := (← getEnv).find? c | return none
  if (← getConstInfoInduct k.induct).isRec then return none
  let args := e.getAppArgs
  unless args.size = k.numParams + k.numFields do return none
  let some (.proj _ _ s) := args.find? (fun | .proj T _ _ => T == k.induct | _ => false) | return none
  if args.countP (fun | .proj _ _ x => x == s | _ => false) < 3 then return none
  let type ← inferType e; let ps := args.extract 0 k.numParams
  unless ← isDefEq type (← inferType s) do return none
  forallTelescope (← instantiateForall (k.instantiateTypeLevelParams ls) ps) fun xs _ => do
    let body := e.replace fun | .proj T i x => if T == k.induct ∧ x == s then xs[i]? else none | _ => none
    let r := mkAppN (mkConst (mkCasesOnName k.induct) ((← getLevel type) :: ls)) (ps ++ #[.lam `x type type .default, s, ← mkLambdaFVars xs body])
    return if ← isTypeCorrect r then some r else none
/-- Steps that keep the term by definition. -/
def opened (e : Expr) : MetaM Expr := Meta.transform e (skipConstInApp := true)
  (pre := fun e => do if (← isProof e) || (← inferType e).isConstOf `NNRat then return .done e else return .continue)
  (post := fun e => do
    if e.isHeadBetaTarget then return .visit e.headBeta
    if let .proj _ i x := e then
      if let some y ← projectCore? x i then return .visit y
    let .const c ls := e.getAppFn | return .done e
    let env ← getEnv
    if c == ``OfNat.ofNat ∧ e.getAppNumArgs = 3 ∧ (e.getArg! 0).isConstOf ``Nat ∧ (e.getArg! 1).isRawNatLit then return .done (e.getArg! 1)
    if let some p := env.getProjectionFnInfo? c then
      if e.getAppNumArgs ≤ p.numParams ∨ c == ``HPow.hPow then return .done e
      let x := e.getArg! p.numParams; let rest := e.getAppArgs.extract (p.numParams + 1)
      let x ← if p.fromClass then withTransparency .instances (whnf x) else pure x
      if let some y ← projectCore? x p.i then return .visit (y.beta rest)
      return .done (mkAppN (.proj p.ctorName.getPrefix p.i (e.getArg! p.numParams)) rest)
    let plainCases := isCasesOnRecursor env c || isBRecOnRecursor env c || isBRecOnRecursor env c.getPrefix || c matches .str _ "_f"
    if inlined.contains c || isMatcherCore env c || plainCases || isSparseCasesOn env c then
      let v ← instantiateValueLevelParams (← getConstInfo c) ls
      if v.getNumHeadLambdas ≤ e.getAppNumArgs ∨ c matches .str _ "_f" then return .visit (v.beta e.getAppArgs)
    if let some (.recInfo r) := env.find? c then
      if let some m := e.getAppArgs[r.getMajorIdx]? then
        if m.getAppFn.constName?.any (env.find? · matches some (.ctorInfo _)) then if let some y ← reduceRecMatcher? e then return .visit y
    if let some r ← update? e then return .done (← unfoldDefinition r).headBeta
    return .done e)
section
variable {α : Type _} {p : Prop} [Decidable p] (m n : ℕ)
theorem ite_test (a b : α) : ite p a b = cond (decide p) a b := by simp
theorem imp_test {q : Prop} [Decidable q] [Decidable (p → q)] : decide (p → q) = (!decide p || decide q) := by simp
theorem eq_test [Decidable (m = n)] : decide (m = n) = m.beq n := by rw [Bool.eq_iff_iff]; simp
theorem beq_test : (m == n) = m.beq n := eq_test m n
theorem le_test [Decidable (m ≤ n)] : decide (m ≤ n) = m.ble n := by rw [Bool.eq_iff_iff]; simp
theorem lt_test [Decidable (m < n)] : decide (m < n) = (m + 1).ble n := by rw [Bool.eq_iff_iff]; simp; omega
theorem max_test : max m n = m + (n - m) := by omega
theorem min_test : min m n = m - (m - n) := by omega
theorem mem_test [DecidableEq α] (a : α) (l : List α) [Decidable (a ∈ l)] : decide (a ∈ l) = l.any (decide <| a = ·) := by rw [Bool.eq_iff_iff]; simp
theorem nil_test (l : List α) [Decidable (l = [])] : decide (l = []) = l.isEmpty := by rw [Bool.eq_iff_iff]; simp
theorem all_test (l : List α) (q : α → Prop) [DecidablePred q] [Decidable (∀ a ∈ l, q a)] : decide (∀ a ∈ l, q a) = l.all (decide <| q ·) := by rw [Bool.eq_iff_iff]; simp
theorem any_test (l : List α) (q : α → Prop) [DecidablePred q] [Decidable (∃ a ∈ l, q a)] : decide (∃ a ∈ l, q a) = l.any (decide <| q ·) := by rw [Bool.eq_iff_iff]; simp
theorem starts_test (s p : String) : s.startsWith p = p.toList.isPrefixOf s.toList := by rw [Bool.eq_iff_iff]; simp
theorem ends_test (s p : String) : s.endsWith p = p.toList.isSuffixOf s.toList := by rw [Bool.eq_iff_iff, String.endsWith, String.Slice.endsWith_string_iff]; simp
theorem inside_test (s p : String) : s.contains p = s.toList.tails.any p.toList.isPrefixOf := by rw [Bool.eq_iff_iff]; simp [List.infix_iff_prefix_suffix, and_comm]
theorem drop_test (s : String) (n) : (s.drop n).toString = .ofList (s.toList.drop n) := by rw [← String.toList_copy_drop, String.ofList_toList]; rfl
theorem full_test (c : α → Prop) [DecidablePred c] (l : List α) : (l.map fun t => if c t then (2 : ℤ) ^ n else 1).countP (· ≠ 0) = l.length := by
  rw [List.countP_map, List.countP_eq_length]; intro t _; by_cases c t <;> simp [*, Int.pow_ne_zero]
/-- The list without the places that are bits of the number. -/
def without : List α → ℕ → List α
  | [], _ => []
  | a :: l, m => if m = 0 then a :: l else if m % 2 = 1 then without l (m / 2) else a :: without l (m / 2)
theorem without_eq (l : List α) : without l (m >>> n) = ((l.zipIdx n).filter (!m.testBit ·.2)).map (·.1) := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    have := ih (n + 1); rw [Nat.shiftRight_succ] at this
    rw [without, List.zipIdx_cons, List.filter_cons, apply_ite (List.map _), List.map_cons, ← this, show m.testBit n = decide (m >>> n % 2 = 1) by rw [← Nat.testBit_zero, Nat.testBit_shiftRight]; rfl]
    split; · rename_i h; rw [h]; cases l <;> rfl
    split <;> simp [*]
theorem without_test (l : List α) (places : List ℕ) : (l.zipIdx.filter (·.2 ∉ places)).map (·.1) = without l (places.foldr (1 <<< · ||| ·) 0) := by
  refine .trans ?_ (without_eq _ 0 l).symm; congr 2; funext x; induction places <;> simp_all [Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm]
end
/-- Recursions are opened, and tests become Booleans. -/
def tested (e : Expr) : MetaM Simp.Result := do
  let env ← getEnv
  let e ← Core.betaReduce (← deltaExpand e fun c => isBRecOnRecursor env c || isBRecOnRecursor env c.getPrefix || c matches .str _ "_f" || c == `Readable.numbers)
  let rules ← [``ite_test, ``imp_test, ``eq_test, ``beq_test, ``le_test, ``lt_test, ``max_test, ``min_test, ``mem_test, ``nil_test, ``all_test, ``any_test, ``starts_test, ``ends_test, ``inside_test, ``drop_test,
    ``Bool.decide_and, ``Bool.decide_or,
    ``decide_not, ``List.length_map, ``List.length_range, ``Bool.decide_eq_true, ``ne_eq, ``ge_iff_le, ``gt_iff_lt].foldlM (·.addConst ·) ({} : SimpTheorems)
  let rules ← ([``full_test, ``without_test] ++ ([`form_same, `form_add, `form_mul, `form_at, `form_entries, `same_axis, `lookup_axis, `nodup_test, `dups_axis, `place_axis, `form_whole, `most_test].map (`Readable.Kernel ++ ·)).filter env.contains).foldlM (·.addConst · (post := false)) rules
  let context ← Simp.mkContext { Simp.neutralConfig with beta := true, failIfUnchanged := false, maxSteps := 10000000 } #[rules] (← getSimpCongrTheorems)
  pure (← simp e context).1
/-- Large functions and branches get names, so that a call copies only what it runs. -/
def lifted (name : Name) (e : Expr) : MetaM Expr := do
  let count ← IO.mkRef 0
  let lift (e : Expr) : MetaM Expr := do
    if e.sizeWithoutSharing < 100 ∨ !e.hasFVar ∨ (← isProof e) ∨ (← isTypeFormer e) then return e
    mkAuxDefinitionFor (name ++ .mkSimple s!"part{← count.modifyGet fun n => (n, n + 1)}") e (compile := false)
  lambdaTelescope e fun xs body => do
    mkLambdaFVars xs <| ← Meta.transform body (skipConstInApp := true) (pre := fun e => return if (← isProof e) || (← isTypeFormer e) then .done e else .continue) (post := fun e => do
      if e.isLambda then return .done (← lift e)
      if e.isAppOf ``Bool.rec ∧ e.getAppNumArgs ≥ 4 then return .done (mkAppN e.getAppFn (← e.getAppArgs.mapIdxM fun i a => if i = 1 ∨ i = 2 then lift a else pure a))
      return .done e)
/-- The copy of c is c.quick, and c.quick_eq says that they are equal. New names begin with pre. -/
partial def copy (skip : Expr → Bool) (pre c : Name) : StateRefT NameSet MetaM Bool := do
  let has (s : Name) : MetaM Bool := return [c ++ s, pre.getPrefix ++ c ++ s, pre ++ c ++ s].any (← getEnv).contains
  if ← has `quick_eq then return true
  if ← has `opened then return false
  if (← get).contains c then return false
  modify (·.insert c)
  let .defnInfo d ← getConstInfo c | return false
  let value := d.value.replace fun e => if e.isConstOf ``Nat.instLawfulBEq then mkApp2 (mkConst ``instLawfulBEq [0]) (mkConst ``Nat) (mkConst ``instDecidableEqNat) else
    if let .lit (.strVal s) := e then (if s.length > 40 then mkApp (mkConst ``String.ofList) (toExpr s.toList) else none) else none
  let d := { d with value }
  let env ← getEnv
  if (d.value.find? fun e => e.isLambda || e.isProj || e.constName?.any fun n => !(env.find? n matches some (.ctorInfo _) | some (.inductInfo _))).isNone then return false
  if builtIn.contains c || c.getRoot ∈ [`ByteArray, `BitVec, `USize, `UInt8, `UInt32, `UInt64, `Std, `WellFounded] || c == `Readable.inUnits || c == ``later || isAuxRecursor env c || isNoConfusion env c || env.isProjectionFn c || d.safety != .safe || c.components.contains `quick || c.components.contains `brecOn then return false
  if ← forallTelescopeReducing d.type fun _ r => return r.isSort then return false
  if ← forallTelescope d.type fun _ r => return skip r || r.isAppOf ``Inhabited then return false
  Quick.note s!"copy {c} {← IO.monoMsNow}"
  let original := d.value; let simpler ← tested original; let d := { d with value := simpler.expr }
  -- Tests on numbers are letters here, so that the kernel doesn't try them.
  let tests := #[``Nat.decLe, ``Nat.decLt, ``Nat.decEq, ``instDecidableEqNat, ``Int.decLe, ``Int.decLt, ``Int.instDecidableEq, ``instDecidableEqRat, ``Nat.decidable_dvd].map mkConst
  let all ← IO.mkRef (#[] : Array Expr)
  d.value.forEach fun e => do if e.isConst ∧ !tests.contains e ∧ !(← all.get).contains e then all.modify (·.push e)
  let shut ← (← all.get).filterM fun e => do
    let n := e.constName!
    let .defnInfo i ← getConstInfo n | return false
    return (i.hints matches .regular _) ∧ !inlined.contains n ∧ !(← isInstance n) ∧ !i.type.getForallBody.isSort ∧ !(← isReducible n) ∧ !env.isProjectionFn n
  let typed (cs : Array Expr) : MetaM Bool := do
    withLocalDeclsDND (← cs.mapM fun e => return (`x, ← inferType e)) fun xs =>
      tryCatchRuntimeEx (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 2000000 }) <|
        isTypeCorrect (.letE `y d.type (d.value.replace fun e => (cs.idxOf? e).map (xs[·]!)) (.bvar 0) true)) fun _ => pure false
  let attempt (tests : Array Expr) : MetaM (Option (Expr × Expr)) := do
    withLocalDeclsDND (← tests.mapM fun e => return (`x, ← inferType e)) fun xs => do
      let a := d.value.replace fun e => (tests.idxOf? e).map (xs[·]!); let b ← opened a
      let b ← if c ∉ [``List.partition.loop, ``List.reverseAux, ``List.foldl, ``List.all] then pure b else
        Meta.transform b (post := fun e => return .done (← if e matches .proj ``PProd 0 (.fvar _) then mkAppM ``later #[e] else pure e))
      let type ← mkForallFVars xs (← mkEq a b); let value ← mkLambdaFVars xs (← mkEqRefl a)
      let r := (← getEnv).addDeclCore ((← IO.getNumHeartbeats) + 3000000).toUSize 0 (.thmDecl { d with name := pre ++ c ++ `opened, type, value, all := [pre ++ c ++ `opened] }) none
      let .ok env := r | return none
      setEnv env; return (b.replaceFVars xs tests, mkAppN (mkConst (pre ++ c ++ `opened) (d.levelParams.map .param)) tests)
  let (v, first) ← (← attempt (tests ++ shut)).getDM do (← attempt (← (tests ++ shut).foldlM (fun ok e => return if ← typed (ok.push e) then ok.push e else ok) #[])).getDM do (← attempt #[]).getDM do Quick.note s!"{c} stays shut"; pure (d.value, ← mkEqRefl d.value)
  let seen ← IO.mkRef (#[] : Array Expr)
  Meta.forEachExpr' v fun e => do
    if (← isProof e) || (← isTypeFormer e) || (← inferType e).isConstOf `NNRat then return false
    if e.isConst ∧ !(← seen.get).contains e then seen.modify (·.push e)
    return true
  let used ← seen.get
  let all ← used.filterM fun e => copy skip pre e.constName!
  let build (cs : Array Expr) : MetaM Expr := do
    withLocalDeclsDND (← cs.mapM fun e => return (`x, ← inferType e)) fun xs => do
      mkLambdaFVars xs (.letE `y d.type (v.replace fun e => (cs.idxOf? e).map (xs[·]!)) (.bvar 0) true)
  let fits (cs : Array Expr) : MetaM Bool := do
    let g ← build cs
    match (← getEnv).addDeclCore ((← IO.getNumHeartbeats) + 300000).toUSize 0 (.defnDecl { d with name := `_try, type := ← inferType g, value := g, all := [`_try] }) none with | .ok _ => pure true | .error _ => pure false
  let cs ← if ← fits all then pure all else all.foldlM (fun ok e => return if ← fits (ok.push e) then ok.push e else ok) #[]
  if cs.size < all.size then Quick.note s!"{c} keeps {(all.filter (!cs.contains ·)).map (·.constName!)}"
  let named (s : Name) (e : Expr) := let n := e.constName! ++ s; mkConst (([n, pre.getPrefix ++ n].find? env.contains).getD (pre ++ n)) e.constLevels!
  let value := v.replace fun e => if cs.contains e then named `quick e else none
  let first := mkApp6 (mkConst ``Eq.trans [← getLevel d.type]) d.type original d.value v (← simpler.getProof) first
  if value == original then return false
  let proof ← cs.foldlM (fun p e => mkAppM ``congr #[p, named `quick_eq e]) (← mkEqRefl (← build cs))
  let me := mkConst c (d.levelParams.map .param); let before ← getEnv
  let add (value : Expr) (beats depth : Nat) : MetaM Unit := do
    addDecl (.defnDecl { d with name := pre ++ c ++ `quick, value, hints := .regular (getMaxHeight (← getEnv) value + 1), all := [pre ++ c ++ `quick] })
    let value := mkApp6 (mkConst ``Eq.trans [← getLevel d.type]) d.type me v (named `quick me) first proof
    setEnv (← ofExceptKernelException ((← getEnv).addDeclCore beats.toUSize depth.toUSize
      (.thmDecl { name := pre ++ c ++ `quick_eq, levelParams := d.levelParams, type := ← mkEq me (named `quick me), value }) none))
  if c == `Readable.LateSum.room ∨ c matches .str _ "at" then add value 0 0; return true
  tryCatchRuntimeEx (do add (← lifted (pre ++ c ++ `quick) value) ((← IO.getNumHeartbeats) + 3000000) 4000) fun _ => do setEnv before; Quick.note s!"{c} keeps its parts"; add value 0 0
  return true
end Quick
