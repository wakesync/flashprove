-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- At all settings, bf16's rules read no long tensor, and its exact rules no stored one. -/
import Floats.DoorInside
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Bf16 Lean Meta Elab Tactic
variable {p : Kind → String → Bool} {α : Type}
structure Let (p : Kind → String → Bool) (n : Nm) : Prop where ok : p n.kind n.key
structure Lets (p) (x : Spec.Ex) : Prop where all : All (Let p) x.names
structure Plainly (p) (R : Rules) : Prop where
  (zero : All (Lets p) R.zero) (bits : All (Let p ·.1.table) R.bits) (within : All (fun _ => False) R.within)
structure Long (p) (x : Dy) : Prop where ex : Lets p x.ex
structure Longly (p) (R : Both) : Prop where
  (plain : Plainly p R.plain) (zero : All (Long p) R.exact.zero) (sized : All (Long p ·.1) R.exact.sized)
  (long : All (fun q => Let p ⟨.long, q.1, q.2.1⟩) R.exact.limbs) (weight : All (fun q => Let p ⟨.weight, q.1,
      q.2.1⟩) R.exact.limbs)
theorem All.flatOf {β} {P : β → Prop} {f : α → List β} {l : List α} (h : ∀ a ∈ l, All P (f a)) : All P (l.flatMap f) :=
  ⟨List.forall_mem_flatMap.2 fun a m => (h a m).1⟩
theorem All.sifted {P q} {l : List α} (h : All P l) : All P (l.filter q) := ⟨fun a m => h.1 a (List.mem_of_mem_filter m)⟩
namespace Lets
variable {a b : Spec.Ex}
theorem num {c} : Lets p (.num c) := ⟨.nil⟩
theorem tie {x y} : Lets p (.tie x y) := ⟨.nil⟩
theorem leaf {n ixs} (h : Let p n) : Lets p (.leaf n ixs) := ⟨.cons h .nil⟩
theorem add (h : Lets p a) (g : Lets p b) : Lets p (a + b) := ⟨h.1.append g.1⟩
theorem mul (h : Lets p a) (g : Lets p b) : Lets p (a * b) := ⟨h.1.append g.1⟩
theorem sub (h : Lets p a) (g : Lets p b) : Lets p (a - b) := h.add (num.mul g)
theorem summed {v} (h : Lets p a) : Lets p (.sum v a) := ⟨h.1⟩
theorem sums {vs} (h : Lets p a) : Lets p (a.sums vs) := by induction vs; exacts [h, summed ‹_›]
theorem total : ∀ {l}, All (Lets p) l → Lets p (.total l)
  | [], _ => num
  | _ :: _, h => add (h.1 _ (.head _)) (total ⟨fun z m => h.1 z (.tail _ m)⟩)
theorem form {t : Spec.Cell} (h : Let p t.table) {cs first} : Lets p (t.form first cs) := by
  induction cs generalizing first; exacts [num, (num.mul (leaf h)).add (by apply_assumption)]
end Lets
theorem Plainly.mk' {z b} (x : All (Lets p) z) (y : All (Let p ·.1.table) b) : Plainly p ⟨z, b, []⟩ := ⟨x, y, .nil⟩
theorem Plainly.all {l} (h : All (Plainly p) l) : Plainly p (.all l) :=
  ⟨.flatOf (h.1 · · |>.1), .flatOf (h.1 · · |>.2), .flatOf (h.1 · · |>.3)⟩
theorem Plainly.append {a b} (h : Plainly p a) (g : Plainly p b) : Plainly p (a ++ b) :=
  ⟨h.1.append g.1, h.2.append g.2, h.3.append g.3⟩
namespace Long
variable {a b : Dy}
theorem mk' {x k} (h : Lets p x) : Long p ⟨x, k⟩ := ⟨h⟩
theorem doubled (h : Long p a) {k} : Lets p (a.ex.doubled k) := by unfold Ex.doubled; split; exacts [h.1, Lets.num.mul h.1]
theorem add (h : Long p a) (g : Long p b) : Long p (a + b) := ⟨h.doubled.add g.doubled⟩
theorem mul (h : Long p a) (g : Long p b) : Long p (a * b) := ⟨h.1.mul g.1⟩
theorem sub (h : Long p a) (g : Long p b) : Long p (a - b) := h.add ⟨Lets.num.mul g.1⟩
theorem num {n} : Long p (OfNat.ofNat n) := ⟨.num⟩
theorem sums {vs} (h : Long p a) : Long p (a.sums vs) := by induction vs; exacts [h, ⟨Lets.summed ‹Long ..›.1⟩]
end Long
theorem Longly.mk' {r z s l} (x : Plainly p r) (y : All (Long p) z) (u : All (Long p ·.1) s)
    (v : All (fun q => Let p ⟨.long, q.1, q.2.1⟩) l)
    (w : All (fun q => Let p ⟨.weight, q.1, q.2.1⟩) l) : Longly p ⟨r, z, s, l⟩ := ⟨x, y, u, v, w⟩
theorem Longly.all {l} (h : All (Longly p) l) : Longly p (.all l) :=
  ⟨.all (.each ⟨(h.1 · · |>.1)⟩), .flatOf (List.forall_mem_map.2 (h.1 · · |>.2)),
  .flatOf (List.forall_mem_map.2 (h.1 · · |>.3)), .flatOf (List.forall_mem_map.2 (h.1 · · |>.4)),
      .flatOf (List.forall_mem_map.2 (h.1 · · |>.5))⟩
theorem Plainly.only {R} (h : Plainly p R) : R.only fun n => p n.kind n.key := by
  simp only [Rules.only, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨fun z m n k => ((h.1.1 z m).1.1 n k).1, fun q m => (h.2.1 q m).1⟩, fun q m => (h.3.1 q m).elim⟩
theorem Longly.reads {R} (h : Longly p R) : R.reads fun n => p n.kind n.key := by
  simp only [Both.reads, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨h.1.only, fun z m n k => ((h.2.1 z m).1.1.1 n k).1⟩, fun z m n k => ((h.3.1 z m).1.1.1 n k).1⟩,
      fun q m => ⟨(h.4.1 q m).1, (h.5.1 q m).1⟩⟩
def short (k : Kind) (_ : String) : Bool := k ≠ .long
/-- Neither stored cells nor the words of long requests. -/
def plain : Kind → String → Bool
  | .cell, key => key ∉ ["noise#stored", "safeguard/steps"] | .long, key => key ∉ ["heat", "far", "heard"] | _, _ => true
theorem plain_slash {a b} : plain .long (a ++ "/" ++ b) := decide_eq_true fun m => by
  have : '/' ∈ (a ++ "/" ++ b).toList := by simp
  generalize a ++ "/" ++ b = c at *; revert c; decide
partial def spelt (y : Expr) : MetaM Expr := do
  let some z ← whnfUntil y ``HAppend.hAppend | whnfD y
  return mkApp2 z.appFn!.appFn! (← spelt z.appFn!.appArg!) (← spelt z.appArg!)
/-- One step, by the head of the goal's last argument. -/
elab "letting" more:ident* : tactic => withMainContext do
  let g ← getMainGoal; let goal := (← instantiateMVars (← g.getType)).headBeta
  if goal.isMData then return ← replaceMainGoal [← g.replaceTargetDefEq goal.consumeMData]
  let P := goal.appFn!; let x := goal.appArg!.headBeta; let head := x.getAppFn.constName?.getD .anonymous
  let by' (c : Lean.Name) := do replaceMainGoal (← g.apply (← mkConstWithFreshMVarLevels c))
  if P.isAppOf ``Let then
    let n ← whnfD x; if !n.isAppOf ``Nm.mk then return ← g.assumption
    let u := (← g.apply (← mkConstWithFreshMVarLevels ``Let.mk)).head!
    replaceMainGoal [← u.replaceTargetDefEq (← mkEq (mkApp2 P.appArg! (← whnfD (n.getArg! 0)) (← spelt (n.getArg! 2)))
      (mkConst ``true))]
    return ← evalTactic (← `(tactic| first | (with_reducible exact plain_slash) | (show short _ _ = _; rfl) | assumption |
      decide +kernel +revert))
  if let some c := [(``ite, ``both_cases), (``Option.elim, ``both_options)].lookup head then
    return ← replaceMainGoal (← g.apply (← mkAppOptM c ((if c == ``both_cases then #[] else #[some (x.getArg! 0)]) ++ #[none,
      some P])))
  if let some c := more.find? (head.isStr && ·.getId.getString! == "lets_" ++ head.getString! && !(``Words).isPrefixOf head) then
    return ← by' (← resolveGlobalConstNoOverload c)
  let each := head == ``List.map && ((x.getArg! 0).isForall || (x.getArg! 0).isAppOf ``Prod && (x.getArg! 1).isAppOf ``Prod ||
      [``Plate, ``Site].any (x.getArg! 0).isConstOf)
  let rules := if P.isAppOf ``Long then [(``HAdd.hAdd, ``Long.add), (``HMul.hMul, ``Long.mul), (``HSub.hSub, ``Long.sub),
      (``OfNat.ofNat, ``Long.num), (``Dy.sums, ``Long.sums), (``Dy.mk, ``Long.mk')] else
    [(``Both.all, ``Longly.all), (``Both.mk, ``Longly.mk'), (``Dy.ex, ``Long.ex), (``List.flatMap, ``All.flatMap),
      (``List.mapIdx, ``All.mapIdx),
      (``List.nil, ``All.nil), (``List.cons, ``All.cons), (``List.map, if each then ``All.each else ``All.map), (``HAdd.hAdd,
        ``Lets.add),
      (``HMul.hMul, ``Lets.mul), (``HAppend.hAppend, if P.isAppOf ``All then ``All.append else ``Plainly.append), (``HSub.hSub,
        ``Lets.sub),
      (``Spec.Ex.sum, ``Lets.summed), (``Spec.Ex.num, ``Lets.num), (``OfNat.ofNat, ``Lets.num), (``Spec.Ex.tie, ``Lets.tie),
      (``Spec.Ex.leaf, ``Lets.leaf), (``Spec.Ex.sums, ``Lets.sums), (``Spec.Ex.total, ``Lets.total), (``Spec.Cell.form,
        ``Lets.form),
      (``Rules.all, ``Plainly.all), (``Rules.mk, ``Plainly.mk')]
  if let some c := rules.lookup head then return ← by' c
  let y ← whnfCore x
  let some y ← if y != x then pure (some y) else unfoldDefinition? x | throwError "nothing to unfold"
  replaceMainGoal [← g.replaceTargetDefEq (mkApp P y)]
macro "lets" more:ident* : tactic => `(tactic| repeat' first
  | (intro _; try contradiction) | (with_reducible apply_assumption -exfalso; done) | (show plain _ _ = _; decide) |
      letting $more* | split)
namespace Float
section
variable {s : Site} (h : Let plain s.table.table) {S : Dy}
include h
theorem lets_form {f} : Lets plain (s.form f) := by lets
theorem lets_is {r f} : Long plain (s.is r f) := by lets lets_form
theorem lets_parts : All (Long plain) s.parts.1 ∧ Long plain s.parts.2 := by
  unfold Site.parts; dsimp only; split <;> constructor <;> lets lets_form lets_is
theorem lets_laid : Plainly plain s.laid := by lets
theorem lets_rules (g : Long plain S) : Longly plain (s.rules S) := by
  have ⟨_, _⟩ := lets_parts h; lets lets_form lets_is lets_laid
theorem lets_strict {f w} (g : Let plain (s.second f w).table.table) : Longly plain (s.strict f w) := by lets lets_form lets_rules
theorem lets_hashed (g : Let plain { s.table.table with key := s.table.table.key ++ "/codes" }) : Longly plain s.hashed := by
  lets lets_form lets_laid
end
theorem lets_tights {s : Site} : Longly plain s.tights := by lets
variable {Z : Frame} {B : Spec.Batch} {i : ℕ} {x : Dy} {X : Bf16.Whole}
theorem lets_streamEx : Long plain (streamEx Z B i) := by cases i <;> lets
theorem lets_normRules {a b} (h : Long plain x) (u : plain .cell a) (v : plain .long b) :
    Longly plain (normRules Z B i a b x) := by
  lets
theorem lets_layerRules {r} : Longly plain (@layerRules Z B i r) := by
  lets lets_rules lets_streamEx lets_normRules lets_form
theorem lets_bodyMore {r} : Longly plain (@bodyMore r Z B) := by lets lets_strict lets_streamEx lets_hashed lets_tights
theorem lets_atRow : Long plain (X.atRow i) := by lets lets_streamEx
theorem lets_levels : Long plain (X.levels i) := by cases i <;> lets
theorem lets_exact : Longly plain X.exact := by
  lets lets_rules lets_streamEx lets_normRules lets_layerRules lets_atRow lets_levels
theorem lets_more : Longly plain X.more := by lets lets_strict lets_tights lets_bodyMore
theorem lets_excess {S : Ends.Model} : Lets short (S.excess 100 100 0) := by lets
set_option maxHeartbeats 1600000 in
theorem short_rules : Plainly short X.rules := by
  have verdict : Plainly short X.verdictRules := (by lets lets_excess)
  unfold Bf16.Whole.rules Bf16.Whole.turnRules
  generalize X.ends = S at *; lets
theorem short_behind {n R} (h : Plainly short R) : Plainly short (Behind.rules X.ends (Behind.floats X n) R) := by
  have kept : Plainly short (Behind.kept X.ends R) := ⟨h.1.sifted, h.2.sifted, h.3⟩
  unfold Behind.rules Behind.excess Behind.floats Behind.quiet; simp only [List.map]; generalize X.ends = S at *; lets lets_excess
theorem short_told {S b place} {K : Says.Telling} {names : List String} (k : K.items = names.map .inl)
    (h : Plainly short b.rules) :
    Plainly short (K.on S place b).rules := by
  have parts (n) : Says.partsFrom S place (names.map .inl) n = names.map fun a => ⟨Says.flagAt S (place a), 1, {}, n⟩ := by
    clear k; induction names; exacts [rfl, congrArg (_ :: ·) ‹_›]
  have spelt r : Lets short (Says.spelt (names.map fun a => Says.flagAt S (place a)) r) := by
    clear k parts; induction names; exacts [.num, .add (by lets) (Lets.num.mul ‹_›)]
  simp only [Says.Telling.on, Says.Telling.parts, k, parts, List.map_map, Function.comp_def]
  exact .all (.cons ⟨.cons (by lets) h.1.sifted, h.2, h.3⟩ (.map fun _ => .mk' .nil .nil))
end Float
end Readable.Roll
