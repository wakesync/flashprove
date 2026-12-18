-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachMasks.lean: further masks change nothing where they are all ones or the switch is off. -/
import KL.SpecMask
namespace KL.Spec.Masks
open Finset Function
def also (K : Masks) (q : List (Var × Nm)) : Masks := { K with axes := K.axes ++ q }
/-- Rules under K' say the same as under K. -/
structure Lifts (K' K : Masks) (W : World) : Prop where
  rule : ∀ a e, Ok e → K'.fine a → (K'.rule a).val W e = (K.rule a).val W e
  live : ∀ a e, Ok e → K'.fine a → (K'.live a.free a).val W e = (K.live a.free a).val W e
  zeros : ∀ (t : Tab) e, Ok e → K'.first t.cell.ixs → (∀ a ∈ K.zeros t, prime ∣ a.val W e) → ∀ a ∈ K'.zeros t, prime ∣ a.val W e
variable {K K' : Masks} {q : List (Var × Nm)} {W : World} {e : Env} {v : Var}
theorem Lifts.refl : Lifts K K W := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => id⟩
theorem find_also (k : (K.also q).known v) : (K.also q).find v = K.find v ∨ ∃ x ∈ q, (K.also q).find v = some x ∧ K.find v = none ∧ x.1 = v := by
  have : (K.also q).find v = (K.find v).or (q.find? (·.1.name = v.name)) := List.find?_append
  cases c : K.find v; swap; · exact .inl (by rw [this, c]; rfl)
  cases d : (K.also q).find v; · exact .inl rfl
  rw [c, d, Option.none_or] at this
  exact .inr ⟨_, List.mem_of_find?_eq_some this.symm, rfl, rfl, (found k d).2⟩
section
variable (ones : ∀ x ∈ q, ∀ i ≤ x.1.top, W x.2 [i] = 1)
include ones
theorem masked_also (he : Ok e) (k : (K.also q).known v) {a b : Ex} (h : a.val W e = b.val W e) : ((K.also q).masked v a).val W e = (K.masked v b).val W e := by
  unfold masked; rcases find_also k with c | ⟨x, m, c, d, rfl⟩
  · rw [c]; cases K.find v; exacts [h, congrArg (_ * ·) h]
  · rw [c, d]; simp [ones x m _ (he _), h]
theorem sums_also : ∀ (a : Ex) {e}, (K.also q).fine a → Ok e → ((K.also q).sums a).val W e = (K.sums a).val W e
  | .num _, _, _, _ | .leaf .., _, _, _ | .tie .., _, _, _ => rfl
  | .add a b, _, c, he | .mul a b, _, c, he => by simp only [sums, Ex.val, sums_also a (of_decide_eq_true c).1 he, sums_also b (of_decide_eq_true c).2 he]
  | .sum v a, _, c, he => sum_congr rfl fun _ m => have o := he.update (Nat.le_of_lt_succ (mem_range.1 m)); masked_also ones o (of_decide_eq_true c).1 (sums_also a (of_decide_eq_true c).2 o)
theorem live_also (he : Ok e) {vs : List Var} (k : ∀ v ∈ vs, (K.also q).known v) {a b : Ex} (h : a.val W e = b.val W e) : ((K.also q).live vs a).val W e = (K.live vs b).val W e := by
  refine congrArg (_ * ·) ?_
  replace k v (m : v ∈ vs.dedup) := k v (List.mem_dedup.1 m); generalize vs.dedup = l at k
  induction l with
  | nil => exact h
  | cons v l ih => exact masked_also ones he (k v (.head _)) (ih fun u m => k u (.tail _ m))
end
theorem lifts_also (h : (∀ e, Ok e → K.switch.val W e = 0) ∨ ∀ x ∈ q, ∀ i ≤ x.1.top, W x.2 [i] = 1) : Lifts (K.also q) K W := by
  have l (a : Ex) (e) (he : Ok e) (c : (K.also q).fine a) {vs} (s : vs ⊆ a.free) {x y : Ex} (z : (∀ x ∈ q, ∀ i ≤ x.1.top, W x.2 [i] = 1) → x.val W e = y.val W e) : ((K.also q).live vs x).val W e = (K.live vs y).val W e :=
    h.elim (fun off => by simp [live, also, off e he]) fun ones => live_also ones he (fun v m => free_known a c v (s m)) (z ones)
  refine ⟨fun a e he c => ?_, fun a e he c => l a e he c (.refl _) fun _ => rfl, fun t e he c z => List.forall_mem_cons.2 ⟨z _ (.head _), List.forall_mem_filterMap.2 fun v m a x => ?_⟩⟩
  · unfold rule; split; swap; · exact l a e he c (.refl _) (sums_also · a c he)
    rename_i a b; rw [show (K.also q).head a = K.head a from rfl]; split_ifs with g; swap; · exact l _ e he c (.refl _) (sums_also · _ c he)
    refine congrArg₂ (· + ·) ?_ (l _ e he c (List.subset_append_left ..) (sums_also · b (of_decide_eq_true c).2 he))
    have := g.1; unfold head at this; split at this <;> first | rfl | cases this
  rcases find_also (free_known (t.cell.plane 0) c v m) with y | ⟨u, k, y, -, rfl⟩ <;> rw [y] at x
  · exact z a (.tail _ (List.mem_filterMap.2 ⟨v, m, x⟩))
  obtain rfl := Option.some.inj x
  have := z _ (.head _)
  rcases h with off | ones
  · simp only [Ex.val_sub, Ex.val_mul, off e he, mul_zero, sub_zero] at this ⊢; exact dvd_sub this (this.mul_right _)
  · simp [ones u k _ (he _)]
namespace Lifts
variable (h : Lifts K' K W)
include h
theorem at_iff {R} (c : K'.takes R) (he : Ok e) : (K'.rules R).At W e ↔ (K.rules R).At W e := by
  have c := List.all_eq_true.1 (of_decide_eq_true c).1
  exact ⟨fun k => ⟨List.forall_mem_map.2 fun a m => h.rule a e he (c a m) ▸ k.zero _ (List.mem_map_of_mem m), k.2, k.3⟩, fun k => ⟨List.forall_mem_map.2 fun a m => h.rule a e he (c a m) ▸ k.zero _ (List.mem_map_of_mem m), k.2, k.3⟩⟩
theorem tab_at {t : Tab} (c : K'.takes t.own) (f : K'.first t.cell.ixs) (he : Ok e) (k : (K'.tab t).own.At W e) : (K.tab t).own.At W e :=
  have z := List.forall_mem_append.1 k.zero; have r := (h.at_iff c he).1 ⟨z.1, fun x m => k.bits x (List.mem_append_left _ m), fun x m => k.within x (List.mem_append_left _ m)⟩
  ⟨List.forall_mem_append.2 ⟨r.zero, List.forall_mem_map.2 fun j m => by have := z.2 _ (List.mem_map_of_mem m); rwa [Ex.val_sub, h.live (t.cell.plane j) e he f, ← Ex.val_sub] at this⟩, k.bits, k.within⟩
theorem back {R} {ts : List Tab} (c : K'.takes R) (f : ∀ t ∈ ts, K'.first (Tab.cell t).ixs) (k : (Rules.all [K.rules R, { zero := ts.flatMap K.zeros }]).Hold W) : (Rules.all [K'.rules R, { zero := ts.flatMap K'.zeros }]).Hold W :=
  .all (List.forall_mem_cons.2 ⟨fun e he => (h.at_iff c he).2 (k.of_all (.head _) e he), List.forall_mem_singleton.2 fun e he =>
    ⟨List.forall_mem_flatMap.2 fun t m => h.zeros t e he (f t m) fun a x => (k.of_all (.tail _ (.head _)) e he).zero a (List.mem_flatMap.2 ⟨t, m, x⟩), nofun, nofun⟩⟩)
omit h in
theorem one {t : Tab} {D F} (c : K'.takes t.own) (f : K'.first t.cell.ixs) (cells : ∀ n ∈ t.cell.table :: t.inner, n.kind = .cell) (l : ∀ W : World, F W.weights → Lifts K' K W) (k : (K.tab t).One D F) : (K'.tab t).One D F :=
  fun W W' e he B B' x same r r' => have eq : W'.weights = W.weights := funext₂ fun _ _ => same _ fun m => nomatch cells _ m
    k W W' e he B B' x same ((l W x).tab_at c f he r) ((l W' (eq ▸ x)).tab_at c f he r')
end Lifts
end KL.Spec.Masks
