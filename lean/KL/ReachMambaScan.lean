-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachMambaScan.lean: the marks give the windows, and the scan's sums are the function's. After HybridScan. -/
import KL.ReachMamba
namespace KL.Reach.MambaRules
open Super
open Super.MambaRules hiding Extra weights
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries weights data row_eq earlier In Has
open Nemotron.Axis hiding d group head
open Super.Hybrid (Shape d group head)
open KL.Mamba (truth)
variable [Shape] [Deal] {κ i g γ ρ N : ℕ} {W : World} {e : Env} {r : ℕ → Row} {finer : Bool} {w : Layer}
/-- The key J lies ahead of the edge with the digits x. -/
theorem ahead_of (ok : Deal.ok) (based : Based data W) (he : Ok e) {k J} {x : ℕ → ℕ} (hJ : J < 2 ^ 17) (hx : x 0 < 32 ∧ x 1 < 8 ∧ x 2 < 32 ∧ x 3 < 32)
    (P : ∀ j < 4, ∀ b < 32, markOf W i (Function.update e edge k) j b = if b = x j then 1 else 0) : (ahead i k).val W (look e J) = if J < 8192 * x 0 + 1024 * x 1 + 32 * x 2 + x 3 then 1 else 0 := by
  have o := look_ok ok he hJ; have c := ((counts ok).2 (J / 8192) (by omega)).2.2
  have m' {e'} (o : Ok e') (same : vals e' (tok room heads) = vals e (tok room heads)) (j name vs f) (hj : j < 4) (hm : (⟨.data, 0, name⟩, tops (vs ++ [mark]), f) ∈ small := by in_small) (hv : ∀ v ∈ vs, v.name ≠ 14 := by simp [high]) :
      (marked i k j name vs).val W e' = f (vs.map e' ++ [x j]) := by
    have xj : x j < 32 := by interval_cases j <;> omega
    rw [marked, Ex.val_sum, sum_congr rfl (g := fun y => markOf W i (Function.update e edge k) j y * f (vs.map e' ++ [y])) fun y hy => by
      rw [Ex.val_mul, datum_val based (ok_at o hy) _ _ _ hm, List.map_append, map_off (v := mark) hv]; simp [heads] at same; simp [markOf, marksAt, Cell.bits, heads, same]]
    exact sum_hot xj (P j hj) _
  have m {a b} (ha : a ≤ 7) (hb : b ≤ 31) := @m' _ ((o.update (v := upper) ha).update (v := high) hb) (by simp [heads, high])
  have rx (a b) : let e' := Function.update (Function.update (look e J) upper a) high b; (var (keyspan room)).val e' = J % 8192 / 32 ∧ (radix [upper, high]).val e' = 32 * a + b := by simp [high, mul_comm]
  have ha : J % 8192 / 1024 ≤ 7 := by omega
  have hb : J / 32 % 32 ≤ 31 := by omega
  rw [ahead, Ex.val_add, m' o (by simp [heads]) 0 "scan/less_top" [keyUp, keySlot] _ (by omega), Ex.sums_cons, Ex.val_sum, sum_eq_single_of_mem (J % 8192 / 1024) (mem_range.2 (Nat.lt_succ_of_le (m := upper.top) ha)) (fun a _ n => by
      refine sum_eq_zero fun b hb => ?_
      have : b < 32 := mem_range.1 hb; have := rx a b; rw [List.foldr_nil, Ex.val_mul, Ex.val_tie, if_neg (by omega), zero_mul]), Ex.sums_cons, Ex.val_sum,
    sum_eq_single_of_mem (J / 32 % 32) (mem_range.2 (Nat.lt_succ_of_le (m := high.top) hb)) (fun b hb n => by have : b < 32 := mem_range.1 hb; have := rx (J % 8192 / 1024) b; rw [Ex.sums_nil, Ex.val_mul, Ex.val_tie, if_neg (by omega), zero_mul]),
    Ex.sums_nil, Ex.val_mul, Ex.val_tie, if_pos (by have := rx (J % 8192 / 1024) (J / 32 % 32); omega), one_mul]
  simp only [Ex.val_add, Ex.val_mul, m ha hb 0 "scan/same_top" [keyUp, keySlot] _ (by omega), m ha hb 1 "super/less_upper" [upper] _ (by omega),
    m ha hb 1 "super/same_upper" [upper] _ (by omega), m ha hb 2 "mamba/less" [high] _ (by omega), m ha hb 2 "super/same_high" [high] _ (by omega), m ha hb 3 "mamba/less" [key] _ (by omega)]
  simp [truth, high, c]; split_ifs <;> omega
theorem edges_val (based : Based data W) (he : Ok e) : let x := wordsOf ((own i).bits W e); (edges i).val W e = text e - x.age - if e edge = 1 then x.length else 0 := by
  simp [edges, numbered_val based he, age, length, wordsOf, St.age, St.length, Super.MambaRules.read]
structure Windows (W i g ρ N r w γ finer κ) : Prop extends Steps W i g ρ N r w γ finer κ where
  (weights : ∀ e, Ok e → ∀ x ∈ [weightRule i], prime ∣ x.val W e) (marks : (marksTab i).own.Hold W)
namespace Windows
variable (H : Windows W i g ρ N r w γ finer κ)
include H
theorem ahead_val (he : In g ρ N e) {k J} (hk : k ≤ 1) (hJ : J < 2 ^ 17) : let x := wordsOf (stateOf W i g (e head) (start ρ + tick e))
    (ahead i k).val W (look e J) = if J < start ρ + tick e - x.age - (if k = 1 then x.length else 0) then 1 else 0 := by
  intro x
  have h := he.update (v := edge) hk; have f := (H.walks he.row (he.ok head)).2.1; have := H.has.le; have := he.row
  obtain ⟨y, hy, P, z⟩ := marks_lay H.based h.ok (H.marks _ h.ok)
  rw [edges_val H.based h.ok, H.own_bits h, h.text, tick_update (by simp), update_self, update_other (by simp)] at z
  beta_reduce at f; rw [ahead_of H.has.ok H.based he.ok hJ hy P]
  simp only [x]; have := zero_of_le z (by omega) (by omega); omega
theorem weight_is : ∀ t < N, ∀ h ≤ head.top, ∀ k ≤ 1, let s c := Low.step (Hybrid.Far.Mamba.words w r γ h) c t; W (cell i "mamba/steps/weights") (spot g (start ρ + t) [h, k]) =
    if k = 0 then s 13 else s 21 := H.has.index2 head window fun e he => by
  have l := Low.step_le (w "floor" [γ, e head]) (Hybrid.Far.Mamba.token w r γ (e head)) (tick e)
  have z := H.weight_val he ▸ H.weights e he.ok _ (.head _)
  exact eq_of_small z (H.based.small ..) (by unfold Hybrid.Far.Mamba.words; rw [abs_le]; dsimp only at l ⊢; omega)
theorem pairs_val (he : In g ρ N e) {J} (hJ : J < 2 ^ 17) : let u := Hybrid.Far.Mamba.words w r γ (e head)
    (pairs i).val W (look e J) = if start ρ ≤ J ∧ J ≤ start ρ + tick e then Low.reads u (tick e) (J - start ρ) else 0 := by
  intro u
  obtain ⟨-, w3, w4⟩ := H.walks he.row (he.ok head)
  beta_reduce at w3 w4
  simp only [pairs, Ex.val_mul, Ex.val_add, Ex.val_sub, past_val H.based H.has.ok he.ok hJ, he.text, H.ahead_val he zero_le_one hJ, H.ahead_val he le_rfl hJ, zero_ne_one, if_false, if_true]
  by_cases c : start ρ ≤ J ∧ J ≤ start ρ + tick e; swap
  · rw [if_neg c]; split_ifs <;> first | (exfalso; omega) | simp
  have k := H.weight_is (J - start ρ) (by have := he.row; omega) _ (he.ok head)
  have v (y) : (weight i (earlier [head]) y).val W (look e J) = W (cell i "mamba/steps/weights") (spot g J [e head, y]) := by rw [weight, Ex.val_leaf, vals_append, he.looks]; rfl
  have w5 := w4 (J - start ρ) (by omega)
  rw [Nat.add_sub_cancel' c.1] at k
  rw [if_pos c, v, v, k 0 zero_le_one, k 1 le_rfl, if_pos rfl, if_neg one_ne_zero, Low.reads]
  simp only [u]; clear k v w4
  split_ifs <;> first | (exfalso; omega) | simp
theorem scan_val (he : In g ρ N e) : (scan i κ).val W e = Hybrid.Far.Mamba.scanned finer w r (tick e) γ (e head) (e channel) := by
  have ht := he.row; have hn := H.has.le
  rw [scan, keys_val H.has.ok, ← sum_subset (range_subset_range.2 (show start ρ + (tick e + 1) ≤ _ by omega)) fun J hJ hJ' => by
      rw [Ex.val_mul, H.pairs_val he (mem_range.1 hJ), if_neg (by have := mem_range.not.1 hJ'; omega), zero_mul],
    sum_range_add, sum_eq_zero fun J m => by have := mem_range.1 m; rw [Ex.val_mul, H.pairs_val he (by omega), if_neg (by omega), zero_mul], zero_add]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  rw [Ex.val_mul, H.pairs_val he (by omega), if_pos (by omega), Nat.add_sub_cancel_left, Ex.val_mul, Ex.val_leaf, he.looks, List.map, List.map, List.map, H.x_is j (by omega) _ (he.ok head) _ (he.ok channel)]
  refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) (sum_congr rfl fun k hk => ?_) rfl)
  have hk := Nat.le_of_lt_succ (mem_range.1 hk); have p := he.update (v := state) hk
  rw [← H.bc_is _ ht 1 le_rfl k hk, ← H.bc_is j (by omega) 0 zero_le_one k hk]
  have a := he.here H.has.ok []; have b := he.looks (fs := []) (start ρ + j)
  simp [spot, earlier, Ix.val] at a b ⊢
  simp [a, b]
/-- What the gate cuts to y, and the argument of s. -/
theorem gate_val (he : In g ρ N e) : let τ := tick e
    (scan i κ + 16 * ((gains i).number 185 45 - .num (2 ^ 44)) * stored room κ "mamba/x/silu" channels).val W e =
      Hybrid.Far.Mamba.scanned finer w r τ γ (e head) (e channel) + 16 * (2 ^ 41 * w "skip" [γ, e head] / Hybrid.Far.Mamba.gain w r τ γ (e head)) * Hybrid.Mamba.x finer w r τ γ (e head) (e channel) ∧
    (mine i "z_scale" [head, channel] * stored room i "mamba/z_across" channels).val W e = w "z_scale" [γ, e head, e channel] * Hybrid.onStream (r τ) (w "z") [γ, e head, e channel] :=
  ⟨by simp only [Ex.val_add, Ex.val_mul, Ex.val_sub, Ex.val_num, Cell.val_number, H.scan_val he, (H.gain_val he).2, ← H.x_is _ he.row _ (he.ok head) _ (he.ok channel), channels, H.stored_val he]; rfl,
   by rw [Ex.val_mul, H.sees.mine he, channels, H.stored_val he, H.zs _ he.row _ (Ok.tops he.ok _)]; rfl⟩
end Windows
end KL.Reach.MambaRules
