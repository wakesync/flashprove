-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridScan.lean: the marks give the windows, and the scan's sums are the function's. -/
import KL.HybridMamba
namespace KL.Super.Hybrid.MambaRules
open Super.MambaRules
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries weights data row_eq
open Nemotron.Axis
open KL.Mamba (look keys_val row_lt data_val past_val known truth)
variable [Shape] {κ : ℕ} {ε : Ex} {W : World} {B : Batch} {i a s n : ℕ} {e : Env} {S : Source} {r : ℕ → Row} {L : Starts} {finer : Bool}
structure Windows (W B L i a s n S r finer κ) : Prop extends Steps W B L i a s n S r finer κ where
  (weights : ∀ e, Ok e → prime ∣ (weightRule B i).val W e) (marks : (marksTab B i).own.Hold W)
namespace Windows
variable (H : Windows W B L i a s n S r finer κ)
include H
theorem ahead_val (he : In B a s n e) {k j} (hk : k ≤ 1) (hj : j < 32 * B.spans) : let x := MambaRules.read (more B) (stateOf W i a s (e group) (e head) (row B e))
    (ahead B i k).val W (look B e j) = if j < row B e - x.age - (if k = 1 then x.length else 0) then 1 else 0 := by
  intro x
  have h := he.update (v := edge) hk; have q := row_lt H.wide he.ok; have : B.spans ≤ 256 := (by have := H.slots.2.2.2.2; omega); have f := (H.step_is _ he.row _ (he.ok group) _ (he.ok head)).1.2.2.1
  obtain ⟨-, -, -, -, -, -, l2, -, c1, -, c2⟩ := data_val H.theirs
  obtain ⟨c, hc, p, hp, u, hu, c0, P, z⟩ := marks_lay (H.marks _ h.ok)
  have z := z c2; have hm := more_is (B := B); have := St.room_le (show more B ≤ 3 by omega)
  replace hm : (more B = 0 ∧ min (more B) 1 = 0) ∧ B.spans ≤ 32 ∨ (more B ≠ 0 ∧ min (more B) 1 = 1) ∧ 32 < B.spans := by omega
  have d (key f) (hm : (⟨.data, 0, key⟩, [B.spans - 1, 31], truth f) ∈ data B) (b) (hb : b < 32) : W ⟨.data, 0, key⟩ [j / 32, b] = if f (j / 32) b 0 then 1 else 0 := H.based.data _ hm _ (by simp; omega)
  have d1 := d "super/less_mark" (fun a b _ => a < b) (by simp [data]); have d2 := d "super/same_mark" (fun a b _ => a = b) (by simp [data])
  have v (y b) : (marksAt B i (.num k) (.on [mark])).bits W (Function.update (look B e j) mark b) y = (marksAt B i (.on [edge]) (.num b)).bits W (Function.update e edge k) y := by simp [marksAt, Cell.bits, heads]
  simp only [Ex.val_sub, Ex.val_mul, Ex.val_add, age, length, Cell.val_number, own_bits h, Ex.val_tie, val_var, val_num, known, Ex.val_leaf, List.map, vals_cons, vals_nil, Ix.val_one, update_self] at z
  simp only [update_other, row_update, edge_name, span_name, pos_name, group_name, head_name, ne_eq, Nat.reduceEqDiff, not_false_eq_true, c1 (e B.span) (by omega) (e pos) (by omega)] at z
  have y : (1024 * c + 32 * p + u : ℤ) = row B e - x.age - if k = 1 then x.length else 0 := by
    simp only [x, MambaRules.read, St.age, St.length, row] at f z q ⊢
    split_ifs at z ⊢ <;> have := zero_of_le z (by omega) (by omega) <;> omega
  clear f z
  rw [← y, ahead]; clear y; clear_value x
  obtain ⟨m, sp⟩ | ⟨m, sp⟩ := hm <;> simp only [m.2] at P <;> simp only [m.1, if_true, if_false, ne_eq, not_true, not_false_eq_true, forall_const, Nat.reduceAdd] at P c0 ⊢
  focus
    simp only [Ex.val_add, Ex.val_mul, Ex.val_sum, Cell.val_plane, v, known, Ex.val_leaf, List.map, vals_cons, vals_nil, Ix.val_one, update_self, mark_top, Nat.reduceAdd]
    rw [sum_hot hp fun b hb => (P b hb).2.1, sum_hot hp fun b hb => (P b hb).2.1, sum_hot hu fun b hb => (P b hb).2.2]
    simp [d1 p hp, d2 p hp, l2 (j % 32) (by omega) u (by omega)]; split_ifs <;> omega
  focus
    have g (key top f) (hm : (⟨.data, 0, key⟩, [top, 31], truth f) ∈ data B) (c) (hc : c ≤ top) (b) (hb : b < 32) : W ⟨.data, 0, key⟩ [c, b] = if f c b 0 then 1 else 0 := H.based.data _ hm _ (by simp; omega)
    have d1 := g "super/less_upper" (upper B).top (fun a b _ => a < b) (by simp [data]) (j / 1024) (by simp only [upper]; omega) c hc; have d2 := g "super/same_upper" (upper B).top (fun a b _ => a = b) (by simp [data]) (j / 1024) (by simp only [upper]; omega) c hc
    have d3 := l2 (j / 32 % 32) (by omega) p (by omega); have d4 := g "super/same_high" 31 (fun a b _ => a = b) (by simp [data]) (j / 32 % 32) (by omega) p hp
    have t (y b c d) : (marksAt B i (.num k) (.on [mark])).bits W (Function.update (Function.update (Function.update (look B e j) (upper B) c) high d) mark b) y = (marksAt B i (.on [edge]) (.num b)).bits W (Function.update e edge k) y := by
      simp [marksAt, Cell.bits, heads, upper, high]
    have rx (c d) : let e' := Function.update (Function.update (look B e j) (upper B) c) high d; (var (keyspan B)).val e' = j / 32 ∧ (radix [upper B, high]).val e' = 32 * c + d := by
      refine ⟨by simp [upper, high], ?_⟩
      simp [upper, high, mul_comm]
    rw [Ex.sums_cons, Ex.val_sum, sum_eq_single (j / 1024) (fun c hc n => by
        refine sum_eq_zero fun d hd => ?_
        have := mem_range.1 hd; have := rx c d; rw [List.foldr_nil, Ex.val_mul, Ex.val_tie, if_neg (by simp only [high] at *; omega), zero_mul]) (fun n => absurd (mem_range.2 (by simp only [upper]; omega)) n), Ex.sums_cons, Ex.val_sum,
      sum_eq_single (j / 32 % 32) (fun d hd n => by have := mem_range.1 hd; have := rx (j / 1024) d; rw [Ex.sums_nil, Ex.val_mul, Ex.val_tie, if_neg (by simp only [high] at *; omega), zero_mul]) fun n => absurd (mem_range.2 (by simp only [high]; omega)) n,
      Ex.sums_nil, Ex.val_mul, Ex.val_tie, if_pos (by have := rx (j / 1024) (j / 32 % 32); simp only at this; omega), one_mul]
    simp only [Ex.val_add, Ex.val_mul, Ex.val_sum, Cell.val_plane, t, known, Ex.val_leaf, List.map, vals_cons, vals_nil, Ix.val_one, update_self, Nemotron.Axis.mark_top, Nat.reduceAdd]
    rw [sum_hot hc fun b hb => (P b hb).1, sum_hot hc fun b hb => (P b hb).1, sum_hot hp fun b hb => (P b hb).2.1, sum_hot hp fun b hb => (P b hb).2.1, sum_hot hu fun b hb => (P b hb).2.2]
    simp [upper, high, d1, d2, d3, d4, l2 (j % 32) (by omega) u (by omega)]; split_ifs <;> omega
theorem weight_is : ∀ t < n, ∀ g ≤ group.top, ∀ h ≤ head.top, ∀ k ≤ 1, let w := Mamba.words (W.weights i) (request B L a s r t) g h (t - B.start L a s t)
    W (cell i "mamba/steps/weights") [a, s, t, g, h, k] = if k = 0 then w.near else w.far := H.has.index3 group head window fun e he =>
  eq_of_small (H.weight_val he ▸ H.weights e he.ok) (H.based.small ..) (by
    have := (walk_total (W.weights i "floor" [e group, e head]) (Mamba.token (W.weights i) (request B L a s r (row B e)) (e group) (e head)) (row B e - B.start L a s (row B e))).2.1
    rw [abs_le, Mamba.words]; omega)
theorem pairs_val (he : In B a s n e) {j} (hj : j < 32 * B.spans) : let o := B.start L a s (row B e); let w := Mamba.words (W.weights i) (request B L a s r (row B e)) (e group) (e head)
    (pairs B i).val W (look B e j) = if o ≤ j ∧ j ≤ row B e then (w (row B e - o)).reads (w (j - o)) else 0 := by
  intro o w
  obtain ⟨-, w3, w4⟩ := H.walks he.row (he.ok group) (he.ok head)
  have le : o ≤ row B e := start_le
  simp only [show B.start L a s (row B e) = o from rfl] at w3 w4
  simp only [pairs, Ex.val_mul, Ex.val_add, Ex.val_sub, past_val H.wide H.theirs he.ok hj, H.ahead_val he zero_le_one hj, H.ahead_val he le_rfl hj, zero_ne_one, if_false, if_true]
  by_cases c : o ≤ j ∧ j ≤ row B e; swap
  · rw [if_neg c]; split_ifs <;> first | (exfalso; omega) | simp
  have k := H.weight_is j (c.2.trans_lt he.row) _ (he.ok group) _ (he.ok head)
  have v (y) : (weight i (earlier B heads) y).val W (look B e j) = W (cell i "mamba/steps/weights") [a, s, j, e group, e head, y] := by simp [weight, heads, he.card, he.slot, Nat.div_add_mod]
  simp only [request_between c.1 c.2, start_between c.1 c.2] at k
  rw [if_pos c, v, v, k 0 zero_le_one, k 1 le_rfl, if_pos rfl, if_neg one_ne_zero, w4 _ (by omega)]
  split_ifs <;> first | (exfalso; omega) | simp [o]
theorem scan_val (he : In B a s n e) : (scan B i κ).val W e = Mamba.scanned finer (W.weights i) (request B L a s r (row B e)) (row B e - B.start L a s (row B e)) (e group) (e head) (e channel) := by
  have hB := H.wide; have q := row_lt hB he.ok; have ht := he.row; have hn := H.has.2.2
  have le := start_le (B := B) (L := L) (a := a) (s := s) (t := row B e)
  rw [scan, keys_val hB, ← sum_subset (range_subset_range.2 (show row B e + 1 ≤ _ by omega)) fun j hj hj' => by
      rw [Ex.val_mul, H.pairs_val he (mem_range.1 hj), if_neg (by have := mem_range.not.1 hj'; omega), zero_mul],
    sum_congr rfl (g := fun j => if B.start L a s (row B e) ≤ j then _ else 0) fun j hj => ?_, sum_from le]
  · rfl
  have hj := Nat.le_of_lt_succ (mem_range.1 hj)
  rw [Ex.val_mul, H.pairs_val he (by omega)]
  by_cases c : B.start L a s (row B e) ≤ j; swap; · simp [c]
  have X := H.x_is j (by omega) _ (he.ok group) _ (he.ok head) _ (he.ok channel); have K := H.bc_is j (by omega) _ (he.ok group) 0 zero_le_one
  rw [request_between c hj, start_between c hj] at X K
  rw [if_pos ⟨c, hj⟩, if_pos c, ← X, ← sum_congr rfl fun k hk => congrArg₂ (· * ·) (H.bc_is _ ht _ (he.ok group) 1 le_rfl k (Nat.le_of_lt_succ (mem_range.1 hk))) (K k (Nat.le_of_lt_succ (mem_range.1 hk)))]
  simp [matched, channels, he.card, he.slot, Nat.div_add_mod]
/-- What the gate cuts to y, and the argument of s. -/
theorem gate_val (he : In B a s n e) : let w := W.weights i; let ρ := request B L a s r (row B e); let τ := row B e - B.start L a s (row B e)
    (scan B i κ + ((gains B i).number 185 45 - .num (2 ^ 44)) * stored B κ "mamba/x/silu" channels).val W e =
      Mamba.scanned finer w ρ τ (e group) (e head) (e channel) + 2 ^ 41 * w "skip" [e group, e head] / Mamba.gain w ρ τ (e group) (e head) * Mamba.x finer w ρ τ (e group) (e head) (e channel) ∧
    (matrix i "z_scale" channels * timesCoded i (S.features B) "z" (each channels) d).val W e = w "z_scale" [e group, e head, e channel] * onStream (ρ τ) (w "z") [e group, e head, e channel] :=
  ⟨by simp only [Ex.val_add, Ex.val_mul, Ex.val_sub, Ex.val_num, Cell.val_number, H.scan_val he, (H.gain_val he).2, ← H.x_is _ he.row _ (he.ok group) _ (he.ok head) _ (he.ok channel)]; simp [channels, he.card, he.slot],
   by rw [Ex.val_mul, H.carries.coded he "z" (each channels) (by simp [channels]), val_matrix, vals_each, request_self]; rfl⟩
end Windows
end KL.Super.Hybrid.MambaRules
