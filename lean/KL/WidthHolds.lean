-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WidthHolds.lean: what the rules on the width force in bf16. -/
import KL.StrictHolds
set_option exponentiation.threshold 900
namespace KL.Spec
open Finset
/-- No other k odd numbers add up to only k ^ 2 than the first. -/
theorem Bits.first {b : ℕ → ℤ} : ∀ {n}, Bits b n → (∑ j ∈ range n, b j) ^ 2 ≤ ∑ j ∈ range n, (2 * j + 1) * b j ∧
    (∑ j ∈ range n, (2 * j + 1) * b j = (∑ j ∈ range n, b j) ^ 2 → ∀ j < n, b j = if (j : ℤ) < ∑ j ∈ range n, b j then 1 else 0)
  | 0, _ => by simp
  | n + 1, h => by
    have g : Bits b n := fun k m => h k (by omega)
    obtain ⟨le, first⟩ := g.first; have s := g.sum
    simp only [sum_range_succ]; generalize ∑ j ∈ range n, b j = k, ∑ j ∈ range n, (2 * j + 1) * b j = y at *
    rcases h n n.lt_succ_self with z | z <;> rw [z]
    · refine ⟨by simpa, fun e j m => ?_⟩
      rcases (Nat.lt_succ_iff.1 m).eq_or_lt with rfl | m; exacts [by rw [z, if_neg (by omega)], by simpa using first (by simpa using e) j m]
    refine ⟨by nlinarith, fun e j m => ?_⟩
    obtain rfl : k = n := by nlinarith
    rcases (Nat.lt_succ_iff.1 m).eq_or_lt with rfl | m; exacts [by rw [z, if_pos (by omega)], by rw [first (by nlinarith) j m, if_pos (by omega), if_pos (by omega)]]
end KL.Spec
namespace KL.Bf16.Whole
open Finset Function Spec Ends Nemotron
variable {X : Whole} {w : Tensors}
variable (X w) in
/-- All norms divide by n and have the last norm's epsilon, and nothing adds to the stream from channel n on. -/
structure Narrow (n : ℕ) : Prop where
  within : 1 ≤ n ∧ n ≤ X.Z.width
  norms : ∀ i key, i < X.Z.layers ∧ (key = "numbers1" ∨ key = "numbers2") ∨ i = 0 ∧ key = "last/numbers" →
    ∑ j ∈ range 4, numbers w i key [0, j] = n ∧ ∑ j ∈ range 4, numbers w i key [1, j] = ∑ j ∈ range 4, numbers w 0 "last/numbers" [1, j]
  layers : ∀ i < X.Z.layers, ∀ d, n ≤ d → d < X.Z.width → (∀ h < X.Z.heads, ∀ c < 128, numbers w i "o" [d, h, c] = 0) ∧
    (X.Z.hidden i = 0 → ∀ k < X.Z.neurons, numbers w i "down" [d, k] = 0 ∧ ∀ e < X.Z.experts, numbers w i "routed_down" [e, k, d] = 0) ∧ ∀ k < X.Z.hidden i, numbers w i "down" [d, k] = 0
  lines : ∀ v < X.ends.lines, ∀ d, n ≤ d → d < X.Z.width → numbers w 0 "embedding/lines" [v, d] = 0
theorem totals_val {W : World} {i key} (ok : X.Z.width < 2 ^ 14) (h : Among.Holds ⟨i, key, each [number, piece], 0, X.Z.width, 64⟩ W.weights) {e} (he : Ok e) :
    ∃ x : ℤ, ∑ j ∈ range 4, numbers W.weights i key [e number, j] = x / 2 ^ 64 ∧ |x| ≤ 2 ^ 82 ∧ (Frame.normTotals (i, key)).val W e ≡ x [ZMOD prime] := by
  choose! x a b c using fun j (hj : j ∈ range 4) => counted_val h (he.update (v := piece) (Nat.le_of_lt_succ (mem_range.1 hj))) (by simp)
  exact ⟨∑ j ∈ range 4, x j, by push_cast; rw [sum_div]; exact sum_congr rfl fun j m => by simpa using a j m,
    (abs_sum_le (n := 4) (f := x) (A := 2 ^ 80) fun j m => by have := b j (mem_range.2 m); simp only [abs_le] at *; omega).trans (by norm_num), Int.ModEq.sum c⟩
theorem Format.live {W : World} (F : X.Format W.weights) (yes : X.Z.narrow) (ok : X.Z.ok X.B) (D : Based (X.Z.groupData ++ X.Z.widthData) W) (R : X.strictOnce.Hold W) :
    ∃ n, X.Narrow W.weights n ∧ ∀ e, Ok e → n ≤ e X.Z.d → X.Z.live.val W e = 0 := by
  replace R := R.of_all (.tail _ (.tail _ (.head _))); rw [Frame.widthRules, if_pos yes] at R
  replace D := D.mono (List.subset_append_right ..); rw [Frame.widthData, if_pos yes] at D
  have some := ok.1; have few := ok.2.1; have top : X.Z.width - 1 + 1 = X.Z.width := Nat.sub_add_cancel some
  let b (j : ℕ) := W ⟨.cell, 0, "width/live"⟩ [0, j]
  have B : Bits b X.Z.width := fun k m => by have := (R _ (ok_zero.update (v := X.Z.d) (Nat.le_sub_one_of_lt m))).within _ (.head _); simp at this; simp only [b]; omega
  have all (e) : (Ex.sum X.Z.d X.Z.live).val W e = ∑ j ∈ range X.Z.width, b j := by simp [Frame.live, top, b]
  have z := (R _ ok_zero).zero _ (.head _)
  rw [Ex.val_sub, Ex.val_mul, all, Ex.val_sum, Frame.d_top, top, sum_congr rfl (g := fun j => (2 * j + 1) * b j) fun j m => by
    have := D.data _ (.head _) [j] (.cons (Nat.le_sub_one_of_lt (mem_range.1 m)) .nil); simp at this; simp [datum, Frame.live, this, b]] at z
  have s := B.sum; have t := abs_le.1 (abs_sum_le (n := X.Z.width) (f := fun j => (2 * j + 1) * b j) (A := 2 ^ 15) fun j m => by rcases B j m with u | u <;> simp [u]; rw [abs_le]; omega)
  have first := B.first.2 (by have := zero_of_le z (by nlinarith) (by nlinarith); linarith)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le s.1; rw [hn] at first s
  have U {i key} (h : i < X.Z.layers ∧ (key = "numbers1" ∨ key = "numbers2") ∨ i = 0 ∧ key = "last/numbers") : Among.Holds ⟨i, key, each [number, piece], 0, X.Z.width, 64⟩ W.weights := by
    rcases h with ⟨h, rfl | rfl⟩ | ⟨rfl, rfl⟩
    exacts [F.layer h (s := ("numbers1", _)) (by simp [shapes, each]), F.layer h (s := ("numbers2", _)) (by simp [shapes, each]), F.last (.head _)]
  have head := Frame.mem_norms.1 (Frame.first_mem (Z := X.Z)); have u := U head
  have count : ∑ j ∈ range 4, numbers W.weights 0 X.Z.firstNorm [0, j] = n := by
    obtain ⟨x, a, le, c⟩ := totals_val few u ok_zero
    have z := (R _ ok_zero).zero _ (.tail _ (.head _))
    rw [Ex.val_sub, Ex.val_mul, all, hn, Ex.val_num, show (Ex.sum piece _).val W _ = (Frame.normTotals (0, X.Z.firstNorm)).val W fun _ => 0 by simp [Frame.normTotals, counted, Ex.val_upTo]] at z
    rw [abs_le] at le; have := zero_of_le (z.add c.dvd) (by omega) (by omega)
    rw [a, show x = 2 ^ 64 * n by omega]; push_cast; ring
  have same {i key} (h : i < X.Z.layers ∧ (key = "numbers1" ∨ key = "numbers2") ∨ i = 0 ∧ key = "last/numbers") (k) (two : k ≤ 1) :
      ∑ j ∈ range 4, numbers W.weights i key [k, j] = ∑ j ∈ range 4, numbers W.weights 0 X.Z.firstNorm [k, j] := by
    rcases List.mem_cons.1 (Frame.norms_eq ▸ Frame.mem_norms.2 h) with e | m; · cases e; rfl
    have o := ok_zero.update (v := number) two
    obtain ⟨x, a, le, c⟩ := totals_val few (U h) o; obtain ⟨y, a', le', c'⟩ := totals_val few u o
    have z := (R _ o).zero _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m))))
    rw [Ex.val_sub] at z; rw [abs_le] at le le'; rw [update_self] at a a'
    have := zero_of_le ((z.add c.dvd).sub c'.dvd) (by omega) (by omega)
    rw [a, a', show x = y by omega]
  have l (e) (o : Ok e) (far : n ≤ e X.Z.d) : X.Z.live.val W e = 0 := (show _ = b (e X.Z.d) by simp [Frame.live, b]).trans ((first _ (Nat.lt_of_le_sub_one some (o _))).trans (if_neg (by omega)))
  have dead {i key ixs e} (o : Ok e) (far : n ≤ e X.Z.d) (h : Among.Holds { layer := i, key, ixs } W.weights) (z : prime ∣ ((1 - X.Z.live) * counted i key ixs 133).val W e) : numbers W.weights i key (vals e ixs) = 0 := by
    obtain ⟨y, a, -, c⟩ := counted_val h o le_rfl
    rw [Ex.val_mul, Ex.val_sub, l e o far, Ex.val_one, sub_zero, one_mul] at z
    simpa [h.zero o a (by simpa using z.add c.dvd)] using a
  have part {i} (hi : i < X.Z.layers) {q} (m : q ∈ (X.Z.adding i)) {e} (o : Ok e) (far : n ≤ e X.Z.d) : numbers W.weights i q.1 (vals e q.2) = 0 :=
    dead o far (by have := F.layer hi (s := q) (by revert q; unfold Frame.adding shapes; split <;> simp [each]); revert q; unfold Frame.adding; split <;> simp +contextual [among])
      ((R _ o).zero _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem m⟩))))
  refine ⟨n, ⟨⟨by have := (F.norms few head).1.trans_eq count; exact_mod_cast this, by omega⟩,
    fun i key h => ⟨(same h 0 zero_le_one).trans count, (same h 1 le_rfl).trans (same (.inr ⟨rfl, rfl⟩) 1 le_rfl).symm⟩, fun i hi d le lt => ⟨fun h hh c hc => ?_, fun z k hk => ⟨?_, fun x hx => ?_⟩, fun k hk => ?_⟩, fun v hv d le lt => ?_⟩, l⟩
  all_goals have o := ok_zero.update (v := X.Z.d) (Nat.le_sub_one_of_lt lt)
  · simpa [channel, Nat.div_add_mod] using part hi (.head _) (((o.update (v := X.Z.head) (Nat.le_sub_one_of_lt hh)).update (v := pair) (i := c / 2) (by simp; omega)).update (v := side) (i := c % 2) (by simp; omega)) (by simpa)
  · simpa using part hi (q := ("down", each [X.Z.d, X.Z.neuron])) (by simp [Frame.adding, z]) (o.update (v := X.Z.neuron) (Nat.le_sub_one_of_lt hk)) (by simpa)
  · simpa using part hi (q := ("routed_down", each [X.Z.expert, X.Z.neuron, X.Z.d])) (by simp [Frame.adding, z]) ((o.update (v := X.Z.neuron) (Nat.le_sub_one_of_lt hk)).update (v := X.Z.expert) (Nat.le_sub_one_of_lt hx)) (by simpa)
  · simpa using part hi (q := ("down", each [X.Z.d, X.Z.wide i])) (by simp [Frame.adding, (Nat.zero_lt_of_lt hk).ne']) (o.update (v := X.Z.wide i) (Nat.le_sub_one_of_lt hk)) (by simpa)
  · replace o := (ok_zero.update (v := X.ends.word) (Nat.le_sub_one_of_lt hv)).update (v := X.Z.d) (Nat.le_sub_one_of_lt lt)
    simpa using dead o (by simpa) (F.last (s := (_, _)) (.tail _ (.tail _ (.head _)))) ((R _ o).zero _ (List.mem_append_right _ (.head _)))
/-- **One whole width and one epsilon.** -/
theorem Format.narrow (F : X.Format w) (yes : X.Z.narrow) (ok : X.Z.ok X.B) : ∃ n, X.Narrow w n := by obtain ⟨W, rfl, D, R⟩ := F.strict; exact (F.live yes ok D R).imp fun _ => And.left
end KL.Bf16.Whole
