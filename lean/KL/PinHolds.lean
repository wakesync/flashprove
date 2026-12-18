-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PinHolds.lean: what the pins force in bf16. -/
import KL.StrictHolds
import KL.WidthHolds
import KL.TurnHolds
set_option exponentiation.threshold 900
namespace KL.Bf16.Whole
open Finset Function Spec Ends Nemotron
variable {X : Whole} {w : Tensors} {W : World}
theorem bit_is {i key ixs e} (h : Among.Holds ⟨i, key, ixs, 0, 1, 0⟩ W.weights) (he : Ok e) {y : ℤ} (hy : y = 0 ∨ y = 1) (z : prime ∣ (counted i key ixs 0).val W e - y) : numbers W.weights i key (vals e ixs) = y := by
  obtain ⟨x, a, b, c⟩ := counted_val h he (by simp); dsimp only at a b c
  have := zero_of_le (z.add c.dvd) (by simp at b; omega) (by simp at b; omega)
  rw [a, show x = y by omega]; simp
theorem row_laid {i r} (F : X.Format W.weights) (hi : i < X.Z.layers) (h : X.fixed i) (b : ¬X.Z.lone) (D : Based X.Z.turnData W) (R : (X.Z.turnRules i).Hold W) (lt : r < X.Z.rows.length)
    (hot : prime ∣ W ⟨.cell, i, "turn/hot"⟩ [0, r] - 1) : X.Z.Laid (numbers W.weights i) r := by
  have k : ∀ k < X.Z.rows.length, W ⟨.cell, i, "turn/hot"⟩ [0, k] = if k = r then 1 else 0 := by
    have R := R; rw [Frame.turnRules, if_neg h.1, if_neg b] at R
    have n := Frame.few (Z := X.Z)
    have B : Bits (W ⟨.cell, i, "turn/hot"⟩ [0, ·]) X.Z.rows.length := fun k m => by have := (R _ (ok_zero.update (v := X.Z.menu) (i := k) (by simp; omega))).within _ (.head _); simp at this ⊢; omega
    have z := (R _ ok_zero).zero _ (.head _)
    rw [Ex.val_sub, Frame.picked, Ex.val_sum, ← sum_subset (s₁ := range X.Z.rows.length) (by simp; omega) fun x m o => by
      rw [Ex.val_mul, Ex.val_leaf, vals_each, Frame.datum D (by simp [Frame.turnNames, h.1, b]) (ok_zero.update (Nat.le_of_lt_succ (mem_range.1 m)))]; simp [Frame.turnAt, List.getElem?_eq_none (by simpa using o : X.Z.rows.length ≤ x)], sum_congr rfl fun x m => by
      rw [Ex.val_mul, Ex.val_leaf, vals_each, Frame.datum D (by simp [Frame.turnNames, h.1, b]) (ok_zero.update (by simp at m ⊢; omega)), show X.Z.turnAt .. = 1 by simp [Frame.turnAt, mem_range.1 m], one_mul]] at z
    simp only [Frame.hot, Ex.val_leaf, vals_cons, vals_nil, Ix.val_num, Ix.val_one, update_self, Ex.val_one] at z
    have := B.sum
    obtain ⟨r', -, k⟩ := B.one_hot (by have := zero_of_le z (by simp at this ⊢; omega) (by simp at this ⊢; omega); omega)
    obtain rfl : r = r' := by by_contra c; rw [show W _ [0, r] = _ from k r lt, if_neg c] at hot; exact absurd (zero_of_le hot (by omega) (by omega)) (by omega)
    exact k
  intro t a p c d e j two
  have o := ((ok_zero.update (v := X.Z.turn) (Nat.le_sub_one_of_lt a)).update (v := pair) (Nat.le_of_lt_succ c)).update (v := trig) (Nat.le_of_lt_succ e)
  obtain ⟨x, u, v, y⟩ := Whole.total_val (Whole.among_turn h j ▸ F.layer hi (Whole.turn_mem j)) (by split <;> omega) o
  have z := Frame.rule_val h.1 b D lt k two o ▸ (R _ o).zero (X.Z.turnRule i j) (by rw [Frame.turnRules, if_neg h.1, if_neg b]; interval_cases j <;> simp)
  simp only [update_self, update_other (u := X.Z.turn) (v := trig) (by simp), update_other (u := pair) (v := trig) (by simp), update_other (u := X.Z.turn) (v := pair) (by simp)] at y z
  have := abs_le.1 (Frame.valueAt_le (Z := X.Z) X.Z.rows (.mk fun _ => X.Z.made) j r t p d); rw [abs_le] at u
  have := zero_of_le (z.add v.dvd) (by omega) (by omega)
  rw [y, show x = X.Z.valueAt X.Z.rows (.mk fun _ => X.Z.made) j r t p d by omega]
/-- Of a sum of marked bits that is 1, some term isn't 0. -/
theorem marked {v : Var} {n c : Nm} {P : ℕ → Prop} [DecidablePred P] (d : ∀ k ≤ v.top, W n [k] = if P k then 1 else 0) (z : prime ∣ (Ex.sum v (.leaf n (each [v]) * .leaf c [.num 0, .on [v]]) - 1).val W fun _ => 0) :
    ∃ k, P k ∧ W c [0, k] ≠ 0 := by
  by_contra no; push Not at no
  rw [Ex.val_sub, Ex.val_sum, sum_eq_zero fun k m => by simp [d k (Nat.le_of_lt_succ (mem_range.1 m))]; exact no k] at z
  exact absurd (show prime ∣ 0 - 1 from z) (by decide +kernel)
variable (X w) in
/-- **What the pins show.** -/
structure Pinned : Prop where
  width : X.Z.narrow → X.Z.least ≤ X.Z.width → ∃ n, X.Narrow w n ∧ X.Z.least ≤ n
  epsilon : X.Z.epsilon ≠ 0 → X.Z.epsilon < 2 ^ 80 → ∑ j ∈ range 4, numbers w 0 X.Z.firstNorm [1, j] = X.Z.epsilon / 2 ^ 64
  used : X.Z.used ≠ 0 → ∀ v < X.ends.lines, numbers w 0 "head/unused" [v] = if X.Z.used ≤ v then 1 else 0
  groups : X.Z.groups → X.Z.sources < 2 ^ 100 → ∃ k < min X.Z.heads X.Z.sources, X.Even w (k + 1) ∧ (X.Z.keyHeads ≠ [] → k + 1 ∈ X.Z.keyHeads)
  dense : ∀ i < X.Z.layers, X.Z.pinAt i 0 < 2 ∧ X.Z.hidden i = 0 → numbers w i "dense" [0, 0] = X.Z.pinAt i 0
  rows : ∀ i < X.Z.layers, X.fixed i → ¬X.Z.lone → X.Z.pinAt i 1 ≠ 0 → ∃ r < X.Z.rows.length, (X.Z.pinAt i 1).testBit r ∧ X.Z.Laid (numbers w i) r
theorem Format.pins_hold (F : X.Format w) (ok : X.Z.ok X.B) : X.Pinned w := by
  obtain ⟨S, W, D, rfl, R⟩ := id F
  have s : X.strictOnce.Hold W := R.of_all (by simp)
  have P := s.of_all (.tail _ (.tail _ (.tail _ (.head _)))); replace P x m e he := (P e he).zero x m
  have D₁ : Based (X.Z.groupData ++ X.Z.widthData) W := D.mono fun _ m => .tail _ (List.mem_append_right _ ((List.mem_append.1 m).elim (List.mem_append_left _) fun m => List.mem_append_right _ (List.mem_append_left _ m)))
  have D₂ : Based (X.Z.pinData X.ends.lines) W := D.mono fun _ m => .tail _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ m)))
  simp only [Frame.pinRules, Frame.layerPins, List.forall_mem_append, List.forall_mem_flatMap] at P
  obtain ⟨⟨⟨a, b⟩, c, d⟩, l⟩ := P
  refine ⟨fun yes le => ?_, fun n lt => ?_, fun n v hv => ?_, fun yes few => ?_, fun i hi lt => ?_, fun i hi h lone n => ?_⟩
  · obtain ⟨n, k, z⟩ := F.live yes ok D₁ s
    refine ⟨n, k, not_lt.1 fun lt => ?_⟩
    have u := a _ (by rw [if_neg (by omega)]; exact .head _) _ ok_zero
    have := z _ (ok_zero.update (v := X.Z.d) (i := X.Z.least - 1) (by simp; omega)) (by simp; omega)
    simp [Frame.live] at u this; rw [this] at u; exact absurd u (by decide +kernel)
  · have U : Among.Holds ⟨0, X.Z.firstNorm, each [number, piece], 0, X.Z.width, 64⟩ W.weights := by
      unfold Frame.firstNorm; split; exacts [F.last (.head _), F.layer (Nat.pos_of_ne_zero ‹_›) (s := ("numbers1", _)) (by simp [shapes, each])]
    obtain ⟨x, e, le, y⟩ := totals_val ok.2.1 U (ok_zero.update (v := number) (i := 1) le_rfl)
    have z := b _ (by rw [if_neg n]; exact .head _) _ ok_zero
    rw [Ex.val_sub, Ex.val_num, show (Ex.sum piece _).val W _ = (Frame.normTotals (0, X.Z.firstNorm)).val W (update (fun _ => 0) number 1) by simp [Frame.normTotals, counted, Ex.val_upTo]] at z
    rw [abs_le] at le; have := zero_of_le (z.add y.dvd) (by omega) (by omega)
    simpa [show x = X.Z.epsilon by omega] using e
  · have o := ok_zero.update (v := X.ends.word) (Nat.le_sub_one_of_lt hv)
    have z := c _ (by rw [if_neg n]; exact .head _) _ o; unfold Frame.unusedRule at z
    have u {y : ℤ} (hy : y = 0 ∨ y = 1) (z : prime ∣ (counted 0 "head/unused" (each [X.ends.word]) 0).val W (update (fun _ => 0) X.ends.word v) - y) : numbers W.weights 0 "head/unused" [v] = y := by
      simpa using bit_is (y := y) (F.last (s := ("head/unused", each [X.ends.word])) (by simp [endShapes])) o hy z
    dsimp only at z; split at z
    · rw [if_neg (by omega)]; simpa using u (.inl rfl) (by simpa using z)
    have e : W ⟨.data, 0, "pin/unused"⟩ [v] = if X.Z.used ≤ v then 1 else 0 := D₂.data (_, [X.ends.lines - 1], fun l => if X.Z.used ≤ l.headD 0 then 1 else 0) (List.mem_append_left _ (by rw [if_neg (by omega)]; exact .head _)) [v] (.cons (Nat.le_sub_one_of_lt hv) .nil)
    rw [u (y := if X.Z.used ≤ v then 1 else 0) (by split <;> simp) (by simpa [e] using z)]; split <;> simp
  · obtain ⟨k, lt, e, hot⟩ := F.evenAt yes ⟨ok.2.2.2.2.1, few⟩ D₁ s
    refine ⟨k, lt, e, fun n => ?_⟩
    obtain ⟨j, p, u⟩ := marked (P := fun j => j + 1 ∈ X.Z.keyHeads ∧ j < min X.Z.heads X.Z.sources) (fun j m => D₂.data (_, tops [X.Z.group], fun l => if l.headD 0 + 1 ∈ X.Z.keyHeads ∧ l.headD 0 < min X.Z.heads X.Z.sources then 1 else 0)
      (List.mem_append_right _ (List.mem_append_left _ (by rw [if_neg n]; exact .head _))) [j] (.cons m .nil)) (d _ (by rw [if_neg n]; exact .head _) _ ok_zero)
    obtain rfl : j = k := by_contra fun c => u ((hot j p.2).trans (if_neg c))
    exact p.1
  · have U : Among.Holds ⟨i, "dense", each [number, piece], 0, 1, 0⟩ W.weights := F.layer hi (s := ("dense", _)) (by simp [shapes, each, lt.2])
    have z := (l i (List.mem_range.2 hi)).1 _ (by rw [if_pos lt]; exact .head _) _ ok_zero
    simpa using bit_is (y := X.Z.pinAt i 0) U ok_zero (by omega) (by convert z using 2; simp [counted, Ex.val_upTo])
  have T : (X.Z.turnRules i).Hold W := by
    have := (R.of_all (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hi))))).of_all (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    rwa [if_pos h] at this
  obtain ⟨r, p, u⟩ := marked (P := fun r => (X.Z.pinAt i 1).testBit r ∧ r < X.Z.rows.length) (fun j m => D₂.data _ (Frame.mask_mem hi n) [j] (.cons m .nil)) ((l i (List.mem_range.2 hi)).2 _ (by rw [if_neg n]; exact .head _) _ ok_zero)
  refine ⟨r, p.2, p.1, row_laid F hi h lone (D.mono fun _ m => .tail _ (List.mem_append_left _ m)) T p.2 ?_⟩
  rw [Frame.turnRules, if_neg h.1, if_neg lone] at T
  have := (T _ (ok_zero.update (v := X.Z.menu) (i := r) (by have := p.2; simp; omega))).within _ (.head _); simp at this
  rw [show W _ [0, r] = 1 by omega]; simp
end KL.Bf16.Whole
