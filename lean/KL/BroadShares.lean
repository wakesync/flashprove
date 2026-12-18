-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadShares.lean: the router's numbers fit under the family wide's words (after WideValid). -/
import KL.BroadHeads
import KL.BroadGaps
namespace KL.Broad
open Finset Function Spec KL.Ints
variable [Z : Shape] [Reach] {m w : Layer} {L : ℕ → ℤ}
theorem Shares.ranks (S : Shares w) (F : Facts m w) (lg : ∀ k < Z.e + 1, |L k| ≤ 2 ^ 41 + 2 ^ 40) : Ranks w L ∧ ∀ r < 8, 0 ≤ given w L r ∧ given w L r ≤ w "words/largest" [r] := by
  have ze := F.ok.2.2.2.2.1
  obtain ⟨⟨f, -⟩, -, gz⟩ := gap_is ze L
  have gp (k) (hk : k < Z.e + 1) : 0 ≤ powerOf L k ∧ powerOf L k ≤ 8388608 := (power_le ze L hk).imp_right (·.trans (by norm_num))
  have none {k} (h : gap L k = 0) : 0 < powerOf L k := by rw [powerOf, h]; decide +kernel
  have top := (gz _ f).2.2 rfl
  have rk := ranked_lt w L
  have x0 (k) (hk : k < 8) (r) (hr : r < 8) : 0 ≤ w "words/rule" [k, r] := (F.at "rule" [eight, rank] 38 inside).1
  have b0 (e) (m : e ∈ range (Z.e + 1)) : 0 ≤ w "words/bonus" [e] := (F.at "bonus" [expert] 22 (by simpa using Nat.le_of_lt_succ (mem_range.1 m))).1
  have b1 : 0 ≤ word w "words/by_sigmoid" := (F.one "by_sigmoid" 22).1
  have mk (r) (hr : r < 8) : w "words/rule" [0, r] ≤ mark w L r ∧ w "words/rule" [2, r] * powerOf L (ranked w L r) ≤ mark w L r ∧ mark w L r ≤ w "words/rule" [0, r] + w "words/rule" [1, r] * 2048 + w "words/rule" [2, r] * 8388608 := by
    have s : 0 ≤ sigmoidOf w L (ranked w L r) ∧ sigmoidOf w L (ranked w L r) ≤ 2048 := finer_share _
    have := x0 0 (by omega) r hr; have := mul_nonneg (x0 1 (by omega) r hr) s.1; have := mul_nonneg (x0 2 (by omega) r hr) (gp _ (rk r)).1
    have := mul_le_mul_of_nonneg_left s.2 (x0 1 (by omega) r hr); have := mul_le_mul_of_nonneg_left (gp _ (rk r)).2 (x0 2 (by omega) r hr)
    unfold mark; omega
  have m0 (r) (hr : r ∈ range 8) : 0 ≤ mark w L r := (x0 0 (by omega) r (mem_range.1 hr)).trans (mk r (mem_range.1 hr)).1
  suffices sh : ∀ r < 8, (_ ∧ _ ∧ _) ∧ _ by refine ⟨⟨lg, (abs_of_nonneg (F.one "lift" 46).1).trans_le S.router.2.1, fun k hk => ?_, fun r hr => (sh r hr).1⟩, fun r hr => (sh r hr).2⟩; (
    have s : 0 ≤ sigmoidOf w L k ∧ sigmoidOf w L k ≤ 2048 := finer_share _
    have := (S.router.1 k hk).2; have := mul_nonneg b1 s.1; have := mul_le_mul_of_nonneg_left s.2 b1; have := b0 k (mem_range.2 hk)
    simp only [one, String.reduceAppend] at *; omega)
  intro r hr
  obtain ⟨a, b, c, d⟩ := S.shares r hr
  dsimp only at a b c d
  have p1 (k) (hk : k < Z.e + 1) := single_le_sum (f := powerOf L) (fun e m => (gp e (mem_range.1 m)).1) (mem_range.2 hk)
  have p2 := sum_le_card_nsmul (range (Z.e + 1)) (powerOf L) _ fun e m => (gp e (mem_range.1 m)).2
  have q1 (k) (hk : k < 8) := single_le_sum m0 (mem_range.2 hk)
  have q2 := sum_le_sum (s := range 8) fun k m => (mk k (mem_range.1 m)).2.2
  have nr (k) : 0 ≤ near w L r (r + k) * powerOf L (ranked w L (r + k)) ∧ near w L r (r + k) * powerOf L (ranked w L (r + k)) ≤ 8388608 := by have := gp _ (rk (r + k)); unfold near; split_ifs <;> omega
  have n1 : (if r < 2 then powerOf L (ranked w L r) else 0) ≤ (if r < 2 then ∑ k ∈ range (8 - r), near w L r (r + k) * powerOf L (ranked w L (r + k)) else 0) ∧
      (if r < 2 then ∑ k ∈ range (8 - r), near w L r (r + k) * powerOf L (ranked w L (r + k)) else 0) ≤ 8 * 8388608 := by
    split_ifs; swap; norm_num
    have := sum_le_card_nsmul (range (8 - r)) _ _ fun k _ => (nr k).2
    refine ⟨le_trans ?_ (single_le_sum (fun k _ => (nr k).1) (mem_range.2 (show 0 < 8 - r by omega))), by simp only [card_range, nsmul_eq_mul] at this; omega⟩
    rw [add_zero, near, if_pos (by omega), one_mul]
  have e := Wide.corners (a := (2 ^ 32 - w "words/largest" [r] * w "words/rule" [5, r]) * w "words/rule" [0, r]) (b := (2 ^ 32 - w "words/largest" [r] * w "words/rule" [5, r]) * w "words/rule" [1, r])
    (c := (2 ^ 32 - w "words/largest" [r] * w "words/rule" [5, r]) * w "words/rule" [2, r]) (d := w "words/largest" [r] * w "words/rule" [3, r]) (e := w "words/largest" [r] * (w "words/rule" [4, r] + w "words/rule" [6, r] * if r < 2 then 1 else 0))
    (finer_share (lifted w L (ranked w L r))) (gp _ (rk r)) fun s hs p hp => by linarith [d s hs p hp]
  have lr := F.at "largest" [rank] 16 (l := [r]) inside
  simp only [String.reduceAppend] at lr
  have c : 0 < w "words/rule" [3, r] ∨ 0 < w "words/rule" [4, r] ∨ 0 < w "words/rule" [5, r] ∧ (0 < w "words/rule" [0, 0] ∨ 0 < w "words/rule" [2, 0] ∧ word w "words/by_sigmoid" = 0 ∧ ∀ e < Z.e + 1, w "words/bonus" [e] = 0) := by
    by_contra! k
    have z (k) (hk : k < 8) (r) (hr : r < 8) (h : w "words/rule" [k, r] ≤ 0) : w "words/rule" [k, r] = 0 := h.antisymm (x0 k hk r hr)
    rw [z 3 (by omega) r hr k.1, z 4 (by omega) r hr k.2.1] at c
    have p5 : 0 < w "words/rule" [5, r] := (x0 5 (by omega) r hr).lt_of_ne fun e => by rw [← e] at c; omega
    obtain ⟨u, v⟩ := k.2.2 p5
    rw [z 0 (by omega) 0 (by omega) u] at c
    have p2 : 0 < w "words/rule" [2, 0] := (x0 2 (by omega) 0 (by omega)).lt_of_ne fun e => by rw [← e] at c; omega
    have f : word w "words/by_sigmoid" + _ = 0 := (mul_eq_zero.1 S.router.2.2).resolve_left fun e => by rw [e] at c; omega
    have b2 := sum_nonneg b0
    obtain ⟨e, he, q⟩ := v p2 (by omega)
    exact q ((sum_eq_zero_iff_of_nonneg b0).1 (by omega) e (mem_range.2 he))
  have y3 := x0 3 (by omega) r hr; have y4 := x0 4 (by omega) r hr; have y5 := x0 5 (by omega) r hr; have y6 := x0 6 (by omega) r hr
  have u4 := mul_le_mul_of_nonneg_left (p1 _ (rk r)) y4; have u5 := mul_le_mul_of_nonneg_left (q1 r hr) y5; have u6 := mul_le_mul_of_nonneg_left n1.1 y6
  have z4 := mul_nonneg y4 (gp _ (rk r)).1; have z5 := mul_nonneg y5 (m0 r (mem_range.2 hr)); have z6 : 0 ≤ w "words/rule" [6, r] * if r < 2 then powerOf L (ranked w L r) else 0 := mul_nonneg y6 (by have := gp _ (rk r); split_ifs <;> omega)
  have pos : 0 < total w L r := by
    unfold total
    rcases c with c | c | ⟨c, c' | ⟨c', g1, g2⟩⟩
    · omega
    · have := mul_pos c ((none top).trans_le (p1 _ f)); omega
    · have := mul_pos c (c'.trans_le ((mk 0 (by omega)).1.trans (q1 0 (by omega)))); omega
    · obtain ⟨_, ord, rk'⟩ := ranked_order ze w L
      have o : ¬ keyOf w L (ranked w L 0) < keyOf w L (leading L) := fun g => by have := (ord _ (rk 0) _ f).1 g; have := (rk' 0 (by omega)).2; omega
      have : gap L (ranked w L 0) = 0 := by have := (gz _ (rk 0)).1; simp only [keyOf, g1, g2 _ (rk 0), g2 _ f, top] at o; omega
      have := mul_pos c ((mul_pos c' (none this)).trans_le ((mk 0 (by omega)).2.1.trans (q1 0 (by omega)))); omega
  have low : 2 ^ 32 * mark w L r ≤ w "words/largest" [r] * total w L r := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (show w "words/rule" [3, r] + w "words/rule" [4, r] * powerOf L (ranked w L r) + w "words/rule" [5, r] * mark w L r + w "words/rule" [6, r] * (if r < 2 then powerOf L (ranked w L r) else 0) ≤ _ by unfold total; omega) lr.1)
    rw [mark, sigmoidOf]; split_ifs at * <;> linarith
  have s : given w L r ≤ _ := Int.ediv_le_of_le_mul pos low
  refine ⟨⟨⟨m0 r (mem_range.2 hr), by have := (mk r hr).2.2; omega⟩, ⟨pos, ?_⟩, by omega⟩, Int.ediv_nonneg (mul_nonneg (by norm_num) (m0 r (mem_range.2 hr))) pos.le, s⟩
  simp only [card_range, nsmul_eq_mul] at p2
  have := mul_le_mul_of_nonneg_left p2 y4; have := mul_le_mul_of_nonneg_left q2 y5; have := mul_le_mul_of_nonneg_left n1.2 y6
  unfold total; push_cast at *; linarith
end KL.Broad
