-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The sum-check over E on plain values: what the verifier computes at its end. -/
import Direct.BinaryRootSumcheckMath
import KL.BinRules
noncomputable section
namespace Readable.Direct.Three
open KL Bin Finset
variable (σ : ℕ → E)

theorem sum_mapIdx {α : Type} (l : List α) (f : ℕ → α → E) : (l.mapIdx f).sum = ∑ j : Fin l.length, f j l[j] := by
  rw [List.mapIdx_eq_ofFn, List.sum_ofFn]; rfl
theorem pick {α : Type} (f : α → E) (l : List α) {m} (h : m < l.length) : (l.mapIdx fun i n => (if m = i then 1 else 0) * f n).sum = f l[m] := by
  rw [sum_mapIdx, sum_eq_single ⟨m, h⟩ (fun j _ ne => by rw [if_neg fun e => ne (Fin.ext e.symm), zero_mul]) (by simp)]; simp
theorem zero_mem (n : ℕ) : 0 ∈ [n % 3, n / 3 % 3, n / 9] ↔ ¬ inCube n := by simp only [inCube, List.mem_cons, decide_eq_true_eq, List.not_mem_nil, or_false]; omega
theorem sent_eq (f : ℕ → E) {m} (h : m < 26) : (((List.range 27).erase 13).mapIdx fun i n => (if m = i then 1 else 0) * f n).sum = f (skip m) := by
  rw [pick f _ (by exact h)]; refine congrArg f ?_; revert m; decide
def marks (first t : ℕ) : E := (((List.range 27).filter fun n => 0 ∉ [n % 3, n / 3 % 3, n / 9]).map fun n => if t = first + n then 1 else 0).sum
theorem marks_sum {first N : ℕ} (h : first + 27 ≤ N) : ∑ t ∈ range N, marks first t * σ t = cubeSum fun n => σ (first + n) := by
  have (t : ℕ) : marks first t = ∑ n ∈ range 27, if inCube n then if t = first + n then 1 else 0 else 0 := by
    simp only [marks, zero_mem, not_not]; rw [← sum_filter]; rfl
  simp only [this, sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun n hn => by split_ifs <;> simp [show first + n < N by have := mem_range.1 hn; omega]
/-- The weights that message k puts on the masks. -/
def onMask (K k : ℕ) (w : ℕ → E) (t : ℕ) : E :=
  (∑ i ∈ range 13, ((if t = 27 * k + i then 1 else 0) * w i + (if t = 27 * k + 14 + i then 1 else 0) * w (13 + i))) +
    if k + 1 < K then marks (27 * k + 27) t * w 0 else 0
theorem onMask_sum {K k : ℕ} (h : k < K) (w : ℕ → E) : ∑ t ∈ range (27 * K), onMask K k w t * σ t = ∑ m ∈ range 26, w m * mask σ K k m := by
  simp only [onMask, mask, add_mul, mul_add, sum_add_distrib, sum_mul]
  refine congrArg₂ _ ?_ ?_
  · rw [sum_range_add _ 13 13, sum_comm, sum_comm (s := range (27 * K))]
    refine congrArg₂ _ ?_ ?_ <;> refine sum_congr rfl fun i hi => ?_ <;> have := mem_range.1 hi
    · simp [skip, this, show 27 * k + i < 27 * K by omega]
    · simp [skip, show 27 * k + 14 + i < 27 * K by omega, show 27 * k + (13 + i + 1) = 27 * k + 14 + i by omega]
  · split_ifs with g
    · simp only [mul_right_comm _ (w 0), ← sum_mul, marks_sum σ (show 27 * k + 27 + 27 ≤ 27 * K by omega)]; simp [g, mul_comm]
    · simp [g]
theorem inverse_mul {a : E} (h : a ≠ 0) : a ^ (2 ^ 128 - 2) * a = 1 := by rw [← pow_succ]; exact pow_unit h rfl

/-- **The equation at the end.** W j are the weights on the entries of message j. -/
theorem end_eq {l : List Round} (some : l ≠ []) {inv eps : E} (unit : inv * (eps * (point l).prod) = 1) (W : ℕ → Round → ℕ → E)
    (hW : ∀ j q, ∀ m < 26, W j q m = inv * onSent q.2.1 q.2.2.1 q.2.2.2 m * ((point l).drop (3 * j + 3)).prod) (R mu S : E) :
    R + ((l.mapIdx fun j q => ∑ m ∈ range 26, W j q m * q.1 m).sum - inv * mu * (point l).prod) + ∑ t ∈ range (27 * l.length),
      (marks 0 t * inv * (point l).prod - (l.mapIdx fun j q => onMask l.length j (W j q) t).sum) * σ t + inv * eps * S =
    inv * (rider σ l.length 0 (eps * R + cubeSum σ - mu) l + eps * S) := by
  have first := marks_sum σ (first := 0) (N := 27 * l.length) (by have := List.length_pos_iff.2 some; omega)
  have a : ∑ t ∈ range (27 * l.length), marks 0 t * inv * (point l).prod * σ t = cubeSum σ * inv * (point l).prod := by
    simp only [zero_add] at first; rw [← first, sum_mul, sum_mul]; exact sum_congr rfl fun _ _ => by ring
  simp only [rider_eq, sum_mapIdx, sub_mul, sum_sub_distrib, a, sum_mul, sum_comm (s := range (27 * l.length)), onMask_sum σ (Fin.is_lt _), zero_add]
  have b : ∑ j : Fin l.length, ∑ m ∈ range 26, W j l[j] m * l[j].1 m - ∑ j : Fin l.length, ∑ m ∈ range 26, W j l[j] m * mask σ l.length j m =
      inv * ∑ j : Fin l.length, ∑ m ∈ range 26, onSent l[j].2.1 l[j].2.2.1 l[j].2.2.2 m * ((point l).drop (3 * j + 3)).prod *
        (l[j].1 m - mask σ l.length j m) := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => sum_congr rfl fun m hm => by rw [hW _ _ m (mem_range.1 hm)]; ring
  linear_combination b - R * unit
/-- **The messages give the masks**, beside those of X Y Z in later messages, which mask nothing. -/
theorem masks_eq {K : ℕ} {σ σ' : ℕ → E} (mu : cubeSum σ = cubeSum σ') (sent : ∀ k < K, ∀ m < 26, mask σ K k m = mask σ' K k m)
    (idle : ∀ k < K, 0 < k → σ (27 * k + 13) = σ' (27 * k + 13)) : ∀ t < 27 * K, σ t = σ' t := by
  have step (k) (hk : k < K) (later : ∀ t < 27 * K, 27 * k + 27 ≤ t → σ t = σ' t) (m) (hm : m < 26) : σ (27 * k + skip m) = σ' (27 * k + skip m) := by
    have := sent k hk m hm
    simp only [mask, cubeSum] at this
    split at this; swap; simpa using this
    rwa [sum_congr rfl fun n hn => by rw [later _ (by have := mem_range.1 hn; omega) (by omega)], add_left_inj] at this
  have all (j) : ∀ t < 27 * K, 27 * (K - j) ≤ t → t ≠ 13 → σ t = σ' t := by
    induction j with
    | zero => omega
    | succ j ih =>
      intro t a b c
      by_cases e : t % 27 = 13
      · simpa only [show 27 * (t / 27) + 13 = t by omega] using idle (t / 27) (by omega) (by omega)
      · have := step (t / 27) (by omega) (fun u x y => ih u x (by omega) (by omega)) (if t % 27 < 13 then t % 27 else t % 27 - 1) (by split <;> omega)
        rwa [show 27 * (t / 27) + skip _ = t by unfold skip; split_ifs <;> omega] at this
  intro t ht
  by_cases e : t = 13; swap; exact all K t ht (by omega) e
  rw [cubeSum, cubeSum, sum_skip, sum_skip, sum_congr rfl fun m hm => by
    rw [all K (skip m) (by have := mem_range.1 hm; unfold skip; split <;> omega) (by omega) (by unfold skip; split <;> omega)], add_left_inj] at mu
  exact e ▸ mu
end Readable.Direct.Three
