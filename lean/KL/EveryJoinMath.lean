-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryJoinMath.lean: what the words of the segments and of the row force, on numbers. -/
import KL.EveryWeights
namespace KL.Every
open Finset Spec Ints Ten
variable {A : Soft} {J : Join} {n t : ℕ} {s v : ℕ → ℤ} {T : ℤ} {b r : ℕ → ℤ}

theorem upTo_own (hn : 0 < n) : upTo n t (t / n) = t % n := by have := Nat.div_add_mod t n; have := Nat.mod_lt t hn; unfold upTo; omega
/-- A level with no key above it and one within an octave. -/
theorem drop_eq {j d : ℕ} (top' : largest s t = T) (ge : ∀ k ≤ upTo n t j, 0 ≤ T - d * A.octave - s (n * j + k)) (near : ∃ k ≤ upTo n t j, T - d * A.octave - s (n * j + k) ≤ A.octave)
    (hit : ∀ k ≤ upTo n t j, T - d * A.octave - s (n * j + k) = 0 → d = 0) : drop A n t s j = d := by
  have p := octave_pos A
  obtain ⟨k, hk, y⟩ := near
  have f := first_is (s <| n * j + ·) (upTo n t j); have z' := f.2.1 k hk; have g := ge _ f.1; have h := hit _ f.1
  rw [drop, top', top]; simp only [largest] at z' ⊢
  generalize s (n * j + Ints.first (s <| n * j + ·) (upTo n t j)) = x at *
  by_cases c : T - d * A.octave - x = 0
  · have u := h c; rw [u] at c ⊢; rw [show T - x - 1 = -1 by simp at c; omega]
    exact Int.toNat_eq_zero.2 (Int.ediv_neg_of_neg_of_pos (by omega) p).le
  · rw [(floor_eq (q := d) (r := T - d * A.octave - x - 1) (by ring) (by omega) (by omega)).1]; rfl

/-- The words of a segment: a hot plane for each weight, dead, and what lies past them. -/
theorem words_level {w o : ℕ} (hn : n = J.weights.length) (h : Bits b w) (hw : n + 1 + o ≤ w) (ok : 0 < n ∧ n ≤ 32 ∧ o ≤ 60) (z3 : prime ∣ spell b (n + 1) o * (1 - b n)) (z4 : prime ∣ ∑ i ∈ range (n + 1), b i - 1) :
    ∃ d : ℕ, d < 2 ^ o + 64 ∧ ∑ i ∈ range (n + 1), i * b i + spell b (n + 1) o = d ∧ ∑ i ∈ range n, J.weight i * b i = J.weight d ∧ (b 0 = 1 → d = 0) := by
  have h3 := h.spell (n + 1) o; have := two_pow_le ok.2.2
  have hot : Bits b (n + 1) := fun k m => h k (by omega)
  have := hot.sum; have dead := h n (by omega)
  obtain ⟨j, hj, u⟩ := hot.one_hot (by have := zero_of_le z4 (by omega) (by omega); omega)
  have z3 := never (A := 2 ^ 60) (B := 1) z3 (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  have k (g : ℕ → ℤ) : ∑ i ∈ range (n + 1), g i * b i = g j := by simp only [mul_comm (g _)]; exact sum_hot hj u g
  have k' := k J.weight; have l := u n (by omega); have l0 := u 0 (by omega)
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le h3.1
  have : x < 2 ^ o := by rw [hx] at h3; exact_mod_cast h3.2
  rw [sum_range_succ, l] at k'
  refine ⟨j + x, by omega, by rw [k fun i => i, hx]; push_cast; ring, ?_, by split_ifs at l l0 <;> omega⟩
  by_cases c : n = j
  · subst c; rw [Join.weight, List.getD_eq_default _ _ (by omega)]; simpa using k'
  · rw [if_neg c] at l k'; rw [show x = 0 by omega]; simpa using k'
/-- M keys lie at the level and P within an octave. -/
theorem words_count {w f κ : ℕ} {M P : ℤ} (h : Bits b w) (hw : f + κ + (κ - 1) ≤ w) (ok : 0 < κ ∧ κ ≤ 20) (hM : 0 ≤ M ∧ M < 2 ^ κ) (hP : 0 ≤ P ∧ P < 2 ^ κ)
    (z1 : prime ∣ 2 ^ κ * M + P - (2 ^ κ * spell b f κ + 1 + spell b (f + κ) (κ - 1))) (z2 : prime ∣ spell b f κ * (1 - b 0)) : spell b f κ = M ∧ P ≠ 0 ∧ (M ≠ 0 → b 0 = 1) := by
  have h1 := h.spell f κ; have h2 := h.spell (f + κ) (κ - 1); have p := two_pow_le ok.2; have b0 := h 0 (by omega)
  have : (2 : ℤ) ^ κ = 2 ^ (κ - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel ok.1]
  have p := (abs_of_pos (two_pow_pos κ)).trans_le p
  have := abs_le.1 (abs_mul_le p (y := M) (B := 2 ^ 20) (by rw [abs_le]; omega)); have := abs_le.1 (abs_mul_le p (y := spell b f κ) (B := 2 ^ 20) (by rw [abs_le]; omega))
  have z1 := zero_of_le z1 (by omega) (by omega)
  have := floor_eq (x := 2 ^ κ * M + P) (q := M) (by ring) hP.1 hP.2
  have := floor_eq (x := 2 ^ κ * M + P) (q := spell b f κ) (r := 1 + spell b (f + κ) (κ - 1)) (d := 2 ^ κ) (by linarith) (by omega) (by omega)
  have z2 := never (A := 2 ^ 20) (B := 1) z2 (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  omega
theorem sum_flags (p : ℕ → Prop) [DecidablePred p] (l : ℕ) : 0 ≤ ∑ r ∈ range l, (if p r then (1 : ℤ) else 0) ∧ ∑ r ∈ range l, (if p r then (1 : ℤ) else 0) ≤ l := Bits.sum fun _ _ => by split_ifs <;> simp
theorem joined_small (hn : 0 < n ∧ n ≤ 2 ^ 13 ∧ t / n < 256) (g : ∀ e, 0 ≤ J.weight e ∧ J.weight e ≤ 2 ^ 22) (h : ∀ j ≤ t / n, ∀ k ≤ upTo n t j, 0 ≤ A.weight (level A n t s j - s (n * j + k)) ∧ A.weight (level A n t s j - s (n * j + k)) ≤ 2 ^ 32) (hv : ∀ k ≤ t, |v k| ≤ 2 ^ 15) :
    (0 ≤ joined A J n t s (fun _ => 1) ∧ joined A J n t s (fun _ => 1) ≤ 2 ^ 75) ∧ |joined A J n t s v| ≤ joined A J n t s (fun _ => 1) * 2 ^ 15 := by
  replace g (j) := g (drop A n t s j)
  have le {j l} (m : j ∈ range (l + 1)) := Nat.lt_succ_iff.1 (mem_range.1 m)
  refine ⟨⟨sum_nonneg fun j m => mul_nonneg (g j).1 (sum_nonneg fun k y => by rw [mul_one]; exact (h j (le m) k (le y)).1), (le_abs_self _).trans ((abs_sum_le (A := 2 ^ 22 * 2 ^ 45) fun j m => ?_).trans (by omega))⟩, ?_⟩
  · have := g j; have u := ((upTo_is hn.1 (Nat.le_of_lt_succ m)).1 le_rfl).1
    exact abs_mul_le (by rw [abs_le]; omega) ((abs_sum_le (A := 2 ^ 32) fun k y => by have := h j (by omega) k (by omega); rw [mul_one, abs_le]; omega).trans (by omega))
  · simp only [joined, part, sum_mul, mul_assoc, one_mul]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j m => abs_mul_le (abs_of_nonneg (g j).1).le ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun k y =>
      abs_mul_le (abs_of_nonneg (h j (le m) k (le y)).1).le (hv _ ((upTo_is hn.1 (le m)).1 (le y)).2))))

/-- From the row's sums to o. -/
theorem averaged {w first m rest shift : ℕ} {total mix σ o ν : ℤ} (h : Bits b w) (hw : first + m + rest + rest ≤ w) (hr : Bits r shift) (hn : m ≤ 40 ∧ rest ≤ 80 ∧ shift ≤ 100) (hν : ν = 0 ∨ ν = 1)
    (ht : |total| ≤ 2 ^ 100) (hm : |mix| ≤ 2 ^ 80 ∨ |mix| ≤ total * 2 ^ 15) (hσ : |σ| ≤ 2 ^ 100) (ho : |o| ≤ 2 ^ 15) (y2 : prime ∣ 2 * total - (spell b (first + m) rest + spell b (first + m + rest) rest + 1))
    (y3 : prime ∣ (2 * spell b first m - ν) * (spell b (first + m) rest + spell b (first + m + rest) rest + 1) + 2 * spell b (first + m) rest - 4 * σ)
    (z : prime ∣ spell b first m * mix + 2 ^ (shift - 1) - spell r 0 shift - 2 ^ shift * o) : o = round ((2 * σ + ν * total) / (2 * total) * mix) shift := by
  have := h.spell first m; have := h.spell (first + m) rest; have := h.spell (first + m + rest) rest; have := hr.spell 0 shift
  have := two_pow_le hn.1; have := two_pow_le hn.2.1; have p := two_pow_le hn.2.2; have := two_pow_le (Nat.sub_le shift 1); have := two_pow_pos (shift - 1)
  generalize spell b first m = M at *
  have := abs_le.1 (abs_mul_le ((abs_of_pos (two_pow_pos _)).trans_le p) ho)
  rw [abs_le] at ht hσ
  have y2 := zero_of_le y2 (by omega) (by omega)
  rw [← sub_eq_zero.1 y2] at y3
  have := abs_le.1 (abs_mul_le (x := 2 * M - ν) (y := 2 * total) (A := 2 ^ 41) (B := 2 ^ 82) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
  have y3 := zero_of_le y3 (by omega) (by omega)
  have : |M * mix| ≤ 2 ^ 120 := hm.elim (fun u => (abs_mul_le (A := 2 ^ 40) (by rw [abs_le]; omega) u).trans (by norm_num)) fun u => (abs_mul_le (abs_of_nonneg (by omega)).le u).trans (by
    rw [← mul_assoc]; have : M * total ≤ 2 ^ 101 := by rcases hν with rfl | rfl <;> linarith
    omega)
  rw [abs_le] at this
  rw [(floor_eq (q := M) (r := spell b (first + m) rest) (by linarith) (by omega) (by omega)).1]
  exact round_eq hr (sub_eq_zero.1 (zero_of_le z (by omega) (by omega))).symm
/-- A factor 2^E on the total and on the product falls out. -/
theorem finer_out {σ ν total mix : ℤ} {k E : ℕ} (hk : 0 < k) : round ((2 * (σ * 2 ^ E) + ν * (2 ^ E * total)) / (2 * (2 ^ E * total)) * (2 ^ E * mix)) (k + E) = round ((2 * σ + ν * total) / (2 * total) * mix) k := by
  have p := two_pow_pos E
  rw [show 2 * (σ * 2 ^ E) + ν * (2 ^ E * total) = 2 ^ E * (2 * σ + ν * total) by ring, show 2 * (2 ^ E * total) = 2 ^ E * (2 * total) by ring, Int.mul_ediv_mul_of_pos _ _ p, Ints.round, Ints.round,
    show k + E - 1 = E + (k - 1) by omega, add_comm k, pow_add, pow_add, mul_left_comm, ← mul_add, Int.mul_ediv_mul_of_pos _ _ p]
end KL.Every
