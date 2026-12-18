-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/CkBox.lean: bounds on binomials for the certificate checker.
-/
import Theory.Cube2.CkBlock

set_option autoImplicit false

namespace Cube2.Ck
open Finset HZ Cube Cube.Ck Cube2

/-! ## Binomials -/

/-- Each term of (k + (n - k))^n is at most the k-th. -/
theorem term_le {n k : ℕ} (hk : k ≤ n) : ∀ j ≤ n, n.choose j * k ^ j * (n - k) ^ (n - j) ≤ n.choose k * k ^ k * (n - k) ^ (n - k) := by
  have hstep : ∀ j, j < n → (n.choose (j + 1) * k ^ (j + 1) * (n - k) ^ (n - (j + 1))) * (j + 1) =
      (n.choose j * k ^ j * (n - k) ^ (n - (j + 1))) * ((n - j) * k) := fun j hj => by
    have e := Nat.choose_succ_right_eq n j
    calc n.choose (j + 1) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) * (j + 1) =
        (n.choose (j + 1) * (j + 1)) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) := by ring
      _ = (n.choose j * (n - j)) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) := by rw [e]
      _ = _ := by rw [pow_succ]; ring
  have hstep' : ∀ j, j < n → (n.choose j * k ^ j * (n - k) ^ (n - j)) * (j + 1) =
      (n.choose j * k ^ j * (n - k) ^ (n - (j + 1))) * ((j + 1) * (n - k)) := fun j hj => by
    rw [show n - j = n - (j + 1) + 1 by omega, pow_succ]
    ring
  have hup : ∀ j, j < k → n.choose j * k ^ j * (n - k) ^ (n - j) ≤ n.choose (j + 1) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) := fun j hj => by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos j)
    rw [hstep j (by omega), hstep' j (by omega)]
    refine Nat.mul_le_mul_left _ ?_
    obtain ⟨b, rfl⟩ : ∃ b, k = j + 1 + b := ⟨k - (j + 1), by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + b + m := ⟨n - (j + 1 + b), by omega⟩
    rw [show j + 1 + b + m - (j + 1 + b) = m by omega, show j + 1 + b + m - j = 1 + b + m by omega]
    calc (j + 1) * m ≤ (j + 1 + b) * (1 + b + m) := Nat.mul_le_mul (by omega) (by omega)
      _ = (1 + b + m) * (j + 1 + b) := Nat.mul_comm _ _
  have hdn : ∀ j, k ≤ j → j < n → n.choose (j + 1) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) ≤ n.choose j * k ^ j * (n - k) ^ (n - j) := fun j hj hn => by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos j)
    rw [hstep j hn, hstep' j hn]
    refine Nat.mul_le_mul_left _ ?_
    obtain ⟨c, rfl⟩ : ∃ c, j = k + c := ⟨j - k, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, n = k + c + 1 + e := ⟨n - (k + c + 1), by omega⟩
    rw [show k + c + 1 + e - (k + c) = 1 + e by omega, show k + c + 1 + e - k = c + 1 + e by omega]
    calc (1 + e) * k = k * (1 + e) := Nat.mul_comm _ _
      _ ≤ (k + c + 1) * (c + 1 + e) := Nat.mul_le_mul (by omega) (by omega)
  have hU : ∀ i j, j + i ≤ k → n.choose j * k ^ j * (n - k) ^ (n - j) ≤ n.choose (j + i) * k ^ (j + i) * (n - k) ^ (n - (j + i)) := by
    intro i
    induction i with
    | zero => intro j _; exact le_rfl
    | succ i ih =>
      intro j hj
      exact (ih j (by omega)).trans (hup (j + i) (by omega))
  have hD : ∀ i, k + i ≤ n → n.choose (k + i) * k ^ (k + i) * (n - k) ^ (n - (k + i)) ≤ n.choose k * k ^ k * (n - k) ^ (n - k) := by
    intro i
    induction i with
    | zero => intro _; exact le_rfl
    | succ i ih =>
      intro hi
      exact (hdn (k + i) (by omega) (by omega)).trans (ih (by omega))
  intro j hj
  rcases Nat.lt_or_ge j k with h | h
  · have := hU (k - j) j (by omega)
    rwa [show j + (k - j) = k by omega] at this
  · have := hD (j - k) (by omega)
    rwa [show k + (j - k) = j by omega] at this

/-- The binomial theorem at k / n: C(n, k) is at least the entropy bound. -/
theorem entropy_nat {n k : ℕ} (hk : k ≤ n) : n ^ n ≤ (n + 1) * (n.choose k * k ^ k * (n - k) ^ (n - k)) := by
  have h := add_pow k (n - k) n
  rw [Nat.add_sub_cancel' hk] at h
  rw [h]
  calc ∑ m ∈ range (n + 1), k ^ m * (n - k) ^ (n - m) * n.choose m ≤ ∑ _m ∈ range (n + 1), n.choose k * k ^ k * (n - k) ^ (n - k) :=
        sum_le_sum fun m hm => by
          have := term_le hk m (by have := mem_range.1 hm; omega)
          calc k ^ m * (n - k) ^ (n - m) * n.choose m = n.choose m * k ^ m * (n - k) ^ (n - m) := by ring
            _ ≤ _ := this
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

/-- Between its ends, σ^s / C(N, s)^g is at most the larger end. -/
theorem ends_le {N g : ℕ} {σ : ℝ} (hσ : 0 < σ) {a b s : ℕ} (hb : b ≤ N) (has : a ≤ s) (hsb : s ≤ b) :
    σ ^ s * (1 / (N.choose s : ℝ)) ^ g ≤ max (σ ^ a * (1 / (N.choose a : ℝ)) ^ g) (σ ^ b * (1 / (N.choose b : ℝ)) ^ g) := by
  set V : ℕ → ℝ := fun k => σ⁻¹ ^ k * (N.choose k : ℝ) ^ g with hV
  have hpos : ∀ k ≤ N, 0 < V k := fun k hk => by
    have : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
    simp only [hV]
    positivity
  have hlc : ∀ k, k + 2 ≤ N → V (k + 2) * V k ≤ V (k + 1) ^ 2 := fun k _ => by
    simp only [hV]
    have h3 : (((N.choose (k + 2) : ℝ) * N.choose k) ^ g) ≤ (((N.choose (k + 1) : ℝ) ^ 2) ^ g) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast choose_logconcave N k) g
    have h4 : (0 : ℝ) ≤ σ⁻¹ ^ (2 * k + 2) := by positivity
    calc σ⁻¹ ^ (k + 2) * (N.choose (k + 2) : ℝ) ^ g * (σ⁻¹ ^ k * (N.choose k : ℝ) ^ g) =
        σ⁻¹ ^ (2 * k + 2) * (((N.choose (k + 2) : ℝ) * N.choose k) ^ g) := by rw [mul_pow]; ring
      _ ≤ σ⁻¹ ^ (2 * k + 2) * (((N.choose (k + 1) : ℝ) ^ 2) ^ g) := mul_le_mul_of_nonneg_left h3 h4
      _ = _ := by ring
  have hW : ∀ k ≤ N, σ ^ k * (1 / (N.choose k : ℝ)) ^ g = (V k)⁻¹ := fun k hk => by
    have hc : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
    simp only [hV]
    rw [mul_inv, one_div, inv_pow, inv_pow, inv_inv]
  have hmin := logconcave_min V N hpos hlc a b hb s has hsb
  rw [hW s (by omega), hW a (by omega), hW b hb]
  have hVs := hpos s (by omega)
  have hVa := hpos a (by omega)
  have hVb := hpos b hb
  rcases min_choice (V a) (V b) with h | h
  · rw [h] at hmin
    exact (inv_anti₀ hVa hmin).trans (le_max_left _ _)
  · rw [h] at hmin
    exact (inv_anti₀ hVb hmin).trans (le_max_right _ _)

end Cube2.Ck
