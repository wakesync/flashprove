-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/RS/Count.lean: the library's count for lines at the wider radius, bounded from the sizes.
With agreement a at least (1 + 1 / c) sqrt (k n) the theorem's m is at most c.
-/
import Cb.Gen.CodeListRS
namespace HashCore.RS

theorem bchksM_le {n k e c : ℕ} (hk : 0 < k) (hkn : k ≤ n) (he : e ≤ n) (hc : 3 ≤ c)
    (hA : (c + 1) ^ 2 * k * n ≤ c ^ 2 * (n - e) ^ 2) : Cb.bchksM n k e ≤ c := by
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hcR : (3 : ℝ) ≤ c := by exact_mod_cast hc
  set s := Real.sqrt ((k : ℝ) / n) with hs
  have hs2 : s ^ 2 = (k : ℝ) / n := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  set γ := (e : ℝ) / n with hγ
  have hγ1 : γ ≤ 1 := by
    rw [hγ, div_le_one hnR]; exact_mod_cast he
  have e1 : (((n - e : ℕ) : ℝ)) = n * (1 - γ) := by
    rw [Nat.cast_sub he, hγ]; field_simp
  have hA' : (((c : ℝ) + 1)) ^ 2 * k * n ≤ (c : ℝ) ^ 2 * (n * (1 - γ)) ^ 2 := by
    rw [← e1]; exact_mod_cast hA
  have h0 : 0 ≤ (c : ℝ) * (1 - γ) := mul_nonneg (by linarith) (by linarith)
  have h1 : ((c : ℝ) + 1) * s ≤ c * (1 - γ) := by
    by_contra h
    push Not at h
    have h2 := pow_lt_pow_left₀ h h0 two_ne_zero
    rw [mul_pow, mul_pow, hs2] at h2
    have e2 : ((c : ℝ) + 1) ^ 2 * k * n = (((c : ℝ) + 1) ^ 2 * ((k : ℝ) / n)) * n ^ 2 := by
      field_simp
    have e3 : (c : ℝ) ^ 2 * (n * (1 - γ)) ^ 2 = ((c : ℝ) ^ 2 * (1 - γ) ^ 2) * n ^ 2 := by ring
    rw [e2, e3] at hA'
    exact absurd (le_of_mul_le_mul_right hA' (by positivity)) (not_le.2 h2)
  have hc0 : (0 : ℝ) < c := by linarith
  have hs1 : s ≤ c * (1 - s - γ) := by nlinarith
  have hd : 0 < 1 - s - γ := by
    by_contra h
    push Not at h
    nlinarith
  have hr : s / (1 - s - γ) ≤ c := (div_le_iff₀ hd).2 hs1
  unfold Cb.bchksM
  refine max_le ?_ hcR
  have : ⌈s / (1 - s - γ)⌉ ≤ (c : ℤ) := Int.ceil_le.2 (by simpa using hr)
  exact_mod_cast this

end HashCore.RS
