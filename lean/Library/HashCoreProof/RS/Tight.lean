-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. ArkLib (Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part.
HashCoreProof/RS/Tight.lean: the tighter count of bad challenges below the Johnson radius.
ArkLib's theorem on lines counts johnsonExceptionCount; FlashProve 0.16.0 relaxes it to Cb.bchksBound‡, about
(2/3) (c + 1/2)^5 n / ρ^1.5 at agreement (1 + 1/c) sqrt (k n). ArkLib also proves the closed bound (8/3) n t^3 / ρ with
t = max (ceil (c / 2)) 3 + 1/2 (johnsonExceptionCount_lt_closed). This file carries that bound to the library's events:
  lines_tight, rows_tightAt   Cb.BCHKS46 and Cb.BCHKS46RowsAt word for word, with tightBound in the place of bchksBound
  tightBound_le               tightBound n k e ≤ B from (2 m + 1)^3 n^2 ≤ 3 B k, where c ≤ 2 m and 3 ≤ m
The proof of lines_tight takes the steps of Cb.Bridge.lineFact‡ and Cb.Bridge.bchks46_of_lineFact‡, so what the head of
Cb/Bridge/CodeListRSFromLines.lean says on likeness to files of ArkLib holds here too.
-/
import Cb.Bridge.CodeListRSFromLines
import ThirdParty.ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement
import Cb.Gen.CodeListRSAtProofs
import HashCoreProof.RS.Count

set_option autoImplicit false

namespace HashCore.RS
open Prob Polynomial ReedSolomon ReedSolomon.HiddenDerivative Cb Cb.Bridge

/-- The multiplicity of the tighter count at radius e / n: max (ceil (sqrt ρ / (2 η))) 3, with ρ = k / n and
η = 1 - sqrt ρ - e / n. -/
noncomputable def tightM (n k e : ℕ) : ℕ :=
  max ⌈Real.sqrt ((k : ℝ) / n) / (2 * (1 - Real.sqrt ((k : ℝ) / n) - (e : ℝ) / n))⌉₊ 3

/-- The tighter count: (8/3) n (m + 1/2)^3 / ρ. -/
noncomputable def tightBound (n k e : ℕ) : ℝ :=
  (8 / 3 : ℝ) * n * ((tightM n k e : ℝ) + 1 / 2) ^ 3 / ((k : ℝ) / n)

/-- **Two words.** The statement Cb.BCHKS46 with tightBound in the place of bchksBound. -/
theorem lines_tight (K : Type) [Field K] [Finite K] (n k e : ℕ) (x : Fin n → K) (hx : Function.Injective x)
    (hk : 0 < k) (he : 0 < e) (hJ : n * k < (n - e) ^ 2) (u₀ u₁ : Fin n → K) :
    (cnt (fun z : K => ∃ A : Finset (Fin n), n ≤ A.card + e ∧ OnRS x k (fun j => u₀ j + z * u₁ j) A ∧
      ¬ (OnRS x k u₀ A ∧ OnRS x k u₁ A)) : ℝ) ≤ tightBound n k e := by
  classical
  obtain ⟨hen, hkn, -⟩ := side he hJ
  have heta := eta_pos hen hJ
  obtain ⟨excl, exclCard, outside⟩ := exists_johnson_line_exactCorrelatedPair
    (F := K) (n := n) (D := k) (A := n - e) (eta := etaOf n k e) ⟨x, hx⟩ u₀ u₁ hk hkn heta
    (threshold hen) (Nat.sub_le _ _)
  have hcl : johnsonExceptionCount n k (n - e) (etaOf n k e) < tightBound n k e :=
    johnsonExceptionCount_lt_closed hk hkn heta (threshold hen)
  refine le_trans ?_ (exclCard.trans hcl.le)
  refine Nat.cast_le.2 (cnt_le_card_of_mem _ excl ?_)
  rintro z ⟨S, hS, ⟨p, hpdeg, hp⟩, hnot⟩
  by_contra hz
  have sSub : S ⊆ polynomialAgreementSet (⟨x, hx⟩ : Fin n ↪ K) (fun i => u₀ i + z * u₁ i) p := by
    intro j jS
    rw [mem_polynomialAgreementSet]
    exact (hp j jS).symm
  obtain ⟨⟨p₀, p₁⟩, deg₀, deg₁, -, sets⟩ := outside z hz p (by simpa using hpdeg)
    (le_trans (by omega) (Finset.card_le_card sSub))
  have both : ∀ j ∈ S, p₀.eval (x j) = u₀ j ∧ p₁.eval (x j) = u₁ j := fun j jS => by
    have jBoth : j ∈ commonPolynomialAgreementSet (⟨x, hx⟩ : Fin n ↪ K) u₀ u₁ p₀ p₁ := by
      rw [← sets, mem_polynomialAgreementSet]
      exact (hp j jS).symm
    exact (mem_commonPolynomialAgreementSet _ _ _ _ _ _).1 jBoth
  exact hnot ⟨⟨p₀, deg₀, fun j hj => (both j hj).1.symm⟩, ⟨p₁, deg₁, fun j hj => (both j hj).2.symm⟩⟩

/-- **Tables: one set of places for all rows.** The statement Cb.BCHKS46RowsAt F E with tightBound in the place of
bchksBound. -/
theorem rows_tightAt (F E : Type) [Field F] [Field E] [Finite E] [Algebra F E] (n k e : ℕ) (x : Fin n → F)
    (hx : Function.Injective x) (hk : 0 < k) (he : 0 < e) (hJ : n * k < (n - e) ^ 2)
    (R : Type) [Finite R] (u₀ u₁ : R → Fin n → E) :
    (cnt (fun z : E => ∃ A : Finset (Fin n), n ≤ A.card + e ∧
      (∀ a, OnRS (fun j => algebraMap F E (x j)) k (fun j => u₀ a j + z * u₁ a j) A) ∧
      ¬ ((∀ a, OnRS (fun j => algebraMap F E (x j)) k (u₀ a) A) ∧
        ∀ a, OnRS (fun j => algebraMap F E (x j)) k (u₁ a) A)) : ℝ) ≤ tightBound n k e := by
  cases nonempty_fintype R
  obtain ⟨w, hw⟩ := rows_free_abs E R (Fin n → E) (Finset (Fin n)) (fun A => n ≤ A.card + e)
    (onRSSub (fun j => algebraMap F E (x j)) k) u₀ u₁
  refine le_trans (Nat.cast_le.mpr (cnt_mono fun z hz => ?_))
    (lines_tight E n k e (fun j => algebraMap F E (x j)) ((algebraMap F E).injective.comp hx) hk he hJ
      (∑ a, w a • u₀ a) (∑ a, w a • u₁ a))
  obtain ⟨A, hA, h1, h2⟩ := hz
  obtain ⟨A', hA', h3, h4⟩ := hw z ⟨A, hA, h1, h2⟩
  exact ⟨A', hA', h3, h4⟩

/-! ## The count from the sizes -/

/-- At agreement (1 + 1/c) sqrt (k n) or more, the multiplicity is at most any m with c ≤ 2 m and 3 ≤ m. -/
theorem tightM_le {n k e c m : ℕ} (hk : 0 < k) (hkn : k ≤ n) (he : e ≤ n) (hc : 3 ≤ c) (hcm : c ≤ 2 * m)
    (hm : 3 ≤ m) (hA : (c + 1) ^ 2 * k * n ≤ c ^ 2 * (n - e) ^ 2) : tightM n k e ≤ m := by
  have hM := bchksM_le hk hkn he hc hA
  unfold Cb.bchksM at hM
  have h1 := (Int.le_ceil _).trans ((le_max_left _ _).trans hM)
  have hcm' : (c : ℝ) ≤ 2 * m := by exact_mod_cast hcm
  unfold tightM
  refine max_le (Nat.ceil_le.2 ?_) hm
  rw [mul_comm (2 : ℝ), ← div_div]
  linarith

theorem tightBound_le {n k e c m : ℕ} {B : ℝ} (hk : 0 < k) (hkn : k ≤ n) (he : e ≤ n) (hc : 3 ≤ c)
    (hcm : c ≤ 2 * m) (hm : 3 ≤ m) (hA : (c + 1) ^ 2 * k * n ≤ c ^ 2 * (n - e) ^ 2)
    (hB : (2 * (m : ℝ) + 1) ^ 3 * (n : ℝ) ^ 2 ≤ 3 * B * k) : tightBound n k e ≤ B := by
  have hM : (tightM n k e : ℝ) ≤ m := by exact_mod_cast tightM_le hk hkn he hc hcm hm hA
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h3 : ((tightM n k e : ℝ) + 1 / 2) ^ 3 ≤ ((m : ℝ) + 1 / 2) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  unfold tightBound
  rw [div_le_iff₀ (by positivity), ← mul_div_assoc, le_div_iff₀ hnR]
  calc (8 / 3 : ℝ) * n * ((tightM n k e : ℝ) + 1 / 2) ^ 3 * n
      ≤ (8 / 3 : ℝ) * n * ((m : ℝ) + 1 / 2) ^ 3 * n := by gcongr
    _ = (2 * (m : ℝ) + 1) ^ 3 * (n : ℝ) ^ 2 / 3 := by ring
    _ ≤ B * k := by linarith

end HashCore.RS
