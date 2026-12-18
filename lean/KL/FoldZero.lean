-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FoldZero.lean: many zeros make the polynomial vanish on a curve. -/
import KL.FoldInterp
import Mathlib.Algebra.Polynomial.Roots
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.GR
open Finset

variable {F : Type*} [Field F] {s : ℕ}
open Polynomial in
/-- A zero of multiplicity r at the curve's point over z is a zero of order r at z. -/
theorem dvd_curve {r : ℕ} {z : F} {g : Fin (s + 1) → F[X]} {Q : MvPolynomial (Fin (s + 1)) F} (h : MZero r (fun i => (g i).eval z) Q) :
    (X - C z) ^ r ∣ MvPolynomial.aeval g Q := by
  have hd : ∀ i, (X - C z) ∣ g i - C ((g i).eval z) := fun i => by
    rw [dvd_iff_isRoot]; simp
  have e : MvPolynomial.aeval g Q = MvPolynomial.aeval (fun i => g i - C ((g i).eval z)) (shift (fun i => (g i).eval z) Q) := by
    rw [shift, ← AlgHom.comp_apply]
    congr 1
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply, map_add, MvPolynomial.aeval_C, algebraMap_eq, sub_add_cancel]
  rw [e, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine dvd_sum fun m hm => Dvd.dvd.mul_left ?_ _
  have hr : r ≤ ∑ i, m i := by
    by_contra hc
    exact MvPolynomial.mem_support_iff.1 hm (h m (by omega))
  refine (pow_dvd_pow _ hr).trans ?_
  rw [← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow_of_dvd (hd i) _

open Polynomial in
/-- The curve's degree. -/
theorem curve_deg {k D : ℕ} {g : Fin (s + 1) → F[X]} {Q : MvPolynomial (Fin (s + 1)) F} (hQ : Q.support ⊆ mset s k D)
    (h0 : (g 0).natDegree ≤ 1) (hg : ∀ i, i ≠ 0 → (g i).natDegree ≤ k) : (MvPolynomial.aeval g Q).natDegree ≤ D := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [algebraMap_eq]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans (le_trans ?_ (mset_deg (hQ hm)).1))
  rw [← add_sum_erase univ _ (mem_univ (0 : Fin (s + 1))), mul_sum]
  refine add_le_add ((natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (m 0) h0)) (sum_le_sum fun i hi => ?_)
  refine (natDegree_pow_le).trans ?_
  rw [mul_comm k]
  exact Nat.mul_le_mul_left _ (hg i (ne_of_mem_erase hi))

open Polynomial in
/-- **Many zeros of multiplicity r: 0 on the curve.** -/
theorem curve_zero {k D r : ℕ} {g : Fin (s + 1) → F[X]} {Q : MvPolynomial (Fin (s + 1)) F} (hQ : Q.support ⊆ mset s k D)
    (h0 : (g 0).natDegree ≤ 1) (hg : ∀ i, i ≠ 0 → (g i).natDegree ≤ k) (Z : Finset F)
    (hZ : ∀ z ∈ Z, MZero r (fun i => (g i).eval z) Q) (hD : D < r * #Z) : MvPolynomial.aeval g Q = 0 := by
  classical
  by_contra hne
  have hdvd : ∏ z ∈ Z, (X - C z) ^ r ∣ MvPolynomial.aeval g Q :=
    prod_dvd_of_coprime (fun a _ b _ hab => ((pairwise_coprime_X_sub_C Function.injective_id) hab).pow) fun z hz => dvd_curve (hZ z hz)
  have h1 := natDegree_le_of_dvd hdvd hne
  rw [natDegree_prod_of_monic _ _ fun z _ => (monic_X_sub_C z).pow r] at h1
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, smul_eq_mul] at h1
  have := curve_deg hQ h0 hg
  rw [mul_comm] at hD
  omega
end KL.GR
