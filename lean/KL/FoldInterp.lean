-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FoldInterp.lean: a polynomial that vanishes to order r at given points. -/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.GR
open Finset MvPolynomial

variable {F : Type*} [Field F] {s : ℕ}
/-- Q(X + p). Variable 0 is X, the others are Y1 .. Ys. -/
def shift (p : Fin (s + 1) → F) : MvPolynomial (Fin (s + 1)) F →ₐ[F] MvPolynomial (Fin (s + 1)) F := aeval fun i => X i + C (p i)
/-- Q has a zero of multiplicity at least r at p. -/
def MZero (r : ℕ) (p : Fin (s + 1) → F) (Q : MvPolynomial (Fin (s + 1)) F) : Prop := ∀ e : Fin (s + 1) →₀ ℕ, ∑ i, e i < r → coeff e (shift p Q) = 0

/-- The monomials with Y-degree d, d k ≤ D, and X-degree at most D - d k. -/
def mset (s k D : ℕ) : Finset (Fin (s + 1) →₀ ℕ) :=
  (range (D / k + 1)).biUnion fun d => ((range (D - d * k + 1)) ×ˢ (univ.erase (0 : Fin (s + 1))).finsuppAntidiag d).image fun x => Finsupp.single 0 x.1 + x.2
theorem anti_zero {d : ℕ} {b : Fin (s + 1) →₀ ℕ} (hb : b ∈ (univ.erase (0 : Fin (s + 1))).finsuppAntidiag d) : b 0 = 0 := by
  rw [mem_finsuppAntidiag] at hb
  by_contra h
  exact absurd (hb.2 (Finsupp.mem_support_iff.2 h)) (by simp)
theorem anti_sum {d : ℕ} {b : Fin (s + 1) →₀ ℕ} (hb : b ∈ (univ.erase (0 : Fin (s + 1))).finsuppAntidiag d) : ∑ i ∈ univ.erase (0 : Fin (s + 1)), b i = d :=
  (mem_finsuppAntidiag.1 hb).1
theorem mset_deg {k D : ℕ} {e : Fin (s + 1) →₀ ℕ} (h : e ∈ mset s k D) : e 0 + k * (∑ i ∈ univ.erase (0 : Fin (s + 1)), e i) ≤ D ∧ (∑ i ∈ univ.erase (0 : Fin (s + 1)), e i) ≤ D / k := by
  simp only [mset, mem_biUnion, mem_image, mem_product, mem_range] at h
  obtain ⟨d, hd, ⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := h
  have h0 := anti_zero hb
  have h1 : ∑ i ∈ univ.erase (0 : Fin (s + 1)), (Finsupp.single 0 a + b : Fin (s + 1) →₀ ℕ) i = d := by
    rw [← anti_sum hb]
    refine sum_congr rfl fun i hi => ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi), zero_add]
  have h2 : (Finsupp.single 0 a + b : Fin (s + 1) →₀ ℕ) 0 = a := by rw [Finsupp.add_apply, Finsupp.single_eq_same, h0, add_zero]
  simp only at ha
  rw [h1, h2]
  have : d * k ≤ D := (Nat.mul_le_mul_right k (Nat.lt_succ_iff.1 hd)).trans (Nat.div_mul_le_self D k)
  have hc := mul_comm k d
  exact ⟨by omega, by omega⟩
theorem card_mset (hs : 1 ≤ s) (k D : ℕ) : #(mset s k D) = ∑ d ∈ range (D / k + 1), (d + (s - 1)).choose (s - 1) * (D - d * k + 1) := by
  rw [mset, card_biUnion]
  · refine sum_congr rfl fun d _ => ?_
    rw [card_image_of_injOn, card_product, card_range, card_finsuppAntidiag_nat_eq_choose, card_erase_of_mem (mem_univ _), card_fin, mul_comm]
    · congr 1
      rw [show s + 1 - 1 + d - 1 = d + (s - 1) by omega, ← Nat.choose_symm_add]
    · rintro ⟨a, b⟩ h1 ⟨a', b'⟩ h2 e
      simp only [coe_product, Set.mem_prod, mem_coe] at h1 h2 e
      have e0 := DFunLike.congr_fun e 0
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, anti_zero h1.2, anti_zero h2.2, add_zero] at e0
      subst e0
      rw [add_right_inj] at e
      rw [e]
  · intro d _ d' _ hne
    rw [Function.onFun, disjoint_left]
    rintro e h1 h2
    simp only [mem_image, mem_product] at h1 h2
    obtain ⟨⟨a, b⟩, ⟨_, hb⟩, rfl⟩ := h1
    obtain ⟨⟨a', b'⟩, ⟨_, hb'⟩, e⟩ := h2
    refine hne ?_
    rw [← anti_sum hb, ← anti_sum hb']
    refine sum_congr rfl fun i hi => ?_
    have := DFunLike.congr_fun e i
    simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi)] using this.symm

/-- The exponents of total degree below r. -/
def lset (s r : ℕ) : Finset (Fin (s + 1) →₀ ℕ) := (range r).biUnion fun d => (univ : Finset (Fin (s + 1))).finsuppAntidiag d
theorem mem_lset {r : ℕ} {e : Fin (s + 1) →₀ ℕ} (h : ∑ i, e i < r) : e ∈ lset s r :=
  mem_biUnion.2 ⟨_, mem_range.2 h, mem_finsuppAntidiag.2 ⟨rfl, subset_univ _⟩⟩
theorem card_lset (s r : ℕ) : #(lset s r) ≤ (r + s).choose (s + 1) := by
  refine card_biUnion_le.trans (le_of_eq ?_)
  simp only [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, show s + 1 + r - 1 = r + s by omega, show r + 1 + s = r + s + 1 by ring, Nat.choose_succ_succ' (r + s) s, ← Nat.choose_symm_add (a := r) (b := s)]
    ring

/-- **Interpolation.** -/
theorem exists_interp (P : Finset (Fin (s + 1) → F)) (M : Finset (Fin (s + 1) →₀ ℕ)) (r : ℕ) (h : #P * (r + s).choose (s + 1) < #M) :
    ∃ Q : MvPolynomial (Fin (s + 1)) F, Q ≠ 0 ∧ Q.support ⊆ M ∧ ∀ p ∈ P, MZero r p Q := by
  classical
  let A : (M → F) →ₗ[F] MvPolynomial (Fin (s + 1)) F := ∑ m : M, (monomial (R := F) m.1).comp (LinearMap.proj m)
  let Φ : (M → F) →ₗ[F] (P × lset s r → F) := LinearMap.pi fun x => (lcoeff F x.2.1).comp ((shift x.1.1).toLinearMap.comp A)
  have hlt : Module.finrank F (P × lset s r → F) < Module.finrank F (M → F) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    exact (Nat.mul_le_mul_left _ (card_lset s r)).trans_lt h
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hlt)
  have hA : A c = ∑ m : M, monomial m.1 (c m) := by simp [A]
  have hco : ∀ m : M, coeff m.1 (A c) = c m := fun m => by
    rw [hA, coeff_sum, sum_eq_single m]
    · rw [coeff_monomial, if_pos rfl]
    · intro b _ hb; rw [coeff_monomial, if_neg fun e => hb (Subtype.ext e)]
    · intro hn; exact absurd (mem_univ m) hn
  refine ⟨A c, fun e => hc0 (funext fun m => ?_), ?_, fun p hp e he => ?_⟩
  · rw [← hco m, e, coeff_zero]; rfl
  · intro e he
    by_contra hn
    refine (mem_support_iff.1 he) ?_
    rw [hA, coeff_sum]
    exact sum_eq_zero fun m _ => by rw [coeff_monomial, if_neg (show ¬ m.1 = e from fun e' => hn (e' ▸ m.2))]
  · have := congrFun (LinearMap.mem_ker.1 hc) (⟨⟨p, hp⟩, ⟨e, mem_lset he⟩⟩ : P × lset s r)
    simpa [Φ] using this
end KL.GR
