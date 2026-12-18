-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HzLine.lean: THE LINE LEMMA OVER COSETS. Proved.

THE THEOREM (HZ.line): F a field, H a matrix from places to checks whose kernel has no non-zero word of weight below d, 3 e < d.
If the line U₀ + r U₁ is within e of the line of cosets for more than e + 1 values of r, both ends are, on one set of at most e places.
CREDIT. The line lemma at 3 e < d is Roth and Zémor's, as written out by Diamond and Posen (ePrint 2023/630, Theorem 2.1); here it is over cosets.
LIMITS. Nothing here says that H has such a d: it is a premise of these theorems (Dist), left to their users. Words are whole: no place is missing here.
-/
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HZ
open Finset
open scoped Classical

section
variable {F : Type*} [Field F] {ι κ : Type*} [Fintype ι]
variable {V V' : Type*} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']

/-- The check sums of a word. -/
def sums (H : ι → κ → F) (X : ι → V) : κ → V := fun o => ∑ j, H j o • X j

/-- The number of places where two words differ. -/
noncomputable def ndiff (U X : ι → V) : ℕ := #{j | U j ≠ X j}

/-- U is within e places of the coset of s: of a word whose check sums are s. -/
def Near (H : ι → κ → F) (e : ℕ) (s : κ → V) (U : ι → V) : Prop := ∃ X, sums H X = s ∧ ndiff U X ≤ e

/-- The kernel of H has no non-zero word of weight below d. -/
def Dist (H : ι → κ → F) (d : ℕ) : Prop := ∀ x : ι → F, x ≠ 0 → sums H x = 0 → d ≤ #{j | x j ≠ 0}

/-! ## Plain facts -/

theorem sums_map (H : ι → κ → F) (A : V →ₗ[F] V') (X : ι → V) : sums H (fun j => A (X j)) = fun o => A (sums H X o) := by
  funext o
  simp only [sums, map_sum, map_smul]

theorem sums_add (H : ι → κ → F) (X Y : ι → V) : sums H (X + Y) = sums H X + sums H Y := by
  funext o
  simp only [sums, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem sums_smul (H : ι → κ → F) (r : F) (X : ι → V) : sums H (r • X) = r • sums H X := by
  funext o
  simp only [sums, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem sums_sub (H : ι → κ → F) (X Y : ι → V) : sums H (X - Y) = sums H X - sums H Y := by
  funext o
  simp only [sums, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- Two words of one coset differ in at least d places, or not at all. -/
theorem eq_of_close {H : ι → κ → F} {d : ℕ} (hd : Dist H d) {X Y : ι → V} (hs : sums H X = sums H Y) (hc : #{j | X j ≠ Y j} < d) :
    X = Y := by
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F V, φ (X j - Y j) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact sub_ne_zero.2 hj ((Module.forall_dual_apply_eq_zero_iff F (X j - Y j)).1 hall)
  have h1 : (fun i => φ ((X - Y) i)) ≠ (0 : ι → F) := fun h => hφ (congrFun h j)
  have h2 : sums H (fun i => φ ((X - Y) i)) = 0 := by
    rw [sums_map, sums_sub, hs, sub_self]
    funext o
    exact map_zero φ
  have h3 := hd _ h1 h2
  have h4 : #{i | φ ((X - Y) i) ≠ 0} ≤ #{i | X i ≠ Y i} := by
    refine card_le_card fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    intro h
    exact hi (by rw [Pi.sub_apply, h, sub_self, map_zero])
  omega

theorem ndiff_tri (X U Y : ι → V) : #{j | X j ≠ Y j} ≤ ndiff U X + ndiff U Y := by
  unfold ndiff
  refine (card_le_card fun j hj => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union] at hj ⊢
  by_contra h
  push Not at h
  exact hj (h.1.symm.trans h.2)

/-! ## The line -/

/-- **THE LINE LEMMA.** If the line U₀ + r U₁ is within e of the line of cosets for more than e + 1 values of r, both ends are, on ONE set of at
most e places. -/
theorem line {H : ι → κ → F} {d e : ℕ} (hd : Dist H d) (he : 3 * e < d) (U₀ U₁ : ι → V) (s₀ s₁ : κ → V) (R : Finset F)
    (hR : e + 2 ≤ #R) (hn : ∀ r ∈ R, Near H e (s₀ + r • s₁) (U₀ + r • U₁)) :
    ∃ X₀ X₁ : ι → V, sums H X₀ = s₀ ∧ sums H X₁ = s₁ ∧ #{j | U₀ j ≠ X₀ j ∨ U₁ j ≠ X₁ j} ≤ e := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < #R by omega)
  obtain ⟨Xa, hsa, hda⟩ := hn a ha
  obtain ⟨Xb, hsb, hdb⟩ := hn b hb
  have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  obtain ⟨X₁, hX₁⟩ : ∃ X₁, X₁ = (b - a)⁻¹ • (Xb - Xa) := ⟨_, rfl⟩
  obtain ⟨X₀, hX₀⟩ : ∃ X₀, X₀ = Xa - a • X₁ := ⟨_, rfl⟩
  have hXa : Xa = X₀ + a • X₁ := by rw [hX₀]; abel
  have hXb : Xb = X₀ + b • X₁ := by
    have h : (b - a) • X₁ = Xb - Xa := by rw [hX₁, smul_smul, mul_inv_cancel₀ hba, one_smul]
    rw [sub_smul] at h
    rw [hX₀, show Xa - a • X₁ + b • X₁ = Xa + (b • X₁ - a • X₁) by abel, h]
    abel
  have hs₁ : sums H X₁ = s₁ := by
    rw [hX₁, sums_smul, sums_sub, hsa, hsb, show s₀ + b • s₁ - (s₀ + a • s₁) = (b - a) • s₁ by rw [sub_smul]; abel, smul_smul,
      inv_mul_cancel₀ hba, one_smul]
  have hs₀ : sums H X₀ = s₀ := by
    rw [hX₀, sums_sub, sums_smul, hsa, hs₁]
    abel
  refine ⟨X₀, X₁, hs₀, hs₁, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset ι, T = univ.filter fun j => U₀ j ≠ X₀ j ∨ U₁ j ≠ X₁ j := ⟨_, rfl⟩
  rw [← hT]
  -- the line through the two words, at every coin
  have hsr : ∀ r : F, sums H (X₀ + r • X₁) = s₀ + r • s₁ := fun r => by rw [sums_add, sums_smul, hs₀, hs₁]
  have hT2 : #T ≤ 2 * e := by
    have h : #T ≤ ndiff (U₀ + a • U₁) Xa + ndiff (U₀ + b • U₁) Xb := by
      unfold ndiff
      refine (card_le_card fun j hj => ?_).trans (card_union_le _ _)
      rw [hT] at hj
      simp only [mem_filter, mem_univ, true_and, mem_union] at hj ⊢
      by_contra h
      push Not at h
      obtain ⟨h1, h2⟩ := h
      rw [hXa] at h1
      rw [hXb] at h2
      simp only [Pi.add_apply, Pi.smul_apply] at h1 h2
      have h3 : (b - a) • U₁ j = (b - a) • X₁ j := by
        have : (U₀ j + b • U₁ j) - (U₀ j + a • U₁ j) = (X₀ j + b • X₁ j) - (X₀ j + a • X₁ j) := by rw [h1, h2]
        rw [sub_smul, sub_smul]
        calc b • U₁ j - a • U₁ j = (U₀ j + b • U₁ j) - (U₀ j + a • U₁ j) := by abel
          _ = (X₀ j + b • X₁ j) - (X₀ j + a • X₁ j) := this
          _ = b • X₁ j - a • X₁ j := by abel
      have h4 : U₁ j = X₁ j := smul_right_injective V hba h3
      have h5 : U₀ j = X₀ j := by rw [h4] at h1; exact add_right_cancel h1
      exact hj.elim (fun h => h h5) (fun h => h h4)
    omega
  have hgood : ∀ r ∈ R, ndiff (U₀ + r • U₁) (X₀ + r • X₁) ≤ e := fun r hr => by
    obtain ⟨X, hsX, hdX⟩ := hn r hr
    have hout : ndiff (U₀ + r • U₁) (X₀ + r • X₁) ≤ #T := by
      unfold ndiff
      refine card_le_card fun j hj => ?_
      rw [hT]
      simp only [mem_filter, mem_univ, true_and, Pi.add_apply, Pi.smul_apply] at hj ⊢
      by_contra h
      push Not at h
      exact hj (by rw [h.1, h.2])
    have h := eq_of_close hd (hsX.trans (hsr r).symm) (by have := ndiff_tri X (U₀ + r • U₁) (X₀ + r • X₁); omega)
    rw [← h]
    exact hdX
  -- double counting: the places of T where the line vanishes
  by_contra hbig
  push Not at hbig
  have hcol : ∀ j ∈ T, #{r ∈ R | (U₀ + r • U₁) j = (X₀ + r • X₁) j} ≤ 1 := fun j hj => by
    rw [card_le_one]
    intro r hr r' hr'
    by_contra hne
    rw [hT] at hj
    simp only [mem_filter, mem_univ, true_and, Pi.add_apply, Pi.smul_apply] at hj hr hr'
    have hrr : r - r' ≠ 0 := sub_ne_zero.2 hne
    have h3 : (r - r') • U₁ j = (r - r') • X₁ j := by
      rw [sub_smul, sub_smul]
      calc r • U₁ j - r' • U₁ j = (U₀ j + r • U₁ j) - (U₀ j + r' • U₁ j) := by abel
        _ = (X₀ j + r • X₁ j) - (X₀ j + r' • X₁ j) := by rw [hr.2, hr'.2]
        _ = r • X₁ j - r' • X₁ j := by abel
    have h4 : U₁ j = X₁ j := smul_right_injective V hrr h3
    have h5 : U₀ j = X₀ j := by have := hr.2; rw [h4] at this; exact add_right_cancel this
    exact hj.elim (fun h => h h5) (fun h => h h4)
  have hrow : ∀ r ∈ R, #T ≤ #{j ∈ T | (U₀ + r • U₁) j = (X₀ + r • X₁) j} + e := fun r hr => by
    have h1 := card_filter_add_card_filter_not (s := T) (fun j => (U₀ + r • U₁) j = (X₀ + r • X₁) j)
    have h2 : #{j ∈ T | ¬ (U₀ + r • U₁) j = (X₀ + r • X₁) j} ≤ ndiff (U₀ + r • U₁) (X₀ + r • X₁) :=
      card_le_card fun j hj => by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        exact hj.2
    have h3 := hgood r hr
    omega
  have hdouble : ∑ r ∈ R, #{j ∈ T | (U₀ + r • U₁) j = (X₀ + r • X₁) j} = ∑ j ∈ T, #{r ∈ R | (U₀ + r • U₁) j = (X₀ + r • X₁) j} :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
  have hle : ∑ j ∈ T, #{r ∈ R | (U₀ + r • U₁) j = (X₀ + r • X₁) j} ≤ #T := by
    calc _ ≤ ∑ _j ∈ T, 1 := sum_le_sum hcol
      _ = #T := by simp
  have hge : #R * (#T - e) ≤ ∑ r ∈ R, #{j ∈ T | (U₀ + r • U₁) j = (X₀ + r • X₁) j} := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun r hr => by have := hrow r hr; omega
  obtain ⟨t, ht⟩ : ∃ t, #T = e + 1 + t := ⟨#T - (e + 1), by omega⟩
  have h1 : (e + 2) * (t + 1) ≤ #R * (#T - e) := Nat.mul_le_mul hR (by omega)
  have h2 : (e + 2) * (t + 1) ≤ e + 1 + t := by omega
  nlinarith

end

end HZ
