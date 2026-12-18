-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RegimeCodes.lean: the coding theorems in the words of Face/RegimeBounds, from HashCoreProof/RS/Tight (ArkLib's count) and RS/List.
-/
import Face.RegimeBounds
import HashCoreProof.RS.Points
import HashCoreProof.Base.Chance
import HashCoreProof.RS.List
import HashCore.Oracle
import HashCore.HashPts
import HashCoreProof.RS.Tight
import HashCoreProof.Bin.Field

set_option autoImplicit false

namespace FlashProve.Regime
open Polynomial HashCore Finset

theorem challengeBound_eq {n k a : ℕ} (hk : 1 ≤ k) (ha : a ≤ n) (hn : 0 < n) : challengeBound n k a = RS.tightBound n (k - 1) (n - a) := by
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : ∀ s : ℝ, 1 - s - ((n - a : ℕ) : ℝ) / n = a / n - s := fun s => by rw [Nat.cast_sub ha]; field_simp; ring
  simp only [challengeBound, RS.tightBound, RS.tightM, e, Nat.cast_sub hk, Nat.cast_one]

theorem onRS_iff {K : Type} [Field K] {n k : ℕ} (hk : 1 ≤ k) (x : Fin n → K) (u A) : Cb.OnRS x (k - 1) u A ↔ IsCodeWordOn x k u A := by
  unfold Cb.OnRS IsCodeWordOn
  rw [show k - 1 + 1 = k by omega]

theorem agreement_bound {K Row : Type} [Field K] [Finite K] [Finite Row] {n k a : ℕ} {x : Fin n → K} (hx : Function.Injective x)
    (hk : 2 ≤ k) (ha : a < n) (hJ : n * (k - 1) < a ^ 2) (u₀ u₁ : Row → Fin n → K) :
    ((badChallenges x k a u₀ u₁).ncard : ℝ) ≤ challengeBound n k a := by
  have H := RS.rows_tightAt K K n (k - 1) (n - a) x hx (by omega) (by omega) (by rwa [show n - (n - a) = a by omega]) Row u₀ u₁
  rw [challengeBound_eq (by omega) ha.le (by omega)]
  refine le_trans (Nat.cast_le.2 ?_) H
  rw [← Nat.card_coe_set_eq]
  refine Prob.cnt_mono (P := fun z => z ∈ badChallenges x k a u₀ u₁) fun z ⟨S, hS, b, c⟩ => ⟨S, by omega, fun r => (onRS_iff (by omega) _ _ _).2 (b r), fun ⟨p, q⟩ => c fun r =>
    ⟨(onRS_iff (by omega) _ _ _).1 (p r), (onRS_iff (by omega) _ _ _).1 (q r)⟩⟩

theorem closed_real {n k a c m : ℕ} (hk : 2 ≤ k) (ha : a ≤ n) (hkn : k ≤ n) (hc : 3 ≤ c) (hcm : c ≤ 2 * m) (hm : 3 ≤ m)
    (hA : (c + 1) ^ 2 * (k - 1) * n ≤ c ^ 2 * a ^ 2) : challengeBound n k a ≤ (2 * m + 1) ^ 3 * n ^ 2 / (3 * (k - 1)) := by
  rw [challengeBound_eq (by omega) ha (by omega)]
  have k0 : (0 : ℝ) < (k : ℝ) - 1 := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk
                                        linarith
  refine RS.tightBound_le (by omega) (by omega) (Nat.sub_le _ _) hc hcm hm (by rwa [show n - (n - a) = a by omega]) (le_of_eq ?_)
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  field_simp

/-- The bound is at most L exactly where the Johnson count refuses L + 1 words. -/
theorem johnson_le {n k a L : ℕ} (ha : a ≤ n) (hJ : n * (k - 1) < a ^ 2) :
    johnsonListBound n k a ≤ L ↔ n * (a + L * (k - 1)) < (L + 1) * a ^ 2 := by
  have hr : k - 1 ≤ a := by
    by_contra q
    have := Nat.mul_le_mul ha (not_le.1 q).le
    rw [sq] at hJ; omega
  unfold johnsonListBound
  generalize k - 1 = r at *
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.mul_sub, Nat.succ_eq_add_one, Nat.mul_sub]
  have := Nat.mul_le_mul_left n hr
  have := Nat.mul_le_mul_left (L + 1) hJ.le
  have e : (L + 1) * (n * r) = n * (L * r) + n * r := by ring
  rw [Nat.mul_add n a]
  generalize a ^ 2 = b at *
  omega

theorem list_bound {K Row : Type} [Field K] {n k a : ℕ} {x : Fin n → K} (hx : Function.Injective x) (hk : 1 ≤ k) (ha : a ≤ n)
    (hJ : n * (k - 1) < a ^ 2) (u : Row → Fin n → K) : (nearWords x k a u).encard ≤ johnsonListBound n k a := by
  classical
  by_contra hc
  obtain ⟨s, hs, sc⟩ := Set.exists_subset_encard_eq (k := ((johnsonListBound n k a + 1 : ℕ) : ℕ∞)) (s := nearWords x k a u) (by
    push_cast; exact Order.add_one_le_of_lt (not_le.1 hc))
  have fin : s.Finite := Set.finite_of_encard_eq_coe sc
  lift s to Finset (Row → K[X]) using fin
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at sc
  have hex : ∀ c ∈ s, ∃ S : Finset (Fin n), a ≤ #S ∧ ∀ r, ∀ j ∈ S, u r j = (c r).eval (x j) := fun c hc => (hs hc).2
  choose! S hS using hex
  have := RS.johnson_count s S univ (a := a) (r := k - 1) (fun _ _ => subset_univ _) (fun c hc => (hS c hc).1) fun c hc c' hc' hne => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have h1 := RS.card_eq_lt hx ((hs hc).1 i) ((hs hc').1 i) hi
    have h2 : S c ∩ S c' ⊆ univ.filter fun s => (c i).eval (x s) = (c' i).eval (x s) := fun s hs =>
      mem_filter.2 ⟨mem_univ _, by rw [← (hS c hc).2 i s (mem_inter.1 hs).1, ← (hS c' hc').2 i s (mem_inter.1 hs).2]⟩
    have := card_le_card h2
    omega
  rw [sc, card_univ, Fintype.card_fin, Nat.add_sub_cancel] at this
  exact absurd this (not_le.2 ((johnson_le ha hJ).1 le_rfl))

end FlashProve.Regime
