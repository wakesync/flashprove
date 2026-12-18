-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/Rho.lean: a sum of j weights with non-zero coefficients in a finite field takes a
value with chance at most the chance that two sums of j / 2 weights agree.
-/
import Theory.Cube2.Defs
import Theory.Cube.TkpPat
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

set_option autoImplicit false

namespace Cube2
open Finset HZ Cube
open scoped Classical ComplexConjugate

section Fourier
variable {F : Type} [Field F] [Fintype F] {Λ : Type} [Fintype Λ]

/-- A character summed over the letters, read through c. -/
noncomputable def chA (c : Λ → F) (ψ : AddChar F ℂ) : ℂ := ∑ l, ψ (c l)

theorem ch_sum {J : Type} (ψ : AddChar F ℂ) (s : Finset J) (f : J → F) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem ind_eq (b : F) : ((if b = 0 then 1 else 0 : ℕ) : ℂ) * Fintype.card F = ∑ ψ : AddChar F ℂ, ψ b := by
  rw [AddChar.sum_apply_eq_ite]
  split_ifs <;> simp

theorem card_eq_sum {J : Type} [Fintype J] [DecidableEq J] (c : Λ → F) (z : J → F) (a : F) :
    ((#{l : J → Λ | ∑ i, c (l i) * z i = a} : ℕ) : ℂ) * Fintype.card F =
      ∑ ψ : AddChar F ℂ, ψ (-a) * ∏ i, chA c (AddChar.mulShift ψ (z i)) := by
  have h1 : ∀ l : J → Λ, ((if ∑ i, c (l i) * z i = a then 1 else 0 : ℕ) : ℂ) * Fintype.card F =
      ∑ ψ : AddChar F ℂ, ψ (-a) * ∏ i, AddChar.mulShift ψ (z i) (c (l i)) := fun l => by
    have e : (∑ i, c (l i) * z i = a) ↔ (∑ i, c (l i) * z i) + -a = 0 := by
      rw [← sub_eq_add_neg, sub_eq_zero]
    simp only [e]
    rw [ind_eq]
    refine sum_congr rfl fun ψ _ => ?_
    rw [add_comm, AddChar.map_add_eq_mul, ch_sum]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [AddChar.mulShift_apply, mul_comm]
  rw [card_filter, Nat.cast_sum, sum_mul, sum_congr rfl fun l _ => h1 l, sum_comm]
  refine sum_congr rfl fun ψ _ => ?_
  rw [← mul_sum]
  congr 1
  simp only [chA]
  rw [Fintype.prod_sum]

theorem amgm {J : Type} [Fintype J] (t : J → ℝ) (ht : ∀ i, 0 ≤ t i) (hJ : 0 < Fintype.card J) :
    ∏ i, t i ≤ (∑ i, t i ^ Fintype.card J) / Fintype.card J := by
  have hc : (0 : ℝ) < Fintype.card J := by exact_mod_cast hJ
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ : J => ((Fintype.card J : ℝ))⁻¹)
    (fun i => t i ^ Fintype.card J) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ hc.ne')
    (fun i _ => pow_nonneg (ht i) _)
  have e : ∀ i, (t i ^ Fintype.card J) ^ ((Fintype.card J : ℝ))⁻¹ = t i := fun i =>
    Real.pow_rpow_inv_natCast (ht i) hJ.ne'
  simp only [e] at h
  rw [← mul_sum] at h
  rw [div_eq_inv_mul]
  exact h

/-- Multiplying by a non-zero element permutes the characters. -/
noncomputable def shiftE (z : F) (hz : z ≠ 0) : AddChar F ℂ ≃ AddChar F ℂ where
  toFun ψ := AddChar.mulShift ψ z
  invFun ψ := AddChar.mulShift ψ z⁻¹
  left_inv ψ := by
    show AddChar.mulShift (AddChar.mulShift ψ z) z⁻¹ = ψ
    rw [AddChar.mulShift_mulShift, mul_inv_cancel₀ hz, AddChar.mulShift_one]
  right_inv ψ := by
    show AddChar.mulShift (AddChar.mulShift ψ z⁻¹) z = ψ
    rw [AddChar.mulShift_mulShift, inv_mul_cancel₀ hz, AddChar.mulShift_one]

theorem sum_prod_le {J : Type} [Fintype J] (c : Λ → F) (z : J → F) (hz : ∀ i, z i ≠ 0) (hJ : 0 < Fintype.card J) :
    ∑ ψ : AddChar F ℂ, ∏ i, ‖chA c (AddChar.mulShift ψ (z i))‖ ≤ ∑ ψ : AddChar F ℂ, ‖chA c ψ‖ ^ Fintype.card J := by
  have hc : (0 : ℝ) < Fintype.card J := by exact_mod_cast hJ
  calc ∑ ψ : AddChar F ℂ, ∏ i, ‖chA c (AddChar.mulShift ψ (z i))‖
      ≤ ∑ ψ : AddChar F ℂ, (∑ i, ‖chA c (AddChar.mulShift ψ (z i))‖ ^ Fintype.card J) / Fintype.card J :=
        sum_le_sum fun ψ _ => amgm _ (fun i => norm_nonneg _) hJ
    _ = (∑ i : J, ∑ ψ : AddChar F ℂ, ‖chA c (AddChar.mulShift ψ (z i))‖ ^ Fintype.card J) / Fintype.card J := by
        rw [← sum_div, sum_comm]
    _ = (∑ _i : J, ∑ ψ : AddChar F ℂ, ‖chA c ψ‖ ^ Fintype.card J) / Fintype.card J := by
        congr 1
        refine sum_congr rfl fun i _ => ?_
        exact Equiv.sum_comp (shiftE (z i) (hz i)) (fun ψ => ‖chA c ψ‖ ^ Fintype.card J)
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc.ne']

theorem chA_pow (c : Λ → F) (ψ : AddChar F ℂ) (h : ℕ) : chA c ψ ^ h = ∑ l : Fin h → Λ, ψ (∑ i, c (l i)) := by
  have e : chA c ψ ^ h = ∏ _i : Fin h, ∑ l, ψ (c l) := by
    rw [prod_const, card_univ, Fintype.card_fin]
    rfl
  rw [e, Fintype.prod_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [ch_sum]

theorem chA_conj (c : Λ → F) (ψ : AddChar F ℂ) : conj (chA c ψ) = chA (fun l => -c l) ψ := by
  simp only [chA, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [AddChar.map_neg_eq_conj]

theorem norm_pow_eq (c : Λ → F) (ψ : AddChar F ℂ) (h : ℕ) : ((‖chA c ψ‖ ^ (2 * h) : ℝ) : ℂ) =
    ∑ p : (Fin h → Λ) × (Fin h → Λ), ψ (∑ i, c (p.1 i) - ∑ i, c (p.2 i)) := by
  have e : ((‖chA c ψ‖ ^ (2 * h) : ℝ) : ℂ) = chA c ψ ^ h * chA (fun l => -c l) ψ ^ h := by
    rw [← chA_conj, ← mul_pow, Complex.mul_conj']
    push_cast
    rw [pow_mul]
  rw [e, chA_pow, chA_pow, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => sum_congr rfl fun l' _ => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [sum_neg_distrib]
  ring

theorem sum_norm_pow (c : Λ → F) (h : ℕ) : ∑ ψ : AddChar F ℂ, ‖chA c ψ‖ ^ (2 * h) =
    (Fintype.card F : ℝ) * #{p : (Fin h → Λ) × (Fin h → Λ) | ∑ i, c (p.1 i) = ∑ i, c (p.2 i)} := by
  have e : ((∑ ψ : AddChar F ℂ, ‖chA c ψ‖ ^ (2 * h) : ℝ) : ℂ) = (((Fintype.card F : ℝ) *
      #{p : (Fin h → Λ) × (Fin h → Λ) | ∑ i, c (p.1 i) = ∑ i, c (p.2 i)} : ℝ) : ℂ) := by
    push_cast
    simp only [← Complex.ofReal_pow]
    simp only [norm_pow_eq]
    rw [sum_comm, card_filter, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← ind_eq, mul_comm]
    congr 2
    simp only [sub_eq_zero]
  exact_mod_cast e

/-- The count at the heart of the bound. -/
theorem count_le {J : Type} [Fintype J] [DecidableEq J] {h : ℕ} (hJ : Fintype.card J = 2 * h) (hh : 0 < h) (c : Λ → F) (z : J → F)
    (hz : ∀ i, z i ≠ 0) (a : F) :
    #{l : J → Λ | ∑ i, c (l i) * z i = a} ≤ #{p : (Fin h → Λ) × (Fin h → Λ) | ∑ i, c (p.1 i) = ∑ i, c (p.2 i)} := by
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have h1 := card_eq_sum c z a
  have h2 : (#{l : J → Λ | ∑ i, c (l i) * z i = a} : ℝ) * Fintype.card F ≤
      ∑ ψ : AddChar F ℂ, ∏ i, ‖chA c (AddChar.mulShift ψ (z i))‖ := by
    have h3 : ‖((#{l : J → Λ | ∑ i, c (l i) * z i = a} : ℕ) : ℂ) * Fintype.card F‖ =
        (#{l : J → Λ | ∑ i, c (l i) * z i = a} : ℝ) * Fintype.card F := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    rw [← h3, h1]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun ψ _ => ?_))
    rw [norm_mul, AddChar.norm_apply, one_mul, norm_prod]
  have h4 := sum_prod_le c z hz (by omega)
  rw [hJ, sum_norm_pow] at h4
  have h5 := h2.trans h4
  rw [mul_comm] at h5
  exact_mod_cast le_of_mul_le_mul_left h5 hF

end Fourier

section Weights
variable {F : Type} [Field F] [Fintype F] {Λ : Type} [Fintype Λ] [Nonempty Λ]

/-- The chance that two independent sums of h weights agree: rho of 2 h. -/
noncomputable def rhoE (w : Λ → ℤ) (h : ℕ) : ℝ :=
  share fun p : (Fin h → Λ) × (Fin h → Λ) => ∑ i, w (p.1 i) = ∑ i, w (p.2 i)

theorem cast_eq_iff {w : Λ → ℤ} {W h : ℕ} (hw : ∀ l, |w l| ≤ W) (hch : ∀ n : ℕ, 0 < n → n ≤ 2 * h * W → (n : F) ≠ 0)
    (p : (Fin h → Λ) × (Fin h → Λ)) :
    (∑ i, ((w (p.1 i) : ℤ) : F) = ∑ i, ((w (p.2 i) : ℤ) : F)) ↔ ∑ i, w (p.1 i) = ∑ i, w (p.2 i) := by
  have hb : ∀ q : Fin h → Λ, |∑ i, w (q i)| ≤ h * W := fun q => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |w (q i)| ≤ ∑ _i : Fin h, (W : ℤ) := sum_le_sum fun i _ => hw _
      _ = h * W := by simp
  constructor
  · intro e
    by_contra hne
    have e2 : (((∑ i, w (p.1 i) - ∑ i, w (p.2 i) : ℤ)) : F) = 0 := by
      push_cast
      rw [sub_eq_zero]
      exact e
    obtain ⟨D, hD⟩ : ∃ D, D = ∑ i, w (p.1 i) - ∑ i, w (p.2 i) := ⟨_, rfl⟩
    rw [← hD] at e2
    have hD0 : D ≠ 0 := fun h0 => hne (by omega)
    have hDb : |D| ≤ 2 * h * W := by
      have h1 := hb p.1
      have h2 := hb p.2
      rw [abs_le] at h1 h2 ⊢
      constructor <;> nlinarith
    have hn : ((D.natAbs : ℕ) : F) = 0 := by
      rcases Int.natAbs_eq D with h | h
      · rw [h] at e2
        simpa using e2
      · rw [h] at e2
        simpa using e2
    refine hch D.natAbs (Int.natAbs_pos.2 hD0) ?_ hn
    have : ((D.natAbs : ℕ) : ℤ) ≤ ((2 * h * W : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      push_cast
      exact hDb
    exact_mod_cast this
  · intro e
    have := congrArg (fun x : ℤ => (x : F)) e
    simpa using this

/-- **The bound** for exactly 2 h non-zero coefficients. -/
theorem share_even {w : Λ → ℤ} {W h : ℕ} (hw : ∀ l, |w l| ≤ W) (hch : ∀ n : ℕ, 0 < n → n ≤ 2 * h * W → (n : F) ≠ 0)
    {J : Type} [Fintype J] [DecidableEq J] (hJ : Fintype.card J = 2 * h) (hh : 0 < h) (z : J → F) (hz : ∀ i, z i ≠ 0) (a : F) :
    share (fun l : J → Λ => ∑ i, ((w (l i) : ℤ) : F) * z i = a) ≤ rhoE w h := by
  have hc := count_le hJ hh (fun l => ((w l : ℤ) : F)) z hz a
  have hset : #{p : (Fin h → Λ) × (Fin h → Λ) | ∑ i, ((w (p.1 i) : ℤ) : F) = ∑ i, ((w (p.2 i) : ℤ) : F)} =
      #{p : (Fin h → Λ) × (Fin h → Λ) | ∑ i, w (p.1 i) = ∑ i, w (p.2 i)} := by
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and]
    exact cast_eq_iff hw hch p
  rw [hset] at hc
  rw [rhoE, share_eq, share_eq]
  have hL : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have e : ((Fintype.card (J → Λ) : ℕ) : ℝ) = ((Fintype.card ((Fin h → Λ) × (Fin h → Λ)) : ℕ) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, hJ, Fintype.card_fin, two_mul, pow_add]
  rw [e]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  convert hc

/-- One more item: condition on the first letter. -/
theorem rho_mono {φ : Λ → F} {B : ℝ} {j : ℕ}
    (h : ∀ z : Fin j → F, (∀ i, z i ≠ 0) → ∀ a : F, share (fun l : Fin j → Λ => ∑ i, φ (l i) * z i = a) ≤ B)
    (z : Fin (j + 1) → F) (hz : ∀ i, z i ≠ 0) (a : F) :
    share (fun l : Fin (j + 1) → Λ => ∑ i, φ (l i) * z i = a) ≤ B := by
  unfold share
  rw [avg_cons]
  refine (avg_mono fun x => ?_).trans (le_of_eq (avg_const B))
  refine le_trans (le_of_eq ?_) (h (fun i => z i.succ) (fun i => hz _) (a - φ x * z 0))
  unfold share
  refine avg_congr fun g => ?_
  have e : (∑ i, φ ((Fin.cons x g : Fin (j + 1) → Λ) i) * z i = a) ↔ ∑ i : Fin j, φ (g i) * z i.succ = a - φ x * z 0 := by
    rw [Fin.sum_univ_succ, eq_sub_iff_add_eq, add_comm]
    simp
  simp only [e]

theorem share_le_rho {w : Λ → ℤ} {W h : ℕ} (hw : ∀ l, |w l| ≤ W) (hch : ∀ n : ℕ, 0 < n → n ≤ 2 * h * W → (n : F) ≠ 0)
    (hh : 0 < h) {j : ℕ} (hj : 2 * h ≤ j) (z : Fin j → F) (hz : ∀ i, z i ≠ 0) (a : F) :
    share (fun l : Fin j → Λ => ∑ i, ((w (l i) : ℤ) : F) * z i = a) ≤ rhoE w h := by
  have key : ∀ t, ∀ z : Fin (2 * h + t) → F, (∀ i, z i ≠ 0) → ∀ a : F,
      share (fun l : Fin (2 * h + t) → Λ => ∑ i, ((w (l i) : ℤ) : F) * z i = a) ≤ rhoE w h := by
    intro t
    induction t with
    | zero => exact fun z hz a => share_even hw hch (Fintype.card_fin _) hh z hz a
    | succ t ih => exact fun z hz a => rho_mono (φ := fun l => ((w l : ℤ) : F)) (B := rhoE w h) ih z hz a
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact key t z hz a

end Weights

/-! ## The numbers of wt, by one big number -/

section Kron

theorem share_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (E : β → Prop) : share (fun a => E (e a)) = share E :=
  avg_equiv e (fun b => if E b then (1 : ℝ) else 0)

theorem share_iff {α : Type} [Fintype α] {E E' : α → Prop} (h : ∀ a, E a ↔ E' a) : share E = share E' := by
  unfold share
  exact avg_congr fun a => by simp only [h a]

end Kron

end Cube2
