-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OverCube.lean: a cube's factor in the bound on overflow (MATRIX.md, Overflow), and the law of a block. -/
import KL.DistTop
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option synthInstance.maxSize 2000
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat

theorem sum_cons {X : Type} [Fintype X] {n : ℕ} (f : (Fin (n + 1) → X) → ℝ) : ∑ y, f y = ∑ x, ∑ y : Fin n → X, f (Fin.cons x y) := by
  rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]; rfl
theorem lab_sq (k : ℕ) : ∀ (b : Fin k → ℝ) (c : ℝ), ∑ l : Fin k → Bool, (c + ∑ q, if l q then b q else 0) = 2 ^ k * (c + (∑ q, b q) / 2) ∧
    ∑ l : Fin k → Bool, (c + ∑ q, if l q then b q else 0) ^ 2 = 2 ^ k * ((c + (∑ q, b q) / 2) ^ 2 + (∑ q, b q ^ 2) / 4) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro b c
    have h1 := ih (fun q => b q.succ) (c + b 0)
    have h2 := ih (fun q => b q.succ) (c + 0)
    simp only [sum_cons, Fintype.sum_bool, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, if_true, Bool.false_eq_true, if_false, ← add_assoc]
    rw [h1.1, h1.2, h2.1, h2.2]
    constructor <;> ring
variable {r : ℕ}
theorem cube_sq (a : Row (r + 1) → ℝ) : ∑ l : Lab (r + 1), (∑ ρ, if inH l ρ = true then a ρ else 0) = 2 ^ r * ∑ ρ, a ρ ∧
    ∑ l : Lab (r + 1), (∑ ρ, if inH l ρ = true then a ρ else 0) ^ 2 =
      2 ^ (r + 1) / 4 * ((∑ ρ, a ρ) ^ 2 + (a (some 0) - a none) ^ 2 + ∑ q : Fin r, a (some q.succ) ^ 2) := by
  have h1 := lab_sq r (fun q => a (some q.succ)) (a (some 0))
  have h2 := lab_sq r (fun q => a (some q.succ)) (a none)
  have e : ∀ (x : Bool) (y : Fin r → Bool), (∑ ρ, if inH (Fin.cons x y : Lab (r + 1)) ρ = true then a ρ else 0) =
      (if x then a (some 0) else a none) + ∑ q, if y q then a (some q.succ) else 0 := fun x y => by
    cases x <;> simp [Fintype.sum_option, Fin.sum_univ_succ, inH]
  constructor <;> refine (sum_cons _).trans ?_ <;> simp only [e, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, h1.1, h1.2, h2.1, h2.2, Fintype.sum_option, Fin.sum_univ_succ] <;> ring

/-- The factor of a cube whose halves have the coefficients a. -/
def fac (w : ℤ → ℝ) (a : Row (r + 1) → ℤ) : ℝ := w (∑ ρ, a ρ) * (w (a (some 0) - a none) * ∏ q : Fin r, w (a (some q.succ)))
variable {X : Type} [Fintype X] {ω : X → ℝ} {v : X → ℤ} {w : ℤ → ℝ} {h : ℕ} {F : ℕ → ℤ → ℝ}
/-- P of the text: each half has the value v x with weight ω x. -/
noncomputable def cubeP (r : ℕ) (ω : X → ℝ) (v : X → ℤ) (w : ℤ → ℝ) : ℝ := ∑ y : Row (r + 1) → X, (∏ ρ, ω (y ρ)) * fac w fun ρ => v (y ρ)
theorem dp (hω : ∀ x, 0 ≤ ω x) (hw : ∀ s, 0 ≤ w s) (hv : ∀ x, (v x).natAbs ≤ h) (h0 : ∀ s : ℤ, s.natAbs ≤ (r + 2) * h → w s ≤ F 0 s)
    (h1 : ∀ n < r, ∀ s : ℤ, s.natAbs ≤ (r + 1 - n) * h → ∑ x, ω x * (w (v x) * F n (s + v x)) ≤ F (n + 1) s) (n : ℕ) : n ≤ r → ∀ s : ℤ, s.natAbs ≤ (r + 2 - n) * h →
      ∑ y : Fin n → X, (∏ q, ω (y q) * w (v (y q))) * w (s + ∑ q, v (y q)) ≤ F n s := by
  induction n with
  | zero => intro _ s hs; simpa using h0 s hs
  | succ n ih =>
    intro hn s hs
    rw [show r + 2 - (n + 1) = r + 1 - n by omega] at hs
    refine le_trans ?_ (h1 n hn s hs)
    rw [sum_cons]
    refine sum_le_sum fun x _ => ?_
    have := ih (by omega) (s + v x) (by have := hv x; rw [show r + 2 - n = r + 1 - n + 1 by omega, add_mul]; omega)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (hw _)) (hω _))
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_sum, add_assoc, mul_assoc]
theorem cubeP_le (hω : ∀ x, 0 ≤ ω x) (hw : ∀ s, 0 ≤ w s) (hv : ∀ x, (v x).natAbs ≤ h) (h0 : ∀ s : ℤ, s.natAbs ≤ (r + 2) * h → w s ≤ F 0 s)
    (h1 : ∀ n < r, ∀ s : ℤ, s.natAbs ≤ (r + 1 - n) * h → ∑ x, ω x * (w (v x) * F n (s + v x)) ≤ F (n + 1) s) :
    cubeP r ω v w ≤ ∑ x, ω x * ∑ x', ω x' * (w (v x' - v x) * F r (v x + v x')) := by
  rw [cubeP, ← (Equiv.piOptionEquivProd (β := fun _ => X)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => ?_
  rw [sum_cons, mul_sum]
  refine sum_le_sum fun x' _ => ?_
  have := dp hω hw hv h0 h1 r le_rfl (v x + v x') (by have := hv x; have := hv x'; rw [show r + 2 - r = 2 by omega]; omega)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (hw _)) (hω _)) (hω _))
  simp only [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp [fac, Fintype.prod_option, Fintype.sum_option, Fin.prod_univ_succ, Fin.sum_univ_succ, prod_mul_distrib, add_assoc, Equiv.piOptionEquivProd]
  ring

def wt (ξ : ℝ) (b : Bool) : ℝ := if b then ξ else 1
/-- **The law of a block.** -/
theorem block_law {J J₀ : Type} [Fintype J] [DecidableEq J] [Fintype J₀] [DecidableEq J₀] {B c : ℕ} (hc : Fintype.card J₀ = B * c) (emb : J ↪ J₀) (b : Fin B)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (H : (J → Bool) → ℝ) (hH : ∀ y, 0 ≤ H y) :
    (avg fun μ : J₀ ≃ Fin B × Fin c => H fun f => decide ((μ (emb f)).1 = b)) * (ξ ^ c * (B * c).choose c) ≤
      (1 + ξ) ^ (B * c - Fintype.card J) * ∑ y, (∏ f, wt ξ (y f)) * H y := by
  have hT : #(univ.filter fun y : Fin B × Fin c => y.1 = b) = c := by
    rw [card_filter, Fintype.sum_prod_type]; simp [apply_ite]
  have hm := Tkp.mean_map (ι := Fin B × Fin c) (κ := J₀) ⟨Fintype.equivOfCardEq (by simp [hc])⟩ (univ.filter fun y => y.1 = b) fun U => H fun f => decide (emb f ∈ U)
  rw [hT, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← avg_equiv (Equiv.symmEquiv J₀ _)] at hm
  simp only [mem_map_equiv, mem_filter, mem_univ, true_and] at hm
  rw [mul_left_comm]
  erw [hm]
  rw [mul_sum]
  let e : Finset J₀ ≃ (J₀ → Bool) := ⟨fun U j => decide (j ∈ U), fun Y => univ.filter fun j => Y j = true, fun U => by ext; simp, fun Y => by ext; simp⟩
  let κ : J ⊕ {j // ¬ j ∈ Set.range emb} ≃ J₀ := ((Equiv.ofInjective emb emb.2).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)
  have w0 : ∀ b, 0 ≤ wt ξ b := fun b => by cases b <;> simp [wt, hξ]
  calc _ = ∑ U ∈ powersetCard c univ, (∏ j, wt ξ (e U j)) * H fun f => e U (emb f) := sum_congr rfl fun U hU => by
        simp [e, wt, (mem_powersetCard.1 hU).2]
    _ ≤ ∑ U, (∏ j, wt ξ (e U j)) * H fun f => e U (emb f) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_nonneg (prod_nonneg fun _ _ => w0 _) (hH _)
    _ = ∑ Y : J₀ → Bool, (∏ j, wt ξ (Y j)) * H fun f => Y (emb f) := e.sum_comp fun Y => (∏ j, wt ξ (Y j)) * H fun f => Y (emb f)
    _ = ∑ y : J → Bool, ∑ t : {j // ¬ j ∈ Set.range emb} → Bool, (∏ j, wt ξ (t j)) * ((∏ f, wt ξ (y f)) * H y) := by
        rw [← ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr κ (Equiv.refl Bool))).sum_comp, Fintype.sum_prod_type]
        refine sum_congr rfl fun y _ => sum_congr rfl fun t _ => ?_
        have : ∀ f, κ.symm (emb f) = .inl f := fun f => κ.symm_apply_eq.2 rfl
        rw [← κ.prod_comp, Fintype.prod_sum_type]
        simp [this]; ring
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_mul, ← Fintype.prod_sum (fun _ b => wt ξ b), prod_const, card_univ, Fintype.card_subtype_compl, hc, ← Fintype.card_congr (Equiv.ofInjective emb emb.injective)]
        simp [wt, add_comm]

/-- The cubes are independent. -/
theorem cubes {Λ : Type} [Fintype Λ] [Nonempty Λ] {M : ℕ} (ξ : ℝ) (φ : Λ → ℤ) (w : ℤ → ℝ) :
    ∑ y : Fst M r → Bool, (∏ f, wt ξ (y f)) * (avg fun l : Fst M r → Λ => ∏ i, fac w fun ρ => if y (i, ρ) then φ (l (i, ρ)) else 0) =
      cubeP r (fun x : Bool × Λ => wt ξ x.1 / Fintype.card Λ) (fun x => if x.1 then φ x.2 else 0) w ^ M := by
  rw [cubeP, Fintype.sum_pow, ← ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.curry (Fin M) (Row (r + 1)) (Bool × Λ))).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [avg, ← mul_div_assoc, mul_sum, sum_div]
  refine sum_congr rfl fun l _ => ?_
  rw [prod_mul_distrib, Fintype.prod_prod_type, mul_div_right_comm]
  congr 1
  simp [prod_div_distrib, ← pow_mul, mul_comm, Function.curry]
end KL.Dist
