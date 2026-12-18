-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/CkVCoef.lean: the coefficient of a part for the quick checker: by the series at y, or for s up to K by the recurrence s f_s ≤ M Σ k v_k f_(s-k).
-/
import Theory.Cube2.CkVCube

set_option autoImplicit false

namespace Cube2.Ck.V
open Finset HZ Cube Cube.Ck Cube2 Cube2.Ck

noncomputable section

theorem div_succ_geC (a : ℕ) {d : ℕ} (hd : 0 < d) : (a : ℝ) / d ≤ ((a / d + 1 : ℕ) : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  have h1 := Nat.div_add_mod a d
  have h2 := Nat.mod_lt a hd
  have h3 : a ≤ (a / d + 1) * d := by
    rw [add_mul, one_mul, mul_comm]
    omega
  exact_mod_cast h3

theorem wV_nonneg {K : ℕ} {B ti : ℝ} (v : ℕ → ℕ) (hB : 0 ≤ B) (hti : 0 ≤ ti) (k : ℕ) : 0 ≤ wV K B ti v k := by
  unfold wV
  split_ifs <;> positivity

/-- Σ (j + i) a_i b_i. -/
def dotV (b : List ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (fun _ _ => ♮0) (fun y _ ih a j => List.rec ♮0 (fun x a' _ => j *. x *. y +. fy (j +. ♮1) (ih a')) a) b

/-- f_s, .., f_0 over 2^320. -/
def fL (M : ℕ) (vl : List ℕ) (s : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [♮1 <<. ♮320] (fun t ih => fy (M *. dotV ih vl ♮1 /. (t +. ♮1 <<. ♮320) +. ♮1) fun x => x :: ih) s

def smallV (M : ℕ) (vl : List ℕ) (s : ℕ) : ℕ := nth (fL M vl s) ♮0

theorem dotV_cons (y x j : ℕ) (b a : List ℕ) : dotV (y :: b) (x :: a) j = j * x * y + dotV b a (j + 1) := rfl

theorem dotV_eq : ∀ (b a : List ℕ) (j : ℕ), dotV b a j = ∑ i ∈ range b.length, (j + i) * a.getD i 0 * b.getD i 0 := by
  intro b
  induction b with
  | nil => intro a j; rfl
  | cons y b ih =>
    intro a j
    cases a with
    | nil =>
      show 0 = _
      simp
    | cons x a =>
      rw [dotV_cons, ih, List.length_cons, sum_range_succ', add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [show j + 1 + i = j + (i + 1) by ring]

theorem fL_zero (M : ℕ) (vl : List ℕ) : fL M vl 0 = [2 ^ 320] := by
  have h : Nat.shiftLeft 1 320 = 2 ^ 320 := by rw [shl_eq, one_mul]
  rw [← h]
  rfl

theorem fL_succ (M : ℕ) (vl : List ℕ) (t : ℕ) :
    fL M vl (t + 1) = (M * dotV (fL M vl t) vl 1 / ((t + 1) * 2 ^ 320) + 1) :: fL M vl t := by
  have key : ∀ (z : List ℕ) (st : ℕ → List ℕ → List ℕ), (Nat.rec (motive := fun _ => List ℕ) z st (t + 1)) =
      st t (Nat.rec (motive := fun _ => List ℕ) z st t) := fun _ _ => rfl
  have e : ∀ a b : ℕ, Nat.add (Nat.div (Nat.mul M a) b) (nat_lit 1) = M * a / b + 1 := fun _ _ => rfl
  have e2 : Nat.shiftLeft (Nat.add t (nat_lit 1)) (nat_lit 320) = (t + 1) * 2 ^ 320 := shl_eq (t + 1) 320
  have h : fL M vl (t + 1) = fy (M *. dotV (fL M vl t) vl ♮1 /. (t +. ♮1 <<. ♮320) +. ♮1) fun x => x :: fL M vl t :=
    key [♮1 <<. ♮320] (fun t ih => fy (M *. dotV ih vl ♮1 /. (t +. ♮1 <<. ♮320) +. ♮1) fun x => x :: ih)
  have e3 : dotV (fL M vl t) vl ♮1 = dotV (fL M vl t) vl 1 := congrArg (dotV (fL M vl t) vl) rfl
  refine h.trans ((fy_eq _ _).trans (congrArg (fun x => x :: fL M vl t) ((e _ _).trans ?_)))
  rw [e2, e3]

theorem pow_coeff_nonneg {P : Polynomial ℝ} (hP : ∀ t, 0 ≤ P.coeff t) : ∀ m t, 0 ≤ (P ^ m).coeff t := by
  intro m
  induction m with
  | zero =>
    intro t
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    intro t
    rw [pow_succ, Polynomial.coeff_mul]
    exact sum_nonneg fun x _ => mul_nonneg (ih _) (hP _)

/-- The recurrence of the coefficients of a power, from its derivative. -/
theorem pow_coeff_rec {P : Polynomial ℝ} (hP : ∀ t, 0 ≤ P.coeff t) (h0 : P.coeff 0 = 1) (M t : ℕ) :
    (P ^ M).coeff (t + 1) * (t + 1) ≤ M * ∑ i ∈ range (t + 1), (P.coeff (i + 1) * (i + 1)) * (P ^ M).coeff (t - i) := by
  rw [← Polynomial.coeff_derivative, Polynomial.derivative_pow, mul_assoc, Polynomial.coeff_C_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_comm, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_le_sum fun i _ => ?_
  simp only
  rw [Polynomial.coeff_derivative]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hP _) (by positivity))
  cases M with
  | zero => exact le_rfl
  | succ m =>
    rw [Nat.add_sub_cancel, pow_succ', Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ']
    simp only [h0, one_mul, Nat.sub_zero]
    exact le_add_of_nonneg_left (sum_nonneg fun x _ => mul_nonneg (hP _) (pow_coeff_nonneg hP _ _))

theorem fL_up {P : Polynomial ℝ} {S : ℝ} (hS : S = 2 ^ 320) (hP : ∀ t, 0 ≤ P.coeff t) (h0 : P.coeff 0 = 1) {vl : List ℕ}
    (hv : ∀ i, P.coeff (i + 1) * S ≤ (vl.getD i 0 : ℕ)) (M : ℕ) :
    ∀ s, (fL M vl s).length = s + 1 ∧ ∀ i ≤ s, (P ^ M).coeff (s - i) * S ≤ ((fL M vl s).getD i 0 : ℕ) := by
  have hS0 : 0 < S := by rw [hS]; positivity
  have hSn : ((2 ^ 320 : ℕ) : ℝ) = S := by rw [hS, Nat.cast_pow, Nat.cast_ofNat]
  intro s
  induction s with
  | zero =>
    rw [fL_zero]
    refine ⟨rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [List.getD_cons_zero, hSn, Nat.sub_zero, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero, h0, one_pow, one_mul]
  | succ t ih =>
    obtain ⟨hl, hb⟩ := ih
    rw [fL_succ]
    refine ⟨by rw [List.length_cons, hl], fun i hi => ?_⟩
    cases i with
    | succ i =>
      rw [List.getD_cons_succ, Nat.add_sub_add_right]
      exact hb i (by omega)
    | zero =>
      rw [List.getD_cons_zero, Nat.sub_zero]
      refine le_trans ?_ (div_succ_geC _ (by positivity))
      rw [Nat.cast_mul, Nat.cast_mul, hSn, dotV_eq, hl, le_div_iff₀ (by positivity)]
      push_cast
      have h1 := mul_le_mul_of_nonneg_right (pow_coeff_rec hP h0 M t) (mul_pos hS0 hS0).le
      refine le_trans (le_of_eq (by ring)) (h1.trans ?_)
      rw [mul_assoc, sum_mul]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi' => ?_) (by positivity)
      have h2 := hb i (by have := mem_range.1 hi'; omega)
      have h3 := mul_le_mul (hv i) h2 (mul_nonneg (pow_coeff_nonneg hP _ _) hS0.le) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 + i by positivity)
      refine le_trans (le_of_eq (by ring)) (h4.trans (le_of_eq (by ring)))

theorem coef_le_smallV {M s K : ℕ} {v : ℕ → ℕ} {B ti : ℝ} (hB : 0 ≤ B) (hti : 0 ≤ ti) (hs : s ≤ K) :
    coef M s (wV K B ti v) ≤ (smallV M ((List.range K).map v) s : ℝ) / 2 ^ 320 := by
  have hw := wV_nonneg (K := K) v hB hti
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 ^ 320 := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  refine (coef_le_coeff (n := K + 1) hw (by omega)).trans ?_
  have h := (fL_up (P := pW (K + 1) (wV K B ti v)) (vl := (List.range K).map v) hS (fun t => ?_) ?_ (fun i => ?_) M s).2 0 (Nat.zero_le _)
  · rw [← hS, le_div_iff₀ hS0]
    unfold smallV
    rw [nth_eq]
    exact h
  · rw [pW_coeff]
    split_ifs
    · exact div_nonneg (hw t) (by positivity)
    · exact le_rfl
  · rw [pW_coeff, if_pos (by omega)]
    simp [wV]
  · rw [pW_coeff]
    split_ifs with hi
    · have hi' : i < K := by omega
      have e : ((List.range K).map v).getD i 0 = v i := by simp [List.getD_eq_getElem?_getD, hi']
      rw [e]
      unfold wV
      rw [if_neg (by omega), if_pos (by omega), ← hS, Nat.add_sub_cancel]
      have hf : (0 : ℝ) < (i + 1).factorial := by exact_mod_cast Nat.factorial_pos _
      refine le_of_eq ?_
      field_simp
    · rw [zero_mul]
      positivity

end

end Cube2.Ck.V
