-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PrimeMean.lean: the mean over a label's strings, one string after the other. -/
import KL.Law
namespace KL
open Finset
open scoped ENNReal NNRat

def ahead (a : ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | i + 1 => x i
/-- The mean of f over n numbers under T, with zeros behind them. -/
def meanQ (T : ℕ) : ℕ → ((ℕ → ℕ) → ℚ) → ℚ
  | 0, f => f fun _ => 0
  | n + 1, f => (∑ a ∈ range T, meanQ T n fun x => f (ahead a x)) / T
open Classical in
noncomputable def ind (P : Prop) : ℚ := if P then 1 else 0
theorem ind_true {P : Prop} (h : P) : ind P = 1 := if_pos h
theorem ind_false {P : Prop} (h : ¬ P) : ind P = 0 := if_neg h
theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num
theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> norm_num
theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by by_cases P <;> by_cases Q <;> simp [ind, *]
theorem sum_ind (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] : ∑ a ∈ s, ind (P a) = #{a ∈ s | P a} := by
  rw [← sum_boole]; exact sum_congr rfl fun a _ => by unfold ind; congr
variable {T : ℕ}
theorem meanQ_mono : ∀ (n : ℕ) {f g : (ℕ → ℕ) → ℚ}, (∀ x, f x ≤ g x) → meanQ T n f ≤ meanQ T n g
  | 0, _, _, h => h _
  | n + 1, _, _, h => div_le_div_of_nonneg_right (sum_le_sum fun _ _ => meanQ_mono n fun _ => h _) (Nat.cast_nonneg _)
theorem meanQ_const (h : 0 < T) (c : ℚ) : ∀ n, meanQ T n (fun _ => c) = c
  | 0 => rfl
  | n + 1 => by have : (T : ℚ) ≠ 0 := by positivity
                simp only [meanQ, meanQ_const h c n, sum_const, card_range, nsmul_eq_mul]; field_simp
theorem meanQ_add : ∀ (n : ℕ) (f g : (ℕ → ℕ) → ℚ), meanQ T n (fun x => f x + g x) = meanQ T n f + meanQ T n g
  | 0, _, _ => rfl
  | n + 1, f, g => by simp only [meanQ, meanQ_add n, sum_add_distrib, add_div]
theorem meanQ_mul (c : ℚ) : ∀ (n : ℕ) (f : (ℕ → ℕ) → ℚ), meanQ T n (fun x => c * f x) = c * meanQ T n f
  | 0, _ => rfl
  | n + 1, f => by simp only [meanQ, meanQ_mul c n, ← mul_sum, mul_div_assoc]
/-- The first k strings and the others are independent. -/
theorem meanQ_split (n : ℕ) (g : (ℕ → ℕ) → ℚ) : ∀ (k : ℕ) (f : (ℕ → ℕ) → ℚ), (∀ x y, (∀ i < k, x i = y i) → f x = f y) →
    meanQ T (n + k) (fun x => f x * g fun i => x (i + k)) = meanQ T k f * meanQ T n g
  | 0, f, h => by
    rw [meanQ, ← meanQ_mul]; exact congrArg _ (funext fun x => congrArg (· * _) (h _ _ nofun))
  | k + 1, f, h => by
    rw [← add_assoc, meanQ, meanQ, div_mul_eq_mul_div, sum_mul]
    refine congrArg (· / _) (sum_congr rfl fun a _ => meanQ_split n g k (fun x => f (ahead a x)) fun x y e => h _ _ fun i hi => ?_)
    cases i with
    | zero => rfl
    | succ i => exact e i (by omega)
theorem meanQ_all (G : ℕ → Prop) {h : ℚ} (hG : (∑ a ∈ range T, ind (G a)) / T ≤ h) : ∀ k, meanQ T k (fun x => ind (∀ i < k, G (x i))) ≤ h ^ k
  | 0 => by simpa [meanQ] using ind_le_one _
  | k + 1 => by
    have h0 : 0 ≤ h := le_trans (div_nonneg (sum_nonneg fun _ _ => ind_nonneg _) (Nat.cast_nonneg _)) hG
    rw [pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hG (pow_nonneg h0 k))
    rw [meanQ, div_mul_eq_mul_div, sum_mul]
    refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (meanQ_all G hG k) (ind_nonneg _))
    rw [← meanQ_mul]
    refine meanQ_mono _ fun x => le_of_eq ?_
    rw [← ind_and, Nat.forall_lt_succ_left]; rfl
/-- A sum over strings, by their rests. -/
theorem sum_mod_le (T : ℕ) {m : ℕ} (hm : 0 < m) (f : ℕ → ℚ) (hf : ∀ v, 0 ≤ f v) : ∑ a ∈ range T, f (a % m) ≤ (T / m + 1 : ℕ) * ∑ v ∈ range m, f v := by
  rw [← sum_fiberwise_of_maps_to (t := range m) (g := (· % m)) fun a _ => mem_range.2 (Nat.mod_lt _ hm), mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [sum_congr rfl fun a h => congrArg f (mem_filter.1 h).2, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_le T m v) (hf v)
theorem sum_mod_ge (T : ℕ) {m : ℕ} (hm : 0 < m) (f : ℕ → ℚ) (hf : ∀ v, 0 ≤ f v) : (T / m : ℕ) * ∑ v ∈ range m, f v ≤ ∑ a ∈ range T, f (a % m) := by
  rw [← sum_fiberwise_of_maps_to (s := range T) (t := range m) (g := (· % m)) fun a _ => mem_range.2 (Nat.mod_lt _ hm), mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [sum_congr rfl fun a h => congrArg f (mem_filter.1 h).2, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_ge T (mem_range.1 hv)) (hf v)

def padded {n : ℕ} (y : Fin n → ℕ) (i : ℕ) : ℕ := if h : i < n then y ⟨i, h⟩ else 0
theorem meanQ_eq : ∀ (n : ℕ) (f : (ℕ → ℕ) → ℚ), meanQ T n f = (∑ y : Fin n → Fin T, f (padded fun i => y i)) / T ^ n
  | 0, f => by simp [meanQ]; rfl
  | n + 1, f => by
    rw [meanQ, ← (Fin.consEquiv fun _ => Fin T).sum_comp, Fintype.sum_prod_type, pow_succ, ← div_div, sum_div _ _ ((T : ℚ) ^ n), sum_range]
    refine congrArg (· / _) (sum_congr rfl fun a _ => ?_)
    rw [meanQ_eq n]
    refine congrArg (· / _) (sum_congr rfl fun y _ => congrArg f (funext fun i => ?_))
    cases i with
    | zero => simp [ahead, padded, Fin.consEquiv]
    | succ i => simp only [ahead, padded, Nat.succ_lt_succ_iff]; rfl
/-- The chance of an event of one label's strings is their mean. -/
theorem law_mean {counts : List ℕ} (l : ℕ) (E : (ℕ → ℕ) → Prop) (err : ℚ≥0) (h : meanQ (2 ^ 256) (counts.getD l 0) (fun x => ind (E x)) ≤ err) :
    Pr counts (fun raw => E (raw l)) ≤ up err := by
  classical
  have e := law_fin (counts := counts) (fun i : Fin (counts.getD l 0) => (l, i.1)) (fun i j e => Fin.ext (congrArg Prod.snd e)) (fun i => i.2) fun y => E (padded y)
  have : Pr counts (fun raw => E (raw l)) = Pr counts fun raw => E (padded fun i : Fin (counts.getD l 0) => raw l i) := by
    refine congrArg (FlashProve.Compiler.chance _) (funext fun coins => congrArg E (funext fun i => ?_))
    unfold padded; split
    · rfl
    · rw [rawOf, if_neg ‹_›]
  rw [this, e, Fintype.card_fin]
  rw [meanQ_eq] at h
  rw [show (2 : ℝ≥0∞) ^ 256 = ((2 ^ 256 : ℕ) : ℝ≥0∞) by rw [Nat.cast_pow, Nat.cast_ofNat], ← Nat.cast_pow, ← up_div _ _ (by positivity)]
  generalize 2 ^ 256 = T at h ⊢
  refine up_mono (NNRat.coe_le_coe.1 (le_trans (le_of_eq ?_) h))
  push_cast
  rw [← sum_boole]; unfold ind; congr!
end KL
