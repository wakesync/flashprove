-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenCurve.lean: the forms on a neuron's planes are the group's curve. -/
import KL.TenBody
import KL.TenSteps
import KL.IntsCurve
namespace KL.Ten
open Finset Function Spec
open Ints hiding fits steps_none
variable {n last : ℕ} {z : ℤ}

def weights (l : List (ℕ × ℕ)) : List ℕ := l.flatMap fun q => (List.range q.1).map fun k => 2 ^ (q.2 + k)
theorem taken_range {bits step} (h : 0 ≤ z) : (0 ≤ taken bits step z ∧ taken bits step z < 2 ^ bits) ∧ 0 ≤ 2 ^ step * taken bits step z ∧ 2 ^ step * taken bits step z ≤ z := by
  have r := two_pow_pos step; have := two_pow_pos bits; have := Int.ediv_nonneg h r.le
  have a : 0 ≤ taken bits step z ∧ taken bits step z < 2 ^ bits := by unfold taken; omega
  exact ⟨a, mul_nonneg r.le a.1, (mul_le_mul_of_nonneg_left (min_le_left ..) r.le).trans (Int.mul_ediv_self_le r.ne')⟩
theorem steps_sum : ∀ l z, 0 ≤ z → (0 ≤ left l z ∧ left l z ≤ z) ∧ ∑ k ∈ range (l.map (·.1)).sum, ((weights l).getD k 0 : ℕ) * stepBit l z k = z - left l z
  | [], z, h => by simp [left, h]
  | (bits, step) :: more, z, h => by
    have t := taken_range (bits := bits) (step := step) h
    have ih := steps_sum more (z - 2 ^ step * taken bits step z) (by omega)
    refine ⟨by rw [left]; omega, ?_⟩
    rw [List.map_cons, List.sum_cons, sum_range_add, sum_congr (g := fun k => 2 ^ step * (2 ^ k * bit (taken bits step z) (0 + k))) rfl fun k m => by
        have m := mem_range.1 m; simp [weights, List.getElem?_append_left, stepBit, m, pow_add, mul_assoc],
      sum_congr (s₁ := range (List.sum _)) (g := fun k => ((weights more).getD k 0 : ℕ) * stepBit more (z - 2 ^ step * taken bits step z) k) rfl fun k _ => by simp [weights, List.getElem?_append_right, stepBit],
      ih.2, ← mul_sum, ← spell, spell_bit, Int.emod_eq_of_lt t.1.1 t.1.2, left]; ring
theorem weights_sum : ∀ l, ((weights l).sum : ℕ) = total l
  | [] => rfl
  | (bits, step) :: more => by
    rw [total, ← weights_sum more, weights, List.flatMap_cons, List.sum_append, Nat.cast_add]
    refine congrArg (· + _) ?_
    induction bits with
    | zero => simp
    | succ k ih => simp only [List.range_succ, List.map_append, List.sum_append, Nat.cast_add] at ih ⊢; rw [ih]; simp; ring
theorem steps_none (h0 : 0 ≤ z) : ∀ l first, fits n last first l → z < 2 ^ (l.headD (0, n)).2 → left l z = z ∧ ∀ k, stepBit l z k = 0
  | [], _, _, _ => ⟨rfl, fun _ => rfl⟩
  | (bits, step) :: more, _, f, h => by
    simp only [fits, decide_eq_true_eq] at f
    have p := two_pow_pos bits
    have := steps_none h0 more _ f.2.2.2.2.2 (h.trans_le (two_pow_le f.2.2.1))
    simp [left, stepBit, show taken bits step z = 0 by rw [taken, Int.ediv_eq_zero_of_lt (b := 2 ^ step) h0 h]; omega, this, bit]
/-- The cells of the stages up to R, by their ends. -/
def cells : List (ℕ × ℕ) → ℤ → List (ℤ × ℤ)
  | [], R => [(0, R)]
  | (bits, step) :: more, R => let d : ℤ := 2 ^ step * (2 ^ bits - 1)
    (List.range (2 ^ bits - 1)).map (fun t : ℕ => ((2 ^ step * t, 2 ^ step * t + 2 ^ step - 1) : ℤ × ℤ)) ++ (cells more (R - d)).map fun q => (d + q.1, d + q.2)
theorem cell_of : ∀ l first z R, fits n last first l → 0 ≤ z → z ≤ R → (left l z < 2 ^ n ∨ left l z = z - total l) ∧ ∃ q ∈ cells l R, 0 ≤ q.1 ∧ q.1 ≤ z ∧ z ≤ q.2 ∧ stepBit l z = stepBit l q.1
  | [], _, z, R, _, h, h' => ⟨.inr (sub_zero _).symm, _, .head _, le_rfl, h, h', rfl⟩
  | (bits, step) :: more, first, z, R, f, h, h' => by
    simp only [fits, decide_eq_true_eq] at f
    have t := taken_range (bits := bits) (step := step) h; have r := two_pow_pos step
    by_cases c : z / 2 ^ step < 2 ^ bits - 1
    · have u : taken bits step z = z / 2 ^ step := min_eq_left c.le
      have d := Int.mul_ediv_add_emod z (2 ^ step); have := Int.emod_lt_of_pos z r; have := two_pow_le f.2.2.1; have := two_pow_le f.2.2.2.2.1
      have a := steps_none (z := z - 2 ^ step * taken bits step z) (by omega) more _ f.2.2.2.2.2 (by rw [u]; omega)
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le t.1.1
      have v : taken bits step (2 ^ step * j) = j := by rw [taken, Int.mul_ediv_cancel_left _ r.ne']; omega
      refine ⟨.inl (by rw [left, a.1, u]; omega), _, List.mem_append_left _ (List.mem_map_of_mem (a := j) (List.mem_range.2 (by zify [Nat.one_le_two_pow]; omega))), hj ▸ t.2.1, hj ▸ t.2.2,
        by dsimp only; rw [← hj, u]; omega, funext fun k => ?_⟩
      simp only [stepBit, a.2, v, sub_self, (steps_none le_rfl more _ f.2.2.2.2.2 (two_pow_pos _)).2]; rw [hj]
    · have u : taken bits step z = 2 ^ bits - 1 := min_eq_right (not_lt.1 c)
      rw [u] at t
      obtain ⟨a, q, m, b⟩ := cell_of more _ (z - 2 ^ step * (2 ^ bits - 1)) (R - 2 ^ step * (2 ^ bits - 1)) f.2.2.2.2.2 (by omega) (by omega)
      have v : taken bits step (2 ^ step * (2 ^ bits - 1) + q.1) = 2 ^ bits - 1 := min_eq_right ((Int.le_ediv_iff_mul_le r).2 (by linarith))
      exact ⟨by rw [left, total, u]; omega, _, List.mem_append_right _ (List.mem_map_of_mem m), by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        funext fun k => by simp only [stepBit, u, v, add_sub_cancel_left, b.2.2.2]⟩
theorem weights_dvd {c} : ∀ l first, fits n last first l → c ≤ (l.headD (0, n)).2 → c ≤ n ∧ ∀ x ∈ weights l, 2 ^ c ∣ x
  | [], _, _, h => ⟨h, nofun⟩
  | (bits, step) :: more, _, f, h => by
    simp only [fits, decide_eq_true_eq] at f
    have ih := weights_dvd more _ f.2.2.2.2.2 (le_trans h f.2.2.1)
    exact ⟨ih.1, List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun k _ => pow_dvd_pow _ (le_trans h (Nat.le_add_right ..)), ih.2⟩⟩
theorem weigh_getD (b : ℕ → ℤ) (c : List ℤ) : weigh b 0 c = ∑ k ∈ range c.length, c.getD k 0 * b k := by
  conv_lhs => rw [show c = (List.range c.length).map (c.getD · 0) from List.ext_getElem (by simp) fun _ _ _ => by simp [*], weigh_range]
  simp
variable {H : Half} {sum g : ℕ}
theorem Steps.sum_size (S : Steps) (c : ℕ → ℤ) : ∑ k ∈ range S.planes, c k * S.size z k = ∑ k ∈ range S.left, c k * bit (Ints.left S.stages z) k + ∑ k ∈ range (S.stages.map (·.1)).sum, c (S.left + 1 + k) * stepBit S.stages z k := by
  rw [planes, sum_range_add, sum_range_succ]
  exact congrArg₂ _ (by simpa [size] using sum_congr rfl fun k m => if_pos (mem_range.1 m)) (sum_congr rfl fun k _ => by rw [size, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left])
theorem Half.left_lt (ok : H.toSteps.ok) (h0 : 0 ≤ z) (h : z < H.steps.sum + 2 ^ H.left) : left H.stages z < 2 ^ H.left := by
  have := (cell_of _ _ z z (of_decide_eq_true ok).2.2.2.2.2 h0 le_rfl).1
  rw [← weights_sum] at this; change z < (weights H.stages).sum + _ at h; omega
theorem Half.rows (ok : H.toSteps.ok) (k : (H.group g).ok H) (far : H.limit sum "gate" * (H.group g).gate < H.steps.sum + 2 ^ H.left) (h0 : 0 ≤ z) (h1 : z ≤ (H.limit sum "gate" * (H.group g).gate : ℕ)) (f) :
    let G := H.group g; let form (c : List ℤ) := c.headD 0 + weigh (stepBit H.stages z) 0 c.tail
    H.row sum g f H.left + ∑ k ∈ range H.planes, H.row sum g f k * H.size z k = if f = 0 then z / 2 ^ G.cut - form G.lag else if f = 1 then form G.slope else G.half * (z / 2 ^ G.cut) + form G.lift := by
  intro G form
  obtain ⟨-, cut, len⟩ := of_decide_eq_true k
  have o := (of_decide_eq_true ok).2.2.2.2.2
  have part (c) (m : c ∈ [G.lag, G.slope, G.lift]) : ∑ k ∈ range H.planes, (if k < H.left then 0 else c.getD (k - H.left) 0) * H.size z k = form c - c.getD 0 0 := by
    have := len c m
    rw [Steps.sum_size, sum_eq_zero fun k m => by rw [if_pos (mem_range.1 m), zero_mul], show (H.stages.map (·.1)).sum = c.tail.length by simp only [Steps.planes, List.length_tail] at *; omega]
    simp only [form, weigh_getD, show ∀ k, ¬H.left + 1 + k < H.left by omega, show ∀ k, H.left + 1 + k - H.left = k + 1 by omega, if_false]
    cases c <;> simp
  have whole : ∑ k ∈ range H.planes, (((if k < H.left then if 2 ^ k ≤ H.limit sum "gate" * G.gate then 2 ^ k else 0 else (0 :: H.steps).getD (k - H.left) 0) / 2 ^ G.cut : ℕ) : ℤ) * H.size z k = z / 2 ^ G.cut := by
    have d := weights_dvd (c := G.cut) _ _ o (by cases h : H.stages <;> simp_all [G])
    have s := steps_sum H.stages z h0
    have l := left_lt ok h0 (by zify at far ⊢; push_cast at h1; omega)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le d.1
    refine ((bit_bits (left H.stages z) _).floor (first := 0) ?_ le_rfl).symm
    have e := spell_add (b := bit (left H.stages z)) (first := 0) G.cut j
    rw [← hj, spell_bit, Int.emod_eq_of_lt s.1.1 l] at e
    rw [Steps.sum_size, mul_add, mul_sum _ _ (2 ^ G.cut : ℤ), mul_sum _ _ (2 ^ G.cut : ℤ), sum_congr (s₁ := range (List.sum _)) (g := fun k => ((weights H.stages).getD k 0 : ℕ) * stepBit H.stages z k) rfl fun k _ => by
      rw [if_neg (by omega), show H.left + 1 + k - H.left = k + 1 by omega, List.getD_cons_succ, ← mul_assoc]
      refine congrArg (· * _) ?_
      exact_mod_cast Nat.mul_div_cancel' (show _ ∣ (weights H.stages).getD k 0 by
        rw [List.getD_eq_getElem?_getD]; cases h : (weights H.stages)[k]?; exacts [dvd_zero _, d.2 _ (List.mem_of_getElem? h)]), s.2,
      sum_congr (congrArg range hj) fun _ _ => rfl, sum_range_add, sum_eq_zero fun k m => by
        have m := mem_range.1 m; rw [if_pos (by omega), Nat.div_eq_of_lt (by have := Nat.pow_lt_pow_right (a := 2) (by omega) m; split_ifs <;> omega)]; simp,
      sum_congr (g := fun k => 2 ^ G.cut * (2 ^ k * bit (left H.stages z) (0 + G.cut + k))) rfl fun k m => by
        have m := mem_range.1 m; rw [if_pos (by omega), zero_add]; split_ifs with q
        · rw [pow_add, Nat.mul_div_cancel_left _ (by positivity)]; push_cast; rfl
        · rw [bit_high ⟨s.1.1, (s.1.2.trans h1).trans_lt (by exact_mod_cast not_le.1 q)⟩ le_rfl]; simp, ← mul_sum, ← spell]
    linarith
  simp only [Half.row]
  split_ifs <;> try omega
  all_goals simp only [sub_mul, add_mul, mul_assoc, sum_sub_distrib, sum_add_distrib, ← mul_sum, whole, part _ (.head _), part _ (.tail _ (.head _)), part _ (.tail _ (.tail _ (.head _))), G]; simp; try ring
theorem Half.form_eq (f) (x) : H.form (H.coef sum g f) (H.plane x) = (if x < 0 then -1 else 1) * (H.row sum g f H.left + ∑ k ∈ range H.planes, H.row sum g f k * H.size (if x < 0 then -1 - x else x) k) + (if f = 2 then (H.group g).base else 0) +
    ∑ k ∈ range H.planes, H.further g f k * H.plane x k := by
  have m := mem_range.2 H.toSteps.left_lt
  have s (z) : H.size z H.left = 0 := by simp [Steps.size]
  simp only [Steps.form, coef, add_mul, sum_add_distrib, ← add_assoc, add_left_inj]
  simp only [← add_sum_erase _ _ m, s, if_true]
  rw [sum_congr (f := fun k => ite _ _ _ * H.plane x k) rfl fun k q => by rw [if_neg (ne_of_mem_erase q)]]
  unfold Steps.plane; by_cases c : x < 0 <;> simp only [c, if_true, if_false, s, mul_sub, sum_sub_distrib, mul_one] <;> ring
/-- Under the cut lie the bits of x. -/
theorem Half.under_eq (ok : H.toSteps.ok) (k : (H.group g).ok H) (x) : ∑ k ∈ range H.planes, H.further g 2 k * H.plane x k = (H.group g).under x := by
  have d := weights_dvd (c := (H.group g).cut) _ _ (of_decide_eq_true ok).2.2.2.2.2 (by have := (of_decide_eq_true k).2.1; cases h : H.stages <;> simp_all)
  refine (sum_subset (range_mono (d.1.trans H.toSteps.left_lt.le)) fun j _ m => by simp [further, show ¬j < _ by simpa using m]).symm.trans (sum_congr rfl fun j m => ?_)
  have m := mem_range.1 m; have p := two_pow_pos j
  have low (z) (h : 0 ≤ z) : H.size z j = bit z j := by
    obtain ⟨y, e⟩ : 2 ^ j * 2 ∣ z - left H.stages z := (steps_sum _ z h).2 ▸ dvd_sum fun k _ => Dvd.dvd.mul_right ((pow_dvd_pow 2 m).trans (show _ ∣ (((weights H.stages).getD k 0 : ℕ) : ℤ) by
      rw [List.getD_eq_getElem?_getD]; cases h : (weights H.stages)[k]?; exacts [dvd_zero _, by exact_mod_cast d.2 _ (List.mem_of_getElem? h)])) _
    rw [Steps.size, if_pos (by omega), bit, bit]; nth_rw 2 [eq_add_of_sub_eq' e]; rw [mul_assoc, Int.add_mul_ediv_left _ _ p.ne']; omega
  rw [further, if_neg (by omega), if_pos ⟨rfl, m⟩, Steps.plane]; congr 1; split_ifs <;> rw [low _ (by omega)]
  have := Int.emod_nonneg x p.ne'; have := Int.emod_lt_of_pos x p
  rw [bit, bit, (floor_eq (q := -1 - x / 2 ^ j) (r := 2 ^ j - 1 - x % 2 ^ j) (by linear_combination Int.mul_ediv_add_emod x (2 ^ j)) (by omega) (by omega)).1]; omega
/-- **The rules' forms give F's curve.** -/
theorem Half.curve_eq (ok : H.toSteps.ok) (k : (H.group g).ok H) (far : H.limit sum "gate" * (H.group g).gate < H.steps.sum + 2 ^ H.left) {x : ℤ} (hx : |x| ≤ (H.limit sum "gate" * (H.group g).gate : ℕ)) :
    H.curve (H.coef sum g) x = (H.group g).curve H.stages x := by
  have r := rows (z := if x < 0 then -1 - x else x) ok k far (by omega) (by rw [abs_le] at hx; omega)
  simp only [Steps.curve, Steps.product, form_eq, r, Group.curve, under_eq ok k]
  by_cases c : x < 0 <;> simp [c, further, H.toSteps.left_lt, Steps.plane, show ∀ z, H.size z H.left = 0 by simp [Steps.size]] <;> ring
end KL.Ten
