-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Route.lean: the sizes of the curves, and the numbers of the router's words. -/
import KL.Bf16FillNorm
import KL.Bf16Body
set_option exponentiation.threshold 900
namespace KL.Bf16
open Finset Spec
variable {Z : Frame} {w : Layer} {x u : ℚ} {X : ℕ → ℚ}

theorem centre_le (h : 0 < u) : |centre u x| ≤ |x| + u := by
  have a := mul_le_mul_of_nonneg_right (Int.floor_le (x / u)) h.le; have b := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (x / u)).le h.le
  rw [div_mul_cancel₀ _ h.ne'] at a b; rw [centre, abs_le]; constructor <;> linarith [le_abs_self x, neg_abs_le x]
theorem cell_le (h : 0 < u) : |centre (cellWidth u x) x| ≤ 2 * |x| + u := by
  refine (centre_le (by unfold cellWidth; positivity)).trans ?_
  have a := mul_le_mul_of_nonneg_right (Int.floor_le (x / u)) h.le; have b := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (x / u)).le h.le
  rw [div_mul_cancel₀ _ h.ne'] at a b; simp only [cellWidth]; generalize ⌊x / u⌋ = n at *
  have : 2 ^ (4 * (((max n (-1 - n)).toNat.size - 9) / 4)) ≤ (max n (-1 - n)).toNat + 1 := by
    by_cases c : (max n (-1 - n)).toNat.size ≤ 9; exacts [by rw [Nat.sub_eq_zero_of_le c]; omega, (Nat.lt_size.1 (by omega)).trans (Nat.le_succ _)]
  rw [pow_mul] at this; generalize (_ - 9) / 4 = k at *
  have : (16 : ℚ) ^ k ≤ n + 1 ∨ (16 : ℚ) ^ k ≤ -n := by norm_cast; norm_num at this; omega
  rcases this with c | c <;> nlinarith [le_abs_self x, neg_abs_le x]
theorem silu_le (x) : |silu x| ≤ 2 ^ 132 := by
  have lo := Int.floor_le (256 * x); have hi := Int.lt_floor_add_one (256 * x)
  simp only [silu]; by_cases a : -1 ≤ 2 ^ 136 * x ∧ 2 ^ 136 * x < 1
  · have lo := Int.floor_le (2 ^ 144 * x); have hi := Int.lt_floor_add_one (2 ^ 144 * x); rw [if_pos a, abs_le]; generalize (⌊2 ^ 144 * x⌋ : ℚ) = y at *; split_ifs <;> constructor <;> linarith [a.1, a.2]
  rw [if_neg a]; by_cases b : ⌊256 * x⌋ = -1 ∨ ⌊256 * x⌋ = 0
  · have : |x| ≤ 1 := by rcases b with b | b <;> rw [b] at lo hi <;> rw [abs_le] <;> push_cast at lo hi <;> constructor <;> linarith
    rw [if_pos b, abs_div, abs_two]; linarith [cell_le (x := x) (u := 1 / 2 ^ 144) (by positivity)]
  rw [if_neg b]; by_cases c : ⌊256 * x⌋ ≤ 4096; swap
  · have : (4097 : ℚ) ≤ ⌊256 * x⌋ := by norm_cast; omega
    rw [if_neg c]; split_ifs with d; swap; · norm_num
    have p : 0 ≤ x - 1 / 256 := by linarith
    generalize x - 1 / 256 = y at *
    have q := And.intro (Int.floor_nonneg.2 (show 0 ≤ y / (1 / 16) by positivity)) (Int.floor_lt.2 (show y / (1 / 16) < (2 ^ 136 : ℤ) by push_cast; linarith))
    obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le (show ((max ⌊y / (1 / 16)⌋ (-1 - ⌊y / (1 / 16)⌋)).toNat.size - 9) / 4 ≤ 34 by have := Nat.size_le.2 (show (max ⌊y / (1 / 16)⌋ (-1 - ⌊y / (1 / 16)⌋)).toNat < 2 ^ 136 by omega); omega)
    simp only [centre, cellWidth]; generalize (_ - 9) / 4 = k at *
    have z : (16 : ℚ) ^ n * (1 / 16 * 16 ^ k) = 2 ^ 132 := by rw [mul_left_comm, ← pow_add, add_comm, ← e]; norm_num
    have : (⌊y / (1 / 16 * 16 ^ k)⌋ + 1 : ℚ) ≤ 16 ^ n := by exact_mod_cast Int.floor_lt.2 (show _ < ((16 ^ n : ℤ) : ℚ) from (div_lt_iff₀ (by positivity)).2 (by push_cast; linarith))
    rw [abs_of_nonneg (by positivity), ← z]; gcongr; linarith
  rw [if_pos c]; by_cases d : ⌊256 * x⌋ < -25345; · simp [straight_zero d]
  have : (-25345 : ℚ) ≤ ⌊256 * x⌋ ∧ (⌊256 * x⌋ : ℚ) ≤ 4096 := by norm_cast; omega
  have l : |x| ≤ 100 := abs_le.2 ⟨by linarith, by linarith⟩
  refine (mul_le (A := 101) (B := 2 ^ 20 * 2 ^ 30 * 1) ((centre_le (by positivity)).trans (by split_ifs <;> linarith)) ?_).trans (by norm_num)
  unfold straight; cases f : segments.find? _ with
  | none => simp
  | some s =>
    have := (show ∀ s ∈ segments, s.root ≤ 2 ^ 19 ∧ s.slope ≤ 2 ^ 30 by decide +kernel) s (List.mem_of_find?_eq_some f)
    rw [Option.elim, div_eq_mul_inv]
    exact mul_le (mul_le (by norm_cast; rw [abs_le]; omega) (by exact_mod_cast this.2)) ((abs_of_pos (by positivity)).trans_le (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)))
theorem exists_step (h : -2 ^ 404 ≤ x ∧ x < 2 ^ 405) : ∃ j < 1069, let a := stepStarts.getD j 0; let b : ℤ := (stepStarts.tail ++ [2 ^ 405]).getD j 0; let c := (0 :: sigmoidSteps.map (coded ·.2)).getD j 0
    a ≤ x ∧ x < b ∧ -2 ^ 404 ≤ a ∧ b ≤ 2 ^ 405 ∧ 0 ≤ c ∧ c ≤ 2 ^ 133 := by
  have n := steps_sorted.1; have l : Nat.findGreatest (stepStarts.getD · 0 ≤ x) 1068 ≤ 1068 := Nat.findGreatest_le _
  have p := Nat.findGreatest_spec (P := (stepStarts.getD · 0 ≤ x)) (Nat.zero_le 1068) (by have := h.1; norm_num [stepStarts] at this ⊢; exact this); have q := Nat.findGreatest_is_greatest (P := (stepStarts.getD · 0 ≤ x)) (n := 1068) (Nat.lt_succ_self _)
  have all (l : List ℤ) (P : ℤ → Prop) (h : ∀ a ∈ 0 :: l, P a) (j) : P (l.getD j 0) := h _ (by rw [List.getD_eq_getElem?_getD]; cases g : l[j]?; exacts [.head _, .tail _ (List.mem_of_getElem? g)])
  generalize Nat.findGreatest (stepStarts.getD · 0 ≤ x) 1068 = j at *
  refine ⟨j, by omega, p, ?_, all _ (-2 ^ 404 ≤ ·) (by decide +kernel) j, all _ (· ≤ 2 ^ 405) (by decide +kernel) j, all _ (fun c => 0 ≤ c ∧ c ≤ 2 ^ 133) (by decide +kernel) j⟩
  simp only [stepStarts, List.tail_cons, List.getD_cons_succ, not_le] at q ⊢
  rcases l.eq_or_lt with rfl | l
  · rw [List.getD_append_right _ _ _ _ (by simp [n])]; have := h.2; norm_num [n] at this ⊢; exact this
  · rw [List.getD_append _ _ _ _ (by simpa [n])]; exact q l
theorem chosen_is (h : 0 < Z.experts) : chosen Z w X < Z.experts ∧ (∀ k < Z.experts, logit Z w X k ≤ logit Z w X (chosen Z w X)) ∧ ∀ k < chosen Z w X, logit Z w X k < logit Z w X (chosen Z w X) := by
  obtain ⟨c, m, t⟩ := exists_max_image (range Z.experts) (logit Z w X) ⟨0, mem_range.2 h⟩
  have l : chosen Z w X < (List.range Z.experts).length := List.findIdx_lt_length.2 ⟨c, by simpa using m, by simpa using t⟩
  have p := (List.findIdx_eq l).1 rfl
  simp only [List.getElem_range, List.length_range, decide_eq_true_eq, decide_eq_false_iff_not, not_forall, not_le] at l p
  exact ⟨l, p.1, fun k hk => have ⟨j, a, b⟩ := p.2 k hk; b.trans_le (p.1 j a)⟩
/-- What a seat lacks of the best logit. -/
def gap (Z : Frame) (w : Layer) (X : ℕ → ℚ) (j : ℕ) : ℚ := if j < Z.experts then logit Z w X (chosen Z w X) - logit Z w X j else 0
variable {B} (hZ : Z.ok B) (hw : Plain Z w) (hX : ∀ d, Short (X d))
include hZ hw hX
theorem second_le (key l) : Grid 547 (line Z.width (second Z w X) (w key) l) ∧ |line Z.width (second Z w X) (w key) l| ≤ 2 ^ 270 := line_le hZ.2.1 hw.norms.2 hX (hw.short _) (hw.short _) l
theorem gap_fits (j) : marginEntry.Fits (gap Z w X j) := by
  have p (k) := abs_le.1 (second_le hZ hw hX "router" [k]).2; have := p j; have := p (chosen Z w X); have c := (chosen_is (w := w) (X := X) hZ.2.2.2.2.2.2.2.1).2.1 j
  have : 0 ≤ gap Z w X j ∧ gap Z w X j ≤ 2 ^ 271 := by unfold gap logit at *; split_ifs with h; exacts [⟨sub_nonneg.2 (c h), by linarith⟩, by simp]
  exact ⟨(abs_of_nonneg this.1).trans_le (this.2.trans (show _ ≤ 2 ^ (274 : ℤ) by norm_num)), fun _ => .inr this.1⟩
/-- The step, and the fields best, under, over, sigmoid, the norm's factor and ties, if dense is 0 or 1. -/
theorem route_is (hd : Switched w) : ∃ (j : ℕ) (a b c s f t : ℤ), let top := logit Z w X (chosen Z w X); let lifted : ℚ := top + w "dense" [0, 0] * 2 ^ 271
    (j < 1069 ∧ (0 ≤ a ∧ a < 2 ^ 832) ∧ (0 ≤ b ∧ b < 2 ^ 832) ∧ (0 ≤ c ∧ c < 2 ^ 832) ∧ (0 ≤ s ∧ s ≤ 2 ^ 133) ∧ (0 ≤ s * f ∧ s * f < 2 ^ 448) ∧ 0 ≤ t ∧ t < 2 ^ 256) ∧
    a / 2 ^ 547 - 2 ^ 271 = top ∧ (b : ℚ) / 2 ^ 547 = lifted - stepStarts.getD j 0 / 2 ^ 133 ∧ (c + 1 : ℚ) / 2 ^ 547 = ((stepStarts.tail ++ [2 ^ 405]).getD j 0 : ℤ) / 2 ^ 133 - lifted ∧
    s = (0 :: sigmoidSteps.map (coded ·.2)).getD j 0 ∧ share Z w X = s / 2 ^ 133 ∧ factor Z (w "numbers2") X = f / 2 ^ 148 ∧
    spell (fun k => if gap Z w X k = 0 then 1 else 0) 0 (Z.seat.top + 1) = 2 ^ chosen Z w X * (1 + 2 * t) := by
  obtain ⟨⟨n, g⟩, l⟩ := second_le hZ hw hX "router" [chosen Z w X]
  obtain ⟨d, hd, d0⟩ : ∃ d : ℤ, w "dense" [0, 0] = d ∧ (d = 0 ∨ d = 1) := hd.elim (fun _ => ⟨0, by simpa, .inl rfl⟩) fun _ => ⟨1, by simpa, .inr rfl⟩
  obtain ⟨m, k, -, -, ⟨-, m1, k0⟩, fa, -⟩ := factor_is hZ.2.1 hw.norms.2 hX
  have c := chosen_is (w := w) (X := X) hZ.2.2.2.2.2.2.2.1; have := hZ.2.2.2.2.2.2.2.2.1
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt (show chosen Z w X < Z.seat.top + 1 by simp; omega)
  have bits : Bits (fun k => if gap Z w X k = 0 then 1 else 0) 600 := fun _ _ => by dsimp only; split_ifs <;> simp
  have t := bits.spell (chosen Z w X + 1) r (by simp at hr; omega); have := two_pow_le (show r ≤ 256 by simp at hr; omega)
  rw [g, abs_le] at l
  obtain ⟨j, hj, p, q, p', q', s⟩ := exists_step (x := (n / 2 ^ 547 + d * 2 ^ 271) * 2 ^ 133) (by rcases d0 with rfl | rfl <;> push_cast <;> constructor <;> linarith)
  have sg := sigmoid_eq hj p q; have := mul_le_mul s.2 (mul_le_mul (show (m : ℤ) ≤ 2 ^ 14 by omega) (two_pow_le k0) (by positivity) (by positivity)) (by positivity) (by positivity)
  simp only [share, logit, g, hd, sg]
  refine ⟨j, n + 2 ^ 818, n + d * 2 ^ 818 - stepStarts.getD j 0 * 2 ^ 414, (stepStarts.tail ++ [2 ^ 405]).getD j 0 * 2 ^ 414 - n - d * 2 ^ 818 - 1, _, m * 2 ^ k, _, ?_, by push_cast; ring, by push_cast; ring, by push_cast; ring, rfl, rfl,
    by simpa using fa, by rw [hr, add_right_comm, spell_add, spell_succ, spell, sum_eq_zero fun k m => by simp [gap, (mem_range.1 m).trans c.1, sub_eq_zero, (c.2.2 k (mem_range.1 m)).ne'], if_pos (by simp [gap]), zero_add, zero_add, mul_add, ← mul_assoc, ← pow_succ]⟩
  generalize List.getD _ j _ = A at p p' ⊢; generalize List.getD (_ ++ _) j _ = A' at q q' ⊢
  have : -2 ^ 817 ≤ n ∧ n ≤ 2 ^ 817 ∧ A * 2 ^ 414 ≤ n + d * 2 ^ 818 ∧ n + d * 2 ^ 818 < A' * 2 ^ 414 := by qify; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact ⟨hj, by omega, by omega, by omega, s, ⟨mul_nonneg s.1 (by positivity), by omega⟩, by omega⟩
theorem routed_le (hd : Switched w) (key n) : Grid 680 (routedSum Z w X key n) ∧ |routedSum Z w X key n| ≤ 2 ^ 270 := by
  obtain ⟨_, _, _, _, s, _, _, ⟨-, -, -, -, l, -⟩, -, -, -, -, h, -⟩ := route_is hZ hw hX hd
  have : (0 : ℚ) ≤ s ∧ (s : ℚ) ≤ 2 ^ 133 := by exact_mod_cast l
  refine ⟨.sum fun d _ => ((normed_grid hZ.2.1 hw.norms.2 hX (hw.short _) d).mul ⟨s, h⟩).mul (hw.short ..).1, ?_⟩
  simp only [routedSum, mul_assoc]
  exact (normed_sum_le hZ.2.1 hw.norms.2 hX (hw.short _) fun _ _ => mul_le (A := 1) (abs_le.2 ⟨by linarith, by linarith⟩) (hw.short ..).2).trans (by norm_num)
end KL.Bf16
