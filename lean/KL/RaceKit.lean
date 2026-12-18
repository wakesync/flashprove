-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RaceKit.lean: stairs and margins in integers. -/
import KL.Race
import KL.SpecTotal
namespace KL.Ends
open Finset Spec
variable {b : ℕ → ℤ} {w r n m s : ℕ} {x : ℤ} {l : List ℕ}
def tally (b : ℕ → ℤ) (f n : ℕ) : ℤ := ∑ k ∈ range n, b (f + k)
theorem weigh_ones {f} : weigh b f (.replicate n 1) = tally b f n := by simpa [tally] using weigh_range (b := b) (fun _ => 1) n f
theorem tally_le (h : Bits b w) (f n) (k : f + n ≤ w ∨ n = 0 := by omega) : 0 ≤ tally b f n ∧ tally b f n ≤ n := Bits.sum fun i hi => h _ (by omega)
theorem tally_zero (h : Bits b w) {f} (k : f + n ≤ w ∨ n = 0) : tally b f n = 0 ↔ ∀ i < n, b (f + i) = 0 := by
  rw [tally, sum_eq_zero_iff_of_nonneg fun i hi => (h.le (by have := mem_range.1 hi; omega)).1]; simp
theorem tally_full (h : Bits b w) {f} (k : f + n ≤ w) : tally b f n = n ↔ spell b f n = 2 ^ n - 1 := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have := ih (by omega); have := tally_le h f n; have := h.spell f n
    rw [spell_succ, pow_succ, show tally b f (n + 1) = tally b f n + b (f + n) from sum_range_succ ..]; rcases h (f + n) (by omega) with g | g <;> rw [g] <;> omega
def climbed (b : ℕ → ℤ) : ℕ → ℕ → List ℕ → ℤ
  | _, _, [] => 0
  | m, s, a :: l => 2 ^ s * spell b m a + climbed b (m + a) (s + 1) l
/-- The rest lies in n planes from r on, the marks from m on. -/
def Stairs (b : ℕ → ℤ) (r n : ℕ) : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | m, s, a :: l => prime ∣ (a - tally b m a) * (tally b (m + a) l.sum + tally b (r + s) (n - s)) ∧ Stairs b r n (m + a) (s + 1) l
def stairRest : List ℕ → ℕ → ℤ → ℤ
  | [], _, x => x
  | a :: l, s, x => stairRest l (s + 1) (x - 2 ^ s * stairSteps a s x)
def fullest : List ℕ → ℕ → ℤ
  | [], _ => 0
  | a :: l, s => 2 ^ s * (2 ^ a - 1) + fullest l (s + 1)
theorem climbed_le (h : Bits b w) (k : m + l.sum ≤ w) : 0 ≤ climbed b m s l ∧ climbed b m s l ≤ fullest l s := by
  induction l generalizing m s with
  | nil => simp [climbed, fullest]
  | cons a l ih =>
    rw [List.sum_cons] at k
    have := ih (m := m + a) (s := s + 1) (by omega); have g := h.spell m a; have p := two_pow_pos s
    have := mul_nonneg p.le g.1; have := mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt g.2) p.le
    unfold climbed fullest; omega
theorem climbed_zero (h : ∀ i < l.sum, b (m + i) = 0) : climbed b m s l = 0 := by
  induction l generalizing m s with
  | nil => rfl
  | cons a l ih =>
    rw [List.sum_cons] at h
    rw [climbed, ih fun i hi => add_assoc m a i ▸ h _ (by omega), spell, sum_eq_zero fun i hi => by rw [h i (by have := mem_range.1 hi; omega), mul_zero]]; simp
/-- **The rules leave one setting.** -/
theorem Stairs.forced (h : Bits b w) (hw : w ≤ 2 ^ 10) (k : m + l.sum ≤ w) (k' : r + n ≤ w) (H : Stairs b r n m s l) (e : x = spell b r n + climbed b m s l) :
    (∀ i < l.sum, b (m + i) = stairMark l s x i) ∧ spell b r n = stairRest l s x := by
  induction l generalizing m s x with
  | nil => simp [e, climbed, stairRest]
  | cons a l ih =>
    rw [List.sum_cons] at k
    have c := (climbed_le (s := s + 1) h (show m + a + l.sum ≤ w by omega)).1; have g := h.spell m a; have p := two_pow_pos s; have ρ := h.spell r n
    have t1 := tally_le h m a; have t2 := tally_le h (m + a) l.sum; have t3 := tally_le h (r + s) (n - s)
    rw [climbed] at e
    have : stairSteps a s x = spell b m a := by
      rcases never H.1 (A := 2 ^ 10) (B := 2 ^ 11) (by rw [abs_le]; omega) (by rw [abs_le]; omega) with z | z
      · have := (tally_full h (by omega)).1 (show tally b m a = a by omega)
        exact (min_eq_right (Int.le_ediv_of_mul_le p (by rw [← this, mul_comm]; omega))).trans this.symm
      · rw [climbed_zero ((tally_zero h (by omega)).1 (by omega))] at e
        have : spell b r n < 2 ^ s := by
          rcases le_total n s with q | q; · exact ρ.2.trans_le (two_pow_le q)
          rw [← Nat.add_sub_cancel' q, spell_add, show spell b (r + s) (n - s) = 0 from sum_eq_zero fun i hi => by rw [(tally_zero h (by omega)).1 (show tally b (r + s) (n - s) = 0 by omega) i (mem_range.1 hi), mul_zero]]
          simpa using (h.spell r s).2
        rw [stairSteps, (floor_eq (q := spell b m a) (by omega) ρ.1 this).1]; omega
    have j := ih (x := x - 2 ^ s * stairSteps a s x) (by omega) H.2 (by rw [this]; omega)
    refine ⟨fun i hi => ?_, j.2⟩
    rw [List.sum_cons] at hi; unfold stairMark; split_ifs with q
    exacts [this ▸ h.bit_spell q, by rw [← j.1 _ (by omega)]; congr 1; omega]
theorem stair_low (h : 0 ≤ x ∧ x < 2 ^ s) : (∀ i, stairMark l s x i = 0) ∧ stairRest l s x = x := by
  induction l generalizing s with
  | nil => exact ⟨fun _ => rfl, rfl⟩
  | cons a l ih =>
    have : stairSteps a s x = 0 := by have := two_pow_pos a; rw [stairSteps, Int.ediv_eq_zero_of_lt h.1 h.2]; omega
    have j := ih (s := s + 1) (by rw [pow_succ]; omega)
    simp [stairMark, stairRest, this, j, bit]
theorem steps_le (h : 0 ≤ x) (a s) : let k := stairSteps a s x; (0 ≤ k ∧ k < 2 ^ a) ∧ (0 ≤ 2 ^ s * k ∧ 2 ^ s * k ≤ x) ∧ (k = 2 ^ a - 1 ∨ x - 2 ^ s * k < 2 ^ s) := by
  intro k
  have p := two_pow_pos s; have := two_pow_pos a; have := Int.ediv_nonneg h p.le; have := Int.mul_ediv_self_le (x := x) p.ne'; have := Int.lt_mul_ediv_self_add (x := x) p
  have g : 0 ≤ k ∧ k ≤ x / 2 ^ s ∧ k < 2 ^ a ∧ (k = 2 ^ a - 1 ∨ k = x / 2 ^ s) := by simp only [k, stairSteps]; omega
  exact ⟨by omega, ⟨mul_nonneg p.le g.1, (mul_le_mul_of_nonneg_left g.2.1 p.le).trans (by omega)⟩, g.2.2.2.imp_right fun e => by rw [e]; omega⟩
theorem rest_le (h : 0 ≤ x) : (0 ≤ stairRest l s x ∧ stairRest l s x ≤ x) ∧ (stairRest l s x < 2 ^ (s + l.length) ∨ stairRest l s x = x - fullest l s) := by
  induction l generalizing s x with
  | nil => simp [stairRest, fullest, h]
  | cons a l ih =>
    obtain ⟨-, u, v⟩ := steps_le h a s
    have j := ih (s := s + 1) (x := x - 2 ^ s * stairSteps a s x) (by omega); have := two_pow_le (show s ≤ s + 1 + l.length by omega)
    rw [stairRest, fullest, List.length_cons, show s + (l.length + 1) = s + 1 + l.length by omega]
    rcases v with v | v; exacts [by rw [← v]; omega, by omega]
theorem mark_bits (l s x n) : Bits (stairMark l s x) n := fun i hi => by
  clear hi; induction l generalizing s x i with
  | nil => exact .inl rfl
  | cons a l ih => unfold stairMark; split_ifs; exacts [bit_bits _ _ i i.lt_succ_self, ih ..]
/-- The honest planes keep the rules. -/
theorem Stairs.fill (B : ∀ w, Bits b w) (h : 0 ≤ x) (M : ∀ i < l.sum, b (m + i) = stairMark l s x i) (R : spell b r n = stairRest l s x) : Stairs b r n m s l ∧ x = spell b r n + climbed b m s l := by
  induction l generalizing m s x with
  | nil => simp [Stairs, climbed, R, stairRest]
  | cons a l ih =>
    obtain ⟨t, u, v⟩ := steps_le h a s
    rw [List.sum_cons] at M
    have later (i) (hi : i < l.sum) : b (m + a + i) = stairMark l (s + 1) (x - 2 ^ s * stairSteps a s x) i := by rw [add_assoc, M _ (by omega), stairMark, if_neg (by omega), Nat.add_sub_cancel_left]
    have j := ih (by omega) later R
    have e : spell b m a = stairSteps a s x := (spell_congr (first' := 0) fun i hi => by rw [M i (by omega), stairMark, if_pos hi, zero_add]).trans ((spell_bit ..).trans (Int.emod_eq_of_lt t.1 t.2))
    refine ⟨⟨?_, j.1⟩, by rw [climbed, e]; omega⟩
    rcases v with v | v
    · rw [(tally_full (B _) le_rfl).2 (e.trans v)]; simp
    have z := stair_low (l := l) (s := s + 1) (x := x - 2 ^ s * stairSteps a s x) (by rw [pow_succ]; omega)
    rw [(tally_zero (B _) (.inl le_rfl)).2 fun i hi => (later i hi).trans (z.1 i), (tally_zero (f := r + s) (B _) (.inl le_rfl)).2 fun i hi => ?_]; · simp
    rw [add_assoc, (B _).bit_spell (n := n) (by omega) le_rfl, R, stairRest, z.2, ← bit_div, Int.ediv_eq_zero_of_lt (by omega) v]; simp [bit]
theorem margin_div {k : ℕ} {z y : ℤ} : (2 ^ k * (z + 1) - 1 - y) / 2 ^ k = z - y / 2 ^ k := by
  have p := two_pow_pos k; have := Int.emod_nonneg y p.ne'; have := Int.emod_lt_of_pos y p
  exact (floor_eq (r := 2 ^ k - 1 - y % 2 ^ k) (by linear_combination Int.mul_ediv_add_emod y (2 ^ k)) (by omega) (by omega)).1
theorem scaled_div (x : ℤ) (k) : x / 2 ^ (k - 6) * 2 ^ (6 - k) / 2 ^ 6 = x / 2 ^ k := by
  rcases le_total k 6 with h | h <;> obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le h
  · rw [Nat.sub_eq_zero_of_le h, e, Nat.add_sub_cancel_left, pow_add, Int.mul_ediv_mul_of_pos_left _ _ (two_pow_pos j)]; simp
  · rw [Nat.sub_eq_zero_of_le h, e, Nat.add_sub_cancel_left, pow_zero, mul_one, Int.ediv_ediv_of_nonneg (by positivity), pow_add, mul_comm]
theorem fall_le : ∀ i < 161, (∀ k < 8, 0 ≤ fall i k) ∧ ∑ k ∈ range 8, fall i k = 4096 := by decide +kernel
theorem logs_le {f} (h : Bits b w) (k : f + 40 ≤ w) : 0 ≤ weigh b f logs ∧ weigh b f logs ≤ 1422 := weigh_le h logs k
theorem depth_bits (low d n) : Bits (Manner.depthMark low d) n := fun k _ => by unfold Manner.depthMark; split_ifs; exacts [.inl rfl, .inr rfl, mark_bits _ _ _ _ k k.lt_succ_self]
theorem weighed_le {i} (hi : i < 161) {f : ℕ → ℤ} {lo hi' : ℤ} (h : ∀ k < 8, lo ≤ f k ∧ f k ≤ hi') : 4096 * lo ≤ ∑ k ∈ range 8, fall i k * f k ∧ ∑ k ∈ range 8, fall i k * f k ≤ 4096 * hi' := by
  rw [← (fall_le i hi).2, sum_mul, sum_mul]
  exact ⟨sum_le_sum fun k m => mul_le_mul_of_nonneg_left (h k (mem_range.1 m)).1 ((fall_le i hi).1 k (mem_range.1 m)), sum_le_sum fun k m => mul_le_mul_of_nonneg_left (h k (mem_range.1 m)).2 ((fall_le i hi).1 k (mem_range.1 m))⟩
end KL.Ends
