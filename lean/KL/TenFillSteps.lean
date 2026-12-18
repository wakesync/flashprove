-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenFillSteps.lean: the neurons' table can be filled, and a curve's size from the ends of its cells (after IntsFillSteps). -/
import KL.TenCurve
namespace KL.Ten
open Finset Function Spec
open Ints hiding size Greedy fits stepRules stepValue neurons value_plus value_minus steps_none steps_greedy greedy_zero steps_fill cells
variable {W : World} {e : Env} {t : Cell} {q : ℕ → ℤ} {z x : ℤ} {n last : ℕ} {S : Steps}

theorem steps_greedy : ∀ l first z, fits n last first l → 0 ≤ z → left l z < 2 ^ n → (∀ k < n, q k = bit (left l z) k) → (∀ k, first + k < last → q (first + k) = stepBit l z k) → size q n first l = z ∧ Greedy q n first l
  | [], _, z, _, h0, h1, a, _ => ⟨(spell_congr fun k m => by rw [zero_add, a k m]; rfl).trans ((spell_bit z n).trans (Int.emod_eq_of_lt h0 h1)), trivial⟩
  | (bits, step) :: more, first, z, f, h0, h1, a, b => by
    simp only [fits, decide_eq_true_eq] at f
    simp only [left, stepBit] at a b h1
    have p := two_pow_pos bits; have r := two_pow_pos step
    have d := Int.mul_ediv_add_emod z (2 ^ step); have := Int.emod_nonneg z r.ne'; have := Int.emod_lt_of_pos z r; have := Int.ediv_nonneg h0 r.le
    have T : taken bits step z = min (z / 2 ^ step) (2 ^ bits - 1) := rfl
    have := mul_le_mul_of_nonneg_left (show taken bits step z ≤ z / 2 ^ step by omega) r.le; have := mul_nonneg r.le (show 0 ≤ taken bits step z by omega)
    have c (k) (m : first + bits + k < last) : q (first + bits + k) = stepBit more (z - 2 ^ step * taken bits step z) k := by rw [add_assoc, b _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
    have ih := steps_greedy more _ _ f.2.2.2.2.2 (by omega) h1 a c
    refine ⟨by rw [size, ih.1, (spell_congr fun k m => by rw [b k (by omega), if_pos m, zero_add]).trans (spell_bit (taken bits step z) bits), Int.emod_eq_of_lt (by omega) (by omega)]; ring, ?_, ih.2⟩
    rcases (by omega : taken bits step z = z / 2 ^ step ∨ taken bits step z = 2 ^ bits - 1) with u | u
    · have lt : z - 2 ^ step * taken bits step z < 2 ^ step := by rw [u]; omega
      have v := steps_none (by omega) more _ f.2.2.2.2.2 (lt.trans_le (two_pow_le f.2.2.1))
      exact .inl ⟨fun k _ => by rw [c k (by omega), v.2], fun k _ => by rw [a _ (by omega), v.1, bit, Int.ediv_eq_zero_of_lt (by omega) (lt.trans_le (two_pow_le (by omega)))]; rfl⟩
    · exact .inr fun k m => by rw [b k (by omega), if_pos m, u]; exact (show ∀ b ≤ 30, ∀ k < b, bit (2 ^ b - 1) k = 1 by decide +kernel) _ (by omega) k m
theorem greedy_zero {σ : ℤ} (h1 : ∀ k, t.bits W e k - t.bits W e n = σ * q k) (h2 : ∀ k, 1 - t.bits W e n - t.bits W e k = σ * (1 - q k)) : ∀ l first, Greedy q n first l → Zero (stepRules t n first l) W e
  | [], _, _ => zero_nil
  | (bits, step) :: more, first, g => by
    simp only [stepRules, zero_cons, Ex.val_mul, Ex.val_add, Ex.val_upTo, Ex.val_sub, Cell.val_plane, Ex.val_one, h1, h2, ← mul_sum]
    refine ⟨?_, greedy_zero h1 h2 more _ g.2⟩
    rcases g.1 with z | z
    · rw [sum_eq_zero fun k m => z.1 k (mem_range.1 m), sum_eq_zero fun k m => z.2 k (mem_range.1 m)]; simp
    · rw [sum_eq_zero (f := fun k => 1 - q (first + k)) fun k m => by rw [z k (mem_range.1 m), sub_self]]; simp
theorem steps_fill (ok : S.ok) (h : ∀ k < S.planes, t.bits W e k = S.plane x k) (hx : left S.stages (if x < 0 then -1 - x else x) < 2 ^ S.left) :
    Zero (stepRules t S.left (S.left + 1) S.stages) W e ∧ (stepValue t S.left (S.left + 1) S.stages).val W e = x := by
  have l := S.left_lt
  have g {q z} (h0 h1) (h : ∀ k < S.planes, q k = S.size z k) := steps_greedy (q := q) S.stages _ z (of_decide_eq_true ok).2.2.2.2.2 h0 h1 (fun k m => by rw [h k (by omega), Steps.size, if_pos m])
    fun k m => by rw [h _ m, Steps.size, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  have s := h _ l
  simp only [Steps.plane, show ∀ z, S.size z S.left = 0 by simp [Steps.size]] at h s; split_ifs at h s hx
  · have g := g (q := fun k => 1 - t.bits W e k) (z := -1 - x) (by omega) hx fun k m => by rw [h k m, sub_sub_cancel]
    exact ⟨greedy_zero (σ := -1) (by simp [s]) (by simp [s]) _ _ g.2, by rw [value_minus s, g.1]; ring⟩
  · have g := g (by omega) hx h
    exact ⟨greedy_zero (σ := 1) (by simp [s]) (by simp [s]) _ _ g.2, by rw [value_plus s, g.1]⟩
def Steps.fields (S : Steps) (c : ℕ → ℕ → ℤ) (x up : ℤ) : List (ℕ × ℤ) := singles S.planes (S.plane x) [(S.shift, (S.curve c x * up + 2 ^ (S.shift - 1)) % 2 ^ S.shift)]
theorem neurons_fill (ok : S.ok) {B : Batch} {i l half} {u j : Ix} {gate times : Ex} {coef c U} (hl : vals e (B.token ++ [u, j]) = l) (h : Laid W ⟨.cell, i, half ++ "neurons"⟩ l (S.fields c x U))
    (hc : ∀ f < 3, ∀ k ≤ S.planes, (coef f k).val W e = c f k) (hG : 96 * gate.val W e = (1 + times.val W e) * x)
    (ha : W ⟨.cell, i, half ++ "a"⟩ l = S.form (c 0) (S.plane x)) (hb : W ⟨.cell, i, half ++ "b"⟩ l = S.form (c 1) (S.plane x))
    (hs : W ⟨.cell, i, half ++ "s"⟩ l = S.curve c x) (hu : W ⟨.cell, i, half ++ "u"⟩ l = U) (hh : W ⟨.cell, i, half ++ "h"⟩ l = S.neuron c x U)
    (hx : left S.stages (if x < 0 then -1 - x else x) < 2 ^ S.left) (hn : |S.neuron c x U| ≤ 2 ^ 94) : (neurons B i half u j gate S coef times).own.At W e := by
  obtain ⟨p, s⟩ := spells_singles h.2 (S.plane_bits _ _)
  replace s := spell_mod s
  simp only [zero_add] at p s
  subst hl
  have st := steps_fill (t := cell i (half ++ "neurons") (B.token ++ [u, j])) ok p hx
  have f (f) (hf : f < 3) : (coef f 0).val W e + ∑ k ∈ range S.planes, (coef f (k + 1)).val W e * planes W ⟨.cell, i, half ++ "neurons"⟩ (vals e (B.token ++ [u, j])) k = S.form (c f) (S.plane x) :=
    congrArg₂ _ (hc f hf 0 (by omega)) (sum_congr rfl fun k m => by rw [p k (mem_range.1 m), hc f hf _ (mem_range.1 m)])
  refine tab_of h.1 ?_ (whole_of (hh ▸ hn))
  simp only [zero_cons, st.1, st.2, and_true, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_ofNat, Ex.val_one, val_held, ixs_cell, val_pow2, Ex.val_upTo, Cell.val_plane, Cell.val_number, bits_cell,
    ha, hb, hs, hu, hh, f 0 (by omega), f 1 (by omega), f 2 (by omega), s]
  exact ⟨dvd_eq hG, dvd_eq rfl, dvd_eq rfl, dvd_eq rfl, dvd_eq (eq_sub_of_add_eq (Int.mul_ediv_add_emod ..))⟩

def largestOf (l : List ℤ) : ℤ := l.foldr max 0
theorem le_largestOf : ∀ {l : List ℤ}, x ∈ l → x ≤ largestOf l
  | _, .head _ => le_max_left ..
  | _, .tail _ m => (le_largestOf m).trans (le_max_right ..)
def piece (G : Group) (sign lag slope lift whole : ℤ) : ℤ := sign * (whole - lag) * slope + (sign * (G.half * whole + lift) + G.base)
def reached (stages : List (ℕ × ℕ)) (R : ℤ) : List (ℤ × ℤ) := ((cells stages R).filter (·.1 ≤ R)).map fun q => (q.1, min q.2 R)
/-- The curve's largest size up to R, less steep times the upper bits of x. Without the bits under the cut, it is linear within a cell. -/
def Group.peak (G : Group) (stages : List (ℕ × ℕ)) (R : ℤ) (steep : ℤ := 0) : ℤ := (∑ k ∈ range G.cut, |G.long.getD (G.cut - k) 0|) + largestOf ((reached stages R).flatMap fun q =>
  let form (c : List ℤ) := c.headD 0 + weigh (stepBit stages q.1) 0 c.tail; let lag := form G.lag; let slope := form G.slope; let lift := form G.lift
  [(-1, G.long.headD 0), (1, 0)].flatMap fun s => [q.1, q.2].map fun z => let w := z / 2 ^ G.cut; |piece G s.1 lag (s.1 * slope - s.2) lift w| - steep * w)
theorem Group.le_steep (G : Group) (ok : S.ok) {R steep} (hx : |x| ≤ R) (hs : 0 ≤ steep) : |G.curve S.stages x| ≤ G.peak S.stages R steep + steep * (|x| / 2 ^ G.cut) := by
  have top : (if x < 0 then -1 - x else x) ≤ R := by rw [abs_le] at hx; omega
  obtain ⟨q, m, a, b, c⟩ : ∃ q ∈ reached S.stages R, q.1 ≤ (if x < 0 then -1 - x else x) ∧ (if x < 0 then -1 - x else x) ≤ q.2 ∧ stepBit S.stages (if x < 0 then -1 - x else x) = stepBit S.stages q.1 :=
    have ⟨_, q, m, _, a, b, c⟩ := cell_of _ _ _ R (of_decide_eq_true ok).2.2.2.2.2 (by omega) top
    ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨m, decide_eq_true (a.trans top)⟩), a, le_min b top, c⟩
  have p (z) (hz : z ∈ [q.1, q.2]) : _ ≤ G.peak S.stages R steep := add_le_add_right
    (le_largestOf (List.mem_flatMap.2 ⟨q, m, List.mem_flatMap.2 ⟨(if x < 0 then -1 else 1, if x < 0 then G.long.headD 0 else 0), by split_ifs <;> simp, List.mem_map_of_mem hz⟩⟩)) _
  have e (s l k v w w') : piece G s l k v w' = piece G s l k v w + (s * k + s * G.half) * (w' - w) := by unfold piece; ring
  have u := p _ (.tail _ (.head _)); have v := p _ (.head _)
  have f : |G.under x| ≤ ∑ k ∈ range G.cut, |G.long.getD (G.cut - k) 0| := (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => by rcases bit_bits x _ k k.lt_succ_self with h | h <;> simp [h])
  have d := mul_le_mul_of_nonneg_left (Int.ediv_le_ediv (two_pow_pos G.cut) (show (if x < 0 then -1 - x else x) ≤ |x| by rw [abs_eq_max_neg]; omega)) hs
  have one {y d A M C : ℤ} (h : y ≤ C) (h' : y + d * M ≤ C) (a : 0 ≤ A) (b : A ≤ M) : y + d * A ≤ C := by rcases le_total 0 d with g | g <;> nlinarith
  replace a := sub_nonneg.2 (Int.ediv_le_ediv (two_pow_pos G.cut) a); replace b := sub_le_sub_right (Int.ediv_le_ediv (two_pow_pos G.cut) b) (q.1 / 2 ^ G.cut)
  dsimp only at u v; rw [e _ _ _ _ (q.1 / 2 ^ G.cut)] at u
  rw [curve, ← piece, c, e _ _ _ _ (q.1 / 2 ^ G.cut)]
  generalize piece .. = y at *; generalize _ + _ * G.half = k at *
  rw [add_sub, sub_le_iff_le_add, ← le_sub_iff_add_le'] at u v; rw [abs_le] at *
  exact ⟨by linarith [one (d := -k - steep) (neg_le.1 v.1) (by linarith) a b], by linarith [one (d := k - steep) v.2 (by linarith) a b]⟩
theorem Group.le_peak (G : Group) (ok : S.ok) {R} (hx : |x| ≤ R) : |G.curve S.stages x| ≤ G.peak S.stages R := by simpa using G.le_steep ok hx le_rfl
end KL.Ten
