-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CellsOk.lean: the rules of a curve in cells lay each integer from 0 on in one way. -/
import KL.CellsRules
import KL.IntsScan
import KL.IntsFillNorm
namespace KL.Ints.Cells
open Finset Function Spec Nemotron
section
variable (c : Cells) (G : ℕ)
def above (x : ℤ) : ℕ → ℤ := c.upper (c.code x) (c.gap x / 2 ^ (c.cell - 6)) (if x = 0 then 1 else 0)
def fields (x : ℤ) : List (ℕ × ℤ) := (G, c.gap x) :: singles (c.size + 1 + c.gates.length) (c.above x) []
end
variable {c : Cells} {G w : ℕ} {t : Cell} {W W' : World} {e : Env} {b : ℕ → ℤ} {x : ℤ}
theorem test_eq (y : ℕ) : test y = bit y := funext fun k => by
  rw [test, bit, show (y : ℤ) / 2 ^ k % 2 = (y / 2 ^ k % 2 : ℕ) by push_cast; rfl]; simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; split_ifs <;> omega
theorem weigh_none : ∀ l f, weigh (bit 0) f l = 0
  | [], _ => rfl
  | _ :: l, _ => by simp [weigh, weigh_none l, bit]
theorem quad_eq (ok : c.ok G) {y P : ℕ} (hy : ∀ k < c.size, b (G + k) = bit y k) (hP : y = 0 ∨ ∀ j < c.pins, b (c.cell + j) = bit P j) :
    (∑ a ∈ range c.size, weigh b G (c.row a) * b (G + a) + ∑ j ∈ range c.pins, weigh b G (c.row (c.size + j)) * b (c.cell + j) = c.base y + weigh (test P) 0 (c.slopes y)) ∧ c.units.length - weigh b G c.lengths = c.index y := by
  have f {l : List ℤ} (h : l.length ≤ c.size) : weigh b G l = weigh (bit y) 0 l := weigh_congr _ fun k m => by rw [hy k (by omega), zero_add]
  have r := (of_decide_eq_true ok).2.1
  simp only [base, slopes, index, weigh_range, test_eq, zero_add, f (l := c.lengths) le_rfl, and_true]
  congr 1 <;> refine sum_congr rfl fun k m => ?_ <;> rw [f (r _ (by have := mem_range.1 m; omega))]
  · rw [hy k (mem_range.1 m)]
  · rcases hP with rfl | h; exacts [by simp [weigh_none], by rw [h k (mem_range.1 m)]]
theorem parts (ok : c.ok G) : spell b 0 G = spell b 0 c.cell + 2 ^ c.cell * (spell b c.cell c.pins + 2 ^ c.pins * spell b (c.cell + c.pins) (G - (c.cell + c.pins))) := by
  have := (of_decide_eq_true ok).1
  have a := spell_add (b := b) (first := 0) c.cell (c.pins + (G - (c.cell + c.pins)))
  rwa [zero_add, spell_add c.pins, show c.cell + (_ + _) = G by omega] at a
theorem seen (ok : c.ok G) (h : Bits b w) (hw : G ≤ w) {l : List ℤ} (hl : l.length ≤ 6 + c.pins) : weigh b (c.cell - 6) l = weigh (bit (spell b 0 G / 2 ^ (c.cell - 6))) 0 l := weigh_congr _ fun k m => by
  have := (of_decide_eq_true ok).1
  rw [bit_div, zero_add, ← h.bit_spell (first := 0) (by omega), zero_add]
theorem lays (ok : c.ok G) (h : Bits (t.bits W e) w) (hw : c.width G ≤ w) (z : Zero (c.rules G t) W e) (hx : x = (c.argument G t).val W e) :
    (0 ≤ x ∧ x ≤ 2 ^ 61) ∧ spell (t.bits W e) 0 G = c.gap x ∧ ∀ k < c.size + 1 + c.gates.length, t.bits W e (G + k) = c.above x k := by
  obtain ⟨o, -, og, -, tr⟩ := of_decide_eq_true ok
  rw [width] at hw
  obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (h.spell G c.size).1; obtain ⟨P, hP⟩ := Int.eq_ofNat_of_zero_le (h.spell c.cell c.pins).1
  have y1 : y < 2 ^ c.size := by have := (h.spell G c.size).2; rw [hy] at this; exact_mod_cast this
  have p1 : P < 2 ^ c.pins := by have := (h.spell c.cell c.pins).2; rw [hP] at this; exact_mod_cast this
  have cy (k) (m : k < c.size) := hy ▸ h.bit_spell (first := G) m
  obtain ⟨q, ix⟩ := quad_eq ok cy (.inr fun j m => hP ▸ h.bit_spell (first := c.cell) m)
  have tr := of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 tr y (List.mem_range.2 y1)) P (List.mem_range.2 p1))
  have pa := parts (b := t.bits W e) ok
  values [rules, ← hx, Cell.val_form, q] at z
  obtain ⟨z1, z2, z3, -, z4⟩ := z
  values [argument, Cell.val_form, sub_right_comm _ (t.bits W e _), ix] at hx
  have a := abs_le.1 tr.1; have tr := tr.2 (zero_of_le z1 (by omega) (by omega))
  have le := weigh_le h (first := G) c.lengths (show G + c.size ≤ w by omega)
  have m := h (G + c.size) (by omega); have g := h.spell 0 G; have := two_pow_le o.2.2.1; have p := two_pow_pos c.cell; have low := h.spell 0 c.cell
  have s := abs_le.1 (abs_mul_le ((abs_of_pos p).trans_le (two_pow_le (m := 40) (by omega))) (y := c.index y - t.bits W e (G + c.size)) (B := 2 ^ 20) (by simp only [lo, hi] at o; rw [abs_le]; omega))
  have z3 := never (A := 1) (B := 2 ^ 61) z3 (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  have key : 0 ≤ x ∧ spell (t.bits W e) 0 G = c.gap x ∧ y = c.code x ∧ t.bits W e (G + c.size) = if x = 0 then 1 else 0 := by
    by_cases y0 : y = 0
    · have i : c.index y = c.units.length := by simp [index, y0, test_eq, weigh_none]
      rw [i] at hx
      have := mul_nonneg p.le (show 0 ≤ c.units.length - t.bits W e (G + c.size) by omega)
      have m : t.bits W e (G + c.size) = 0 := by omega
      rw [m, sub_zero] at hx this
      have u : c.unit x = none := List.getElem?_eq_none ((Int.le_toNat (Int.ediv_nonneg (by omega) p.le)).2 (Int.le_ediv_of_mul_le p (by linarith)))
      simp only [gap, code, u, Option.elim]; omega
    · obtain ⟨i, u⟩ := tr.resolve_left y0
      have hi := h.spell (c.cell + c.pins) (G - (c.cell + c.pins)); have := two_pow_le (n := G - (c.cell + c.pins)) (m := 41) (by omega)
      have sb : Bits (fun k => t.bits W e (G + k)) c.size := fun k m => h _ (by omega)
      have hi := (never (A := 20) (B := 2 ^ 41) z2 (by have := sb.sum; rw [abs_le]; omega) (by rw [abs_le]; omega)).resolve_left fun n => y0 (by
        rw [sum_eq_zero_iff_of_nonneg fun k m => (sb.le (mem_range.1 m)).1] at n
        rw [spell, sum_eq_zero fun k m => by rw [n k m, mul_zero]] at hy; omega)
      rw [hi, hP, mul_zero, add_zero] at pa
      have f := floor_eq (x := x - 1) (q := c.index y + P - t.bits W e (G + c.size)) (by rw [hx, pa]; ring) low.1 low.2
      have f0 := (floor_eq (x := 0 - 1) (q := -1) (r := 2 ^ c.cell - 1) (d := 2 ^ c.cell) (by ring) (by omega) (by omega)).1
      have n : ¬ x - 1 < 0 ∨ (x - 1) / 2 ^ c.cell < 0 := (em' _).imp_right (Int.ediv_neg_of_neg_of_pos · p)
      have n' : x = 0 → (x - 1) / 2 ^ c.cell = -1 := fun v => v ▸ f0
      have u : c.unit x = some (y, P) := by rw [unit, ← u]; congr 1; omega
      simp only [gap, code, u, Option.elim, f.2, pa, true_and]; omega
  refine ⟨by omega, key.2.1, fun k m => ?_⟩
  simp only [above, upper, ← key.2.1, ← key.2.2.1, ← key.2.2.2]
  split_ifs with k1 k2; · exact cy k k1
  · rw [k2]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show c.size + 1 ≤ k by omega)
  have og := og j (by omega); have z := z4 _ (List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩)
  have le := weigh_le h (first := c.cell - 6) (c.gates.getD j default).2 (by omega); have := h (G + (c.size + 1 + j)) (by omega)
  values [Cell.val_form, lo, hi] at z og
  have := never (A := 9) (B := 9) z (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  rw [Nat.add_sub_cancel_left, ← seen ok h (by omega) og.1]; omega
theorem forms (ok : c.ok G) (h : Bits (t.bits W e) w) (hw : c.width G ≤ w) (z : Zero (c.rules G t) W e) (hx : x = (c.argument G t).val W e) :
    ((c.stepOf G t).val W e = c.step x ∧ |c.step x| ≤ 2 ^ 16) ∧ ((c.factorOf G t).val W e = c.factor x ∧ |c.factor x| ≤ 2 ^ 16) ∧ t.bits W e (G + c.size) = if x = 0 then 1 else 0 := by
  obtain ⟨-, g, u⟩ := lays ok h hw z hx; have o := (of_decide_eq_true ok).1
  rw [width] at hw
  have a := weigh_le h (first := G) c.coarse (by omega); have d := weigh_le h (first := c.cell - 6) c.low (by omega); have f := weigh_le h (first := G) c.high (by omega)
  have s : c.step x = weigh (t.bits W e) G c.coarse := weigh_congr _ fun k m => by rw [u k (by omega), above, upper, if_pos (by omega), zero_add]
  have r : c.factor x = c.one + weigh (t.bits W e) (c.cell - 6) c.low + weigh (t.bits W e) G c.high := by
    rw [seen ok h (by omega) (by omega), g]; exact congrArg _ (weigh_congr _ fun k m => by rw [u k (by omega), zero_add, above])
  simp only [lo, hi] at o
  values [stepOf, factorOf, Cell.val_form, s, r, abs_le, true_and, u _ (show c.size < _ by omega), above, upper, lt_irrefl, if_false, if_true]; omega
theorem unique (ok : c.ok G) (h : Bits (t.bits W e) w) (h' : Bits (t.bits W' e) w) (hw : c.width G ≤ w) (z : Zero (c.rules G t) W e) (z' : Zero (c.rules G t) W' e)
    (hx : (c.argument G t).val W' e = (c.argument G t).val W e) {k} (hk : k < c.width G) : t.bits W' e k = t.bits W e k := by
  obtain ⟨-, g, u⟩ := lays ok h hw z rfl; obtain ⟨-, g', u'⟩ := lays ok h' hw z' hx.symm
  rw [width] at hw hk
  by_cases q : k < G
  · exact h.inj h' (g'.trans g.symm) (by omega) (by omega)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 q); rw [u j (by omega), u' j (by omega)]
/-- Past the window, or in a unit. -/
theorem either (ok : c.ok G) (h : 0 ≤ x) : c.code x = 0 ∧ c.gap x = x - 1 - 2 ^ c.cell * c.units.length ∧ 0 ≤ c.gap x ∧ x ≠ 0 ∨ ∃ P : ℕ, (c.code x, P) ∈ c.units ∧ x - 1 < 2 ^ c.cell * c.units.length ∧ c.gap x = (x - 1) % 2 ^ c.cell + 2 ^ c.cell * P ∧
    (0 ≤ c.gap x ∧ c.gap x < 2 ^ (c.cell + c.pins)) ∧ P < 2 ^ c.pins ∧ c.index (c.code x) + P = (x - 1) / 2 ^ c.cell + (if x = 0 then 1 else 0) ∧ c.base (c.code x) + weigh (test P) 0 (c.slopes (c.code x)) = 0 := by
  obtain ⟨o, -, -, ou, -⟩ := of_decide_eq_true ok; have p := two_pow_pos c.cell
  have f0 := (floor_eq (x := 0 - 1) (q := -1) (r := 2 ^ c.cell - 1) (d := 2 ^ c.cell) (by ring) (by omega) (by omega)).1
  have n : x = 0 ∧ (x - 1) / 2 ^ c.cell = -1 ∨ x ≠ 0 ∧ 0 ≤ (x - 1) / 2 ^ c.cell := (em _).imp (fun v => ⟨v, v ▸ f0⟩) fun v => ⟨v, Int.ediv_nonneg (by omega) p.le⟩
  rcases u : c.unit x with _ | ⟨y, P⟩ <;> simp only [gap, code, u, Option.elim, true_and]
  · have := List.getElem?_eq_none_iff.1 u; have := Int.mul_le_of_le_ediv p (show c.units.length ≤ (x - 1) / 2 ^ c.cell by omega)
    exact .inl ⟨by linarith, by omega⟩
  · have lt := (List.getElem?_eq_some_iff.1 u).1; have k := ou _ lt _ u; have := Int.lt_mul_of_ediv_lt p (show (x - 1) / 2 ^ c.cell < c.units.length by omega)
    have := Int.emod_nonneg (x - 1) p.ne'; have := Int.emod_lt_of_pos (x - 1) p
    have : (P : ℤ) + 1 ≤ 2 ^ c.pins := by exact_mod_cast k.2.1
    exact .inr ⟨P, List.mem_of_getElem? u, by linarith, rfl, ⟨by positivity, by rw [pow_add]; nlinarith⟩, k.2.1, by dsimp only at k; omega, k.2.2.2⟩
theorem far (ok : c.ok G) (h : 0 ≤ x) (g : 2 ^ (c.cell + c.pins) ≤ c.gap x ∨ 2 ^ c.cell * c.units.length < x) : c.step x = 0 ∧ x ≠ 0 ∧ c.gap x = x - 1 - 2 ^ c.cell * c.units.length := by
  rcases either ok h with k | ⟨P, k⟩; exacts [⟨by simp [step, stepAt, k.1, weigh_none], k.2.2.2, k.2.1⟩, by omega]
theorem listed (ok : c.ok G) (h : 0 < x) : c.step x * c.factor x ∈ 0 :: c.weights := by
  rcases either ok h.le with k | ⟨P, m, -, g, -⟩; · simp [step, stepAt, k.1, weigh_none]
  have s : (2 : ℤ) ^ c.cell = 2 ^ (c.cell - 6) * 64 := by rw [← Nat.sub_add_cancel (of_decide_eq_true ok).1.1, pow_add]; simp
  have p := two_pow_pos c.cell; have p' := two_pow_pos (c.cell - 6)
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg (Int.emod_nonneg (x - 1) p.ne') p'.le)
  have := Int.ediv_lt_of_lt_mul p' ((Int.emod_lt_of_pos (x - 1) p).trans_eq (s.trans (mul_comm ..)))
  refine .tail _ (List.mem_flatMap.2 ⟨_, m, List.mem_map.2 ⟨j, List.mem_range.2 (by omega), ?_⟩⟩)
  rw [step, factor, if_neg h.ne', g, ← hj]; congr 2
  generalize (x - 1) % _ = r; rw [s, mul_assoc, Int.add_mul_ediv_left _ _ p'.ne']
theorem fill (ok : c.ok G) (h : ∀ w, Bits (t.bits W e) w) (s : Spells (t.bits W e) 0 (c.fields G x)) (h0 : 0 ≤ x) (h1 : c.gap x < 2 ^ G) : Zero (c.rules G t) W e ∧ (c.argument G t).val W e = x := by
  obtain ⟨o, -, og, -⟩ := of_decide_eq_true ok; have k := either ok h0
  have g : spell _ 0 G = c.gap x := s.1 (by rcases k with k | ⟨_, k⟩ <;> dsimp only <;> omega) h1
  have gt (j) (m : j < c.gates.length) : let q := c.gates.getD j default; let f := q.1 + weigh (t.bits W e) (c.cell - 6) q.2; c.above x (c.size + 1 + j) = f / 2 ∧ 0 ≤ f ∧ f ≤ 3 := by
    have og := og j m; have := weigh_le (h _) (first := c.cell - 6) (c.gates.getD j default).2 le_rfl
    simp only [lo, hi] at og
    exact ⟨by rw [above, upper, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, seen ok (h _) le_rfl og.1, g], by omega⟩
  have u := (spells_singles s.2 fun j m => by
    by_cases q : j ≤ c.size
    · have := bit_bits (c.code x) _ j j.lt_succ_self; rw [above, upper]; split_ifs <;> omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show c.size + 1 ≤ j by omega); have := gt j (by omega); omega).1
  simp only [zero_add] at u
  have cy (j) (m : j < c.size) : t.bits W e (G + j) = bit (c.code x) j := by rw [u j (by omega), above, upper, if_pos m]
  have mk : t.bits W e (G + c.size) = if x = 0 then 1 else 0 := by rw [u _ (by omega), above, upper, if_neg (by omega), if_pos rfl]
  have pa := parts (b := t.bits W e) ok; have p := two_pow_pos c.cell
  suffices H : (c.argument G t).val W e = x ∧ ∑ a ∈ range c.size, weigh (t.bits W e) G (c.row a) * t.bits W e (G + a) + ∑ j ∈ range c.pins, weigh (t.bits W e) G (c.row (c.size + j)) * t.bits W e (c.cell + j) = 0 ∧
      (∑ k ∈ range c.size, t.bits W e (G + k) = 0 ∨ spell (t.bits W e) (c.cell + c.pins) (G - (c.cell + c.pins)) = 0) ∧ (x = 0 → spell (t.bits W e) 0 c.cell = 2 ^ c.cell - 1) by
    refine ⟨?_, H.1⟩
    values [rules, Cell.val_form, H.1, mk]
    refine ⟨H.2.1.symm ▸ dvd_zero _, dvd_or H.2.2.1, dvd_or (by omega), dvd_or ((em' (x = 0)).imp (if_neg ·) fun v => ?_), dvd_of (List.forall_mem_map.2 fun j m => ?_)⟩
    · rw [H.2.2.2 v, sub_self, zero_add]
      exact sum_eq_zero fun j m => by split_ifs with q <;> simp [cy j (mem_range.1 m), v, ← test_eq, test, q]
    · have m := List.mem_range.1 m; have := gt j m
      values [Cell.val_form, u _ (show c.size + 1 + j < _ by omega), mul_eq_zero]; omega
  values [argument, Cell.val_form, sub_right_comm _ (t.bits W e _), g]
  rcases k with k | ⟨P, -, -, k, -, p1, ix, q⟩
  · obtain ⟨q, ix⟩ := quad_eq (P := 0) ok cy (.inl k.1)
    rw [q, ix, mk, if_neg k.2.2.2, k.2.1, k.1]
    exact ⟨by simp [index, test_eq, weigh_none]; ring, by simp [base, test_eq, weigh_none], .inl (sum_eq_zero fun j m => by rw [cy j (mem_range.1 m), k.1]; simp [bit]), by omega⟩
  · have a := split_inj (pa.symm.trans (g.trans k)) ⟨Int.emod_nonneg _ p.ne', Int.emod_lt_of_pos _ p⟩ ((h _).spell _ _ le_rfl)
    have d := split_inj (q := 0) (a.2.trans (by rw [mul_zero, add_zero])) ⟨by positivity, by exact_mod_cast p1⟩ ((h _).spell _ _ le_rfl)
    obtain ⟨r, iy⟩ := quad_eq ok cy (.inr fun j m => d.1 ▸ (h _).bit_spell m le_rfl)
    rw [r, iy, mk, k]
    exact ⟨by linear_combination 2 ^ c.cell * ix + Int.emod_add_mul_ediv (x - 1) (2 ^ c.cell), q, .inr d.2, fun v => by rw [a.1, v]; exact (floor_eq (q := -1) (by ring) (by omega) (by omega)).2⟩
end KL.Ints.Cells
