-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperState.lean: what the words of a token and head spell. -/
import KL.SuperWalk
import KL.SuperTiles
namespace KL.Super.MambaRules
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying
open Nemotron.Axis (mark)
variable {W : World} {B : Batch} {i : ℕ} {e : Env} {t u v : Cell} {w m : ℕ} {x y z : Ex} {A : ℤ}

def read (m : ℕ) (b : ℕ → ℤ) : St := ⟨spell b 0 32, spell b 32 4, b 36, b 37, b 38, b 39, b 40, b 41, b 42, spell b 85 39, spell b 124 39, spell b 163 (10 + m), spell b (173 + m) (10 + m), spell b (183 + 2 * m) (10 + m), spell b (193 + 3 * m) (10 + m), spell b (203 + 4 * m) (10 + m)⟩
theorem spell_two (b f) : spell b f 2 = b f + 2 * b (f + 1) := by simp [spell, sum_range_succ]
theorem coming_val : (coming t 0).val W e = 1 - t.bits W e 41 - t.bits W e 42 ∧ (coming t 1).val W e = t.bits W e 41 ∧ (coming t 2).val W e = t.bits W e 42 := by
  simp [coming, Pieces.pick, upTo, List.range_succ, weigh]; ring
theorem jump_val : (jumps.value t 32).val W e = t.bits W e 36 + 2 * t.bits W e 37 + spell (t.bits W e) 32 4 := by simp [jumps, Pieces.value, Pieces.pick, Pieces.start, List.range_succ, weigh]
theorem under_val (L : weighing.Lay (u.bits W e) 0 A) : A / 2 ^ 22 < 18 ∧ (weighing.under u 0 10).val W e = if A / 2 ^ 22 < 10 then 1 else 0 := by
  have := (show ∀ k ≤ 24, weighing.octaves.start k + 2 ^ weighing.octaves.width k ≤ if weighing.octaves.start k < 10 then 10 else 18 by decide +kernel) _ L.octave.le
  have := L.octave.low; have := L.octave.high
  rw [Doubling.under, Doubling.byOctave, L.octave.pick]; omega
theorem above_ok : above.ok := by decide +kernel
theorem above_val {b} (L : above.Lay b 178 A) : (0 ≤ A ∧ A < 72) ∧ b 184 = if 8 ≤ A then 1 else 0 := by
  have l : _ ≤ 1 := L.le; have p := L.low; have q := L.high; have m : b 184 = _ := L.marks 0 (by decide)
  generalize above.piece A = k at *
  interval_cases k <;> simp [above, Pieces.start, Pieces.width] at p q m <;> omega
theorem now_val {f k} {u' : Cell} (h : Bits (u.bits W e) 156) (h' : Bits (u'.bits W e) 110) (p : decaying.Lay (u.bits W e) 78 A) (hA : decaying.value A = k.decay) (q : weighing.Lay (u'.bits W e) 0 (k.height - (read m (t.bits W e)).depth / 16))
    (r : above.Lay (v.bits W e) 178 (((read m (t.bits W e)).depth / 16 + k.lift) / 2 ^ 22 - f)) : (now m t u u' v).val W e = (read m (t.bits W e)).now m f k := by
  simp only [now, beside, List.zipWith, Ex.val_total, List.map, List.sum_cons, List.sum_nil, Ex.val_mul, Ex.val_add, Ex.val_sub, Ex.val_num, total, age, length, Cell.val_number, Cell.val_plane, jump_val, spell_two,
    (p.vals Doubling.all_ok.1 h).2.2.1, (q.vals Doubling.all_ok.2.1 h').2.2.1, (under_val q).2, (above_val r).2, hA, St.now, St.slack, St.beside, St.total, St.age, St.length, St.jump, le_sub_iff_add_le']
  simp only [read]; ring
theorem carried_val (h : Bits (t.bits W e) 213) : let x := read m (t.bits W e)
    (carried t 0).val W e = x.carry 0 ∧ (carried t 17).val W e = x.carry 17 ∧ (carried t 25).val W e = x.carry 25 ∧
    (total t 17).val W e = x.keptTotal / 2 ^ 17 + x.lostTotal / 2 ^ 17 - 2 ^ 19 ∧ (total t 25).val W e = x.keptTotal / 2 ^ 25 + x.lostTotal / 2 ^ 25 - 2 ^ 11 ∧ (t.number 4 28).val W e = x.depth / 16 := by
  have c (f n k) (hw : f + n ≤ 213) (hk : k ≤ n) := (spell_cut h f n k hk hw).1
  have := c 124 39 8 (by omega) (by omega); have := c 85 39 17 (by omega) (by omega); have := c 124 39 25 (by omega) (by omega); have := c 85 39 25 (by omega) (by omega); have := c 124 39 33 (by omega) (by omega)
  have := c 124 39 17 (by omega) (by omega); have := c 0 32 4 (by omega) (by omega)
  simp only [carried, total, Ex.val_mul, Ex.val_add, Ex.val_sub, Ex.val_num, Ex.val_one, Cell.val_number, coming_val, St.carry, St.same, read, Nat.reduceAdd, Nat.reduceSub] at *
  omega
theorem before_val (h : Bits (t.bits W e) 213) : (before m t).val W e = (read m (t.bits W e)).before m := by
  have q := (spell_cut h 85 39 38).1; have r := (spell_cut h 124 39 38).1
  simp only [Nat.reduceAdd, Nat.reduceSub, spell_one] at q r
  simp only [before, beside, List.zipWith, Ex.val_total, List.map, List.sum_cons, List.sum_nil, Ex.val_mul, Ex.val_add, Ex.val_num, Ex.val_zero, (carried_val (m := m) h).1, Cell.val_number, Cell.val_plane, coming_val,
    St.before, St.beside, St.same, spell_two]
  simp only [read, q, r]; ring
/-- The step words, from the log's argument x and the rate y. -/
theorem steps_lay (b : Bits (t.bits W e) 155) (h : ∀ r ∈ logStep.rules t 0 x ++ decaying.rules t 78 (logStep.out t 0 + y), prime ∣ r.val W e) :
    ∃ A D, (|A| ≤ 2 ^ 43 ∧ |D| ≤ 2 ^ 29 ∧ |logStep.value A| ≤ 2 ^ 40) ∧ (prime ∣ A - x.val W e ∧ prime ∣ D - (logStep.value A + y.val W e)) ∧
      (logStep.knots.Lay (t.bits W e) 0 A ∧ decaying.Lay (t.bits W e) 78 D) ∧ (decaying.argument t 78).val W e = D := by
  simp only [List.forall_mem_append] at h
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := Curve.lay logStep_ok b h.1 (by decide)
  obtain ⟨D, d1, d2, d3⟩ := Doubling.lay Doubling.all_ok.1 b h.2 (by decide)
  exact ⟨A, D, ⟨a1, d1, a5⟩, ⟨a2, by rwa [Ex.val_add, a4] at d2⟩, ⟨a3, d3⟩, (d3.vals Doubling.all_ok.1 b).1⟩
end KL.Super.MambaRules
